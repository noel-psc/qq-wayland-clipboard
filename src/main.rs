mod platform;

use std::ffi::OsString;
use std::io::{self, BufRead, BufReader, Cursor};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, bail, ensure};
use clap::Parser;
use platform::wayland::{self, MimeSource, MimeType, Source, Watcher as WaylandWatcher};
use platform::x11::{
    Clipboard as XClipboard, Fetcher, OwnerToken, SelectionHandle, Server as XServer,
    Shared as XShared, Target as XTarget, TimedOut, Watcher as XWatcher,
};
use quick_xml::{Reader, XmlVersion, events::Event};
use rustix::process::{Pid, Signal, kill_process};
use signal_hook::consts::{SIGCHLD, SIGHUP, SIGINT, SIGTERM};
use signal_hook::iterator::Signals;
use url::Url;

const PNG_MIME: &str = "image/png";
const HTML_MIME: &str = "text/html";
const URI_LIST_MIME: &str = "text/uri-list";
const QQ_RICH_MIME: &str = "QQ_Unicode_RichEdit_Format";
const OWN_MIME: &str = "application/x-qq-wayland-clipboard";
const MAX_SELECTION_BYTES: usize = 512 * 1024 * 1024;
/// Payload reads may include an INCR transfer of a large image, so they get the longer budget.
const X_READ_TIMEOUT: Duration = Duration::from_secs(5);
/// Asking the owner which targets it offers should be answered immediately; waiting seconds there only
/// blocks later copies behind a dead or hung client.
const TARGET_TIMEOUT: Duration = Duration::from_secs(1);

#[derive(Clone, Copy)]
struct XTargets {
    image_png: XTarget,
    qq_rich: XTarget,
    text: XTarget,
    html: XTarget,
}

impl XTargets {
    fn new(clipboard: &XClipboard) -> Result<Self> {
        Ok(Self {
            image_png: clipboard.target(PNG_MIME)?,
            qq_rich: clipboard.target(QQ_RICH_MIME)?,
            text: clipboard.target("UTF8_STRING")?,
            html: clipboard.target(HTML_MIME)?,
        })
    }
}

/// ClipboardJob tracks the generation of the X11 and Wayland clipboards at the time a copy was observed.
/// If either generation has changed since the job was created, the content is considered outdated and should not be mirrored to the other side.
#[derive(Clone, Copy)]
struct ClipboardJob {
    owner: OwnerToken,
    x_generation: u64,
    wayland_generation: u64,
}

impl ClipboardJob {
    fn is_current(&self, x_generation: &AtomicU64, wayland_generation: &AtomicU64) -> bool {
        self.x_generation == x_generation.load(Ordering::SeqCst)
            && self.wayland_generation == wayland_generation.load(Ordering::SeqCst)
    }

    fn ensure_current(
        &self,
        x_generation: &AtomicU64,
        wayland_generation: &AtomicU64,
    ) -> Result<()> {
        if !self.is_current(x_generation, wayland_generation) {
            return Err(Superseded.into());
        }
        Ok(())
    }
}

#[derive(Debug)]
struct Superseded;

impl std::fmt::Display for Superseded {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("clipboard changed while processing")
    }
}

impl std::error::Error for Superseded {}

/// A buffer that holds the latest clipboard job, replacing any previous job if a new copy is observed.
///
/// Dropping the intermediate copy is deliberate: only the newest content is worth publishing, and
/// mirroring a job that a newer copy already superseded would put stale data on the clipboard.
#[derive(Default)]
struct LatestJob {
    job: Mutex<Option<ClipboardJob>>,
    ready: Condvar,
}

impl LatestJob {
    fn push(&self, job: ClipboardJob) {
        *self.job.lock().unwrap() = Some(job);
        self.ready.notify_one();
    }

    fn pop(&self) -> ClipboardJob {
        let mut job = self.job.lock().unwrap();
        loop {
            if let Some(job) = job.take() {
                return job;
            }
            job = self.ready.wait(job).unwrap();
        }
    }
}

fn normalize_png(data: Vec<u8>) -> Result<Option<Vec<u8>>> {
    let format = match image::guess_format(&data) {
        Ok(format) => format,
        Err(_) => return Ok(None),
    };
    if format == image::ImageFormat::Png {
        return Ok(Some(data));
    }

    let image = image::ImageReader::with_format(Cursor::new(&data), format)
        .decode()
        .with_context(|| format!("failed to decode {format:?} returned by QQ"))?;
    let mut png = Cursor::new(Vec::new());
    image
        .write_to(&mut png, image::ImageFormat::Png)
        .context("failed to encode image as PNG")?;
    let png = png.into_inner();
    ensure!(
        png.len() <= MAX_SELECTION_BYTES,
        "encoded PNG exceeds {MAX_SELECTION_BYTES} bytes"
    );
    Ok(Some(png))
}

/// Collect every file element of QQ's private rich text into a standard `text/uri-list` payload.
///
/// QQ encodes copied files as `EditElement` entries with `type="4"`; one element appears per file, and
/// directories are allowed.
fn qq_file_uris(data: &[u8]) -> Option<Vec<u8>> {
    let mut reader = Reader::from_reader(data);
    let mut paths = Vec::new();

    loop {
        match reader.read_event() {
            Ok(Event::Start(element) | Event::Empty(element))
                if element.name().as_ref() == b"EditElement" =>
            {
                let mut element_type = None;
                let mut path = None;
                for attribute in element.attributes() {
                    let attribute = attribute.ok()?;
                    let value = attribute
                        .decoded_and_normalized_value(XmlVersion::Implicit1_0, reader.decoder())
                        .ok()?
                        .into_owned();
                    match attribute.key.as_ref() {
                        b"type" => element_type = Some(value),
                        b"filepath" => path = Some(value),
                        _ => {}
                    }
                }
                if element_type.as_deref() != Some("4") {
                    continue;
                }
                let Some(path) = path else { continue };
                // A path that no longer exists would produce a URI the receiving application cannot open.
                if !std::path::Path::new(&path).exists() {
                    continue;
                }
                if let Ok(uri) = Url::from_file_path(&path) {
                    paths.push(uri.to_string());
                }
            }
            Ok(Event::Eof) => break,
            Ok(_) => {}
            Err(_) => return None,
        }
    }

    if paths.is_empty() {
        return None;
    }
    let mut list = String::new();
    for uri in paths {
        list.push_str(&uri);
        list.push_str("\r\n");
    }
    Some(list.into_bytes())
}

struct ChildGuard(Child);

impl ChildGuard {
    fn terminate(&mut self) -> io::Result<()> {
        if self.0.try_wait()?.is_none() {
            let _ = kill_process(Pid::from_child(&self.0), Signal::TERM);
            for _ in 0..40 {
                if self.0.try_wait()?.is_some() {
                    return Ok(());
                }
                thread::sleep(Duration::from_millis(50));
            }
            self.0.kill()?;
            self.0.wait()?;
        }
        Ok(())
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.terminate();
    }
}

#[derive(Parser)]
#[command(about = "Launch Linux QQ with Wayland clipboard compatibility")]
struct Cli {
    /// Use a fixed Xvfb display number instead of allocating one automatically
    #[arg(long, value_name = "NUMBER")]
    display: Option<u16>,

    #[arg(value_name = "QQ")]
    qq: OsString,

    #[arg(
        value_name = "QQ_ARGUMENT",
        trailing_var_arg = true,
        allow_hyphen_values = true
    )]
    qq_args: Vec<OsString>,
}

enum LaunchEvent {
    Signal(i32),
    Service(&'static str, thread::Result<Result<()>>),
}

fn main() -> Result<()> {
    let Cli {
        display: requested_display,
        qq: qq_command,
        qq_args,
    } = Cli::parse();
    std::env::var_os("WAYLAND_DISPLAY")
        .context("WAYLAND_DISPLAY is unset; this wrapper requires a Wayland session")?;

    let (events, event_receiver) = mpsc::channel();

    // Child Process 1: Start a dummy X server to isolate QQ from the real X11 clipboard so it doesn't interfere with other clipboards.
    let mut xvfb = Command::new("Xvfb");
    if let Some(number) = requested_display {
        xvfb.arg(format!(":{number}"));
    }
    let child = xvfb
        .args(["-displayfd", "1"])
        .args(["-nolisten", "tcp"])
        .args(["-screen", "0", "1x1x24"])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .context("failed to start Xvfb; install xorg-server-xvfb")?;
    let mut xvfb = ChildGuard(child);
    let stdout = xvfb.0.stdout.take().context("missing Xvfb stdout")?;
    let mut line = String::new();
    if BufReader::new(stdout).read_line(&mut line)? == 0 {
        let status = xvfb.0.wait()?;
        bail!("Xvfb exited during startup: {status}");
    }
    let number: u16 = line
        .trim()
        .parse()
        .with_context(|| format!("invalid Xvfb display number: {line:?}"))?;
    // Xvfb reports the display only after binding it; if it exited anyway the number belongs to another
    // server (for example a previous instance that is still shutting down).
    if let Some(status) = xvfb.0.try_wait()? {
        bail!(
            "Xvfb exited while claiming display :{number}: {status}; is the display already in use?"
        );
    }
    let display = format!(":{number}");

    // To prevent race conditions, we track the generation of the X11 and Wayland clipboards.
    // Each time a copy is observed, the corresponding generation is incremented.
    // If either generation has changed by the time the job is processed, it is considered outdated and will not be mirrored.
    let x_generation = Arc::new(AtomicU64::new(0));
    let wayland_generation = Arc::new(AtomicU64::new(0));
    let (selection, selection_source) = SelectionHandle::pair()?;
    let observed_wayland_generation = wayland_generation.clone();
    let observed_wayland_selection = selection.clone();
    let wayland_watcher = WaylandWatcher::new(move |mime_types| {
        if !mime_types.iter().any(|mime_type| mime_type == OWN_MIME) {
            observed_wayland_generation.fetch_add(1, Ordering::SeqCst);
            observed_wayland_selection.offer_mime_types(mime_types);
        }
    })?;
    let jobs = Arc::new(LatestJob::default());
    let x_watcher = XWatcher::new(&display).context("failed to watch isolated X11 clipboard")?;

    // Worker Type 0: Serve the isolated X11 clipboard ourselves so that QQ never reads stale or missing content.
    // Payload fetches run on their own thread, so a slow Wayland source cannot stall the X11 answers.
    let (fetcher, fetch_wake) = Fetcher::spawn(|mime| wayland::read(mime, MAX_SELECTION_BYTES))
        .context("failed to start the clipboard fetch thread")?;
    let server = XServer::new(&display, selection_source, fetcher, fetch_wake)
        .context("failed to own the isolated X11 clipboard")?;
    let server_window = server.window();
    let service_events = events.clone();
    thread::spawn(move || {
        let result = catch_unwind(AssertUnwindSafe(|| server.serve()));
        let _ = service_events.send(LaunchEvent::Service("X11 selection server", result));
    });

    // Worker Type 1: Watch for Wayland clipboard changes and increment the generation when a copy is observed.
    let service_events = events.clone();
    thread::spawn(move || {
        let result = catch_unwind(AssertUnwindSafe(|| wayland_watcher.run()));
        let _ = service_events.send(LaunchEvent::Service("Wayland watcher", result));
    });

    // Worker Type 2: The producer that watches the isolated X11 clipboard for copies and pushes jobs to the queue.
    let observed_x_generation = x_generation.clone();
    let current_wayland_generation = wayland_generation.clone();
    let pending_jobs = jobs.clone();
    let service_events = events.clone();
    thread::spawn(move || {
        let result = catch_unwind(AssertUnwindSafe(|| {
            x_watcher.run(move |owner| {
                // Our own selection server changes the owner too; only QQ's copies are worth mirroring.
                if owner.id() == server_window {
                    return;
                }
                // When QQ copies to the X11 clipboard, we increment the generation and push a new job to the queue.
                let x_generation = observed_x_generation.fetch_add(1, Ordering::SeqCst) + 1;
                pending_jobs.push(ClipboardJob {
                    owner,
                    x_generation,
                    wayland_generation: current_wayland_generation.load(Ordering::SeqCst),
                });
            })
        }));
        let _ = service_events.send(LaunchEvent::Service("X11 watcher", result));
    });

    // Worker Type 3: The consumer that processes jobs from the queue and mirrors the content to the other clipboard.
    // A single worker keeps publication ordered; concurrent workers could commit an older job after a newer one.
    let clipboard = XClipboard::new(&display).context("failed to open isolated X11 clipboard")?;
    let targets = XTargets::new(&clipboard)?;
    let jobs = jobs.clone();
    let selection = selection.clone();
    let x_generation = x_generation.clone();
    let wayland_generation = wayland_generation.clone();
    let service_events = events.clone();
    thread::spawn(move || {
        let result = catch_unwind(AssertUnwindSafe(|| {
            bridge(
                clipboard,
                targets,
                jobs,
                selection,
                x_generation,
                wayland_generation,
            )
        }));
        let _ = service_events.send(LaunchEvent::Service("clipboard worker", result));
    });

    let wayland = std::env::var("WAYLAND_DISPLAY").unwrap_or_default();
    eprintln!("QQ Wayland clipboard wrapper: Wayland={wayland}, isolated X11={display}");

    // Child Process 2: Start QQ, of course.
    let child = Command::new(&qq_command)
        .arg("--ozone-platform=wayland")
        .args(qq_args)
        .env("DISPLAY", &display)
        .env("ELECTRON_OZONE_PLATFORM_HINT", "wayland")
        .spawn()
        .with_context(|| format!("failed to start {}", qq_command.to_string_lossy()))?;
    let mut qq = ChildGuard(child);

    // Worker Type 4: Forward signals to the main event loop so we can handle all events in a single place.
    let mut signals = Signals::new([SIGCHLD, SIGHUP, SIGINT, SIGTERM])?;
    let signal_events = events.clone();
    thread::spawn(move || {
        for signal in signals.forever() {
            if signal_events.send(LaunchEvent::Signal(signal)).is_err() {
                break;
            }
        }
    });

    // Send a SIGCHLD immediately to check if QQ or Xvfb exited during startup.
    if events.send(LaunchEvent::Signal(SIGCHLD)).is_err() {
        bail!("event loop disconnected");
    }

    loop {
        match event_receiver.recv().context("event loop disconnected")? {
            LaunchEvent::Signal(SIGCHLD) => {
                if let Some(status) = qq.0.try_wait()? {
                    ensure!(status.success(), "QQ exited: {status}");
                    return Ok(());
                }
                if let Some(status) = xvfb.0.try_wait()? {
                    bail!("Xvfb exited: {status}");
                }
            }
            LaunchEvent::Signal(_) => {
                qq.terminate()?;
                return Ok(());
            }
            LaunchEvent::Service(name, result) => match result {
                Ok(Ok(())) => bail!("{name} exited"),
                Ok(Err(error)) => return Err(error).with_context(|| format!("{name} exited")),
                Err(_) => bail!("{name} panicked"),
            },
        }
    }
}

/// Bridge X11 [clipboard] with supported [targets] to Wayland, processing jobs from the [jobs] queue.
///
/// The [x_generation] and [wayland_generation] are used to ensure that only the latest copy is mirrored.
fn bridge(
    mut clipboard: XClipboard,
    targets: XTargets,
    jobs: Arc<LatestJob>,
    selection: SelectionHandle,
    x_generation: Arc<AtomicU64>,
    wayland_generation: Arc<AtomicU64>,
) -> Result<()> {
    loop {
        let job = jobs.pop();

        let result = mirror(
            &mut clipboard,
            targets,
            &selection,
            job,
            &x_generation,
            &wayland_generation,
        );
        if let Err(error) = result
            && !error.is::<Superseded>()
        {
            eprintln!("failed to mirror isolated X11 clipboard: {error:#}");
        }
    }
}

fn mirror(
    clipboard: &mut XClipboard,
    targets: XTargets,
    selection: &SelectionHandle,
    job: ClipboardJob,
    x_generation: &AtomicU64,
    wayland_generation: &AtomicU64,
) -> Result<()> {
    // Note in this method how we insert many checkpoints to ensure that the job is still current.
    // We are actually manually implementing a "cancellation token" pattern here.

    job.ensure_current(x_generation, wayland_generation)?;
    let offered = match read_targets(clipboard, job, x_generation, wayland_generation)? {
        Some(offered) => offered,
        None => return Ok(()),
    };

    // Every advertised target is read in one batch, so the owner sees a single round trip.
    // QQ always offers image/png, even when the payload is a JPEG, and it may offer text next to an
    // image, so an image does not end the job.
    let mut wanted: Vec<(XTarget, Wanted)> = Vec::new();
    if offered.contains(&targets.image_png) {
        wanted.push((targets.image_png, Wanted::Image));
    }
    for (target, mime_type) in [
        (targets.qq_rich, MimeType::Specific(QQ_RICH_MIME.to_owned())),
        (targets.text, MimeType::Text),
        (targets.html, MimeType::Specific(HTML_MIME.to_owned())),
    ] {
        if offered.contains(&target) {
            wanted.push((target, Wanted::Text(mime_type)));
        }
    }
    if wanted.is_empty() {
        eprintln!(
            "left unsupported X11 clipboard owner unchanged: {}",
            job.owner.id()
        );
        return Ok(());
    }
    let read: Vec<XTarget> = wanted.iter().map(|(target, _)| *target).collect();
    let payloads = match clipboard.read_many(&read, MAX_SELECTION_BYTES, X_READ_TIMEOUT, || {
        job.ensure_current(x_generation, wayland_generation)
    }) {
        Ok(payloads) => payloads,
        Err(error) if error.is::<Superseded>() => return Err(error),
        Err(error) if error.is::<TimedOut>() => {
            eprintln!("X11 clipboard owner did not answer: {error}");
            return Ok(());
        }
        Err(error) => {
            eprintln!("failed to read the isolated X11 clipboard: {error}");
            return Ok(());
        }
    };

    let mut sources = Vec::new();
    let mut file_uris = None;
    for ((target, want), payload) in wanted.into_iter().zip(payloads) {
        let Some(payload) = payload else {
            eprintln!("X11 clipboard owner refused {}", want.label());
            continue;
        };
        match want {
            Wanted::Image => match normalize_png(payload) {
                Ok(Some(image)) => {
                    eprintln!("mirrored image/png: {} bytes", image.len());
                    sources.push(MimeSource {
                        source: Source::Bytes(image.into_boxed_slice()),
                        mime_type: MimeType::Specific(PNG_MIME.to_owned()),
                    });
                }
                Ok(None) => eprintln!("X11 image/png owner returned no supported image"),
                Err(error) => eprintln!("failed to convert image from isolated X11: {error}"),
            },
            Wanted::Text(mime_type) => {
                if target == targets.qq_rich {
                    file_uris = qq_file_uris(&payload);
                }
                sources.push(MimeSource {
                    source: Source::Bytes(payload.into_boxed_slice()),
                    mime_type,
                });
            }
        }
    }
    if let Some(uris) = file_uris {
        sources.push(MimeSource {
            source: Source::Bytes(uris.into_boxed_slice()),
            mime_type: MimeType::Specific(URI_LIST_MIME.to_owned()),
        });
    }

    if sources.is_empty() {
        eprintln!(
            "left unsupported X11 clipboard owner unchanged: {}",
            job.owner.id()
        );
        return Ok(());
    }
    let count = sources.len();
    if publish(selection, job, x_generation, wayland_generation, sources)? {
        eprintln!("mirrored clipboard: {count} MIME types");
    }
    Ok(())
}

/// What a batched X11 read is expected to return.
enum Wanted {
    Image,
    Text(MimeType),
}

impl Wanted {
    fn label(&self) -> String {
        match self {
            Wanted::Image => PNG_MIME.to_owned(),
            Wanted::Text(mime_type) => format!("{mime_type:?}"),
        }
    }
}

/// Read the targets offered by the isolated X11 owner, retrying once when the failure may be transient.
fn read_targets(
    clipboard: &mut XClipboard,
    job: ClipboardJob,
    x_generation: &AtomicU64,
    wayland_generation: &AtomicU64,
) -> Result<Option<Vec<XTarget>>> {
    let attempt = |clipboard: &mut XClipboard| {
        clipboard.targets(MAX_SELECTION_BYTES, TARGET_TIMEOUT, || {
            job.ensure_current(x_generation, wayland_generation)
        })
    };
    match attempt(clipboard) {
        Ok(targets) => Ok(Some(targets)),
        Err(error) if error.is::<Superseded>() => Err(error),
        // A silent owner needs a fresh copy, not a second identical wait.
        Err(error) if error.is::<TimedOut>() => {
            eprintln!("X11 clipboard owner did not answer TARGETS: {error}");
            Ok(None)
        }
        Err(first_error) => match attempt(clipboard) {
            Ok(targets) => Ok(Some(targets)),
            Err(error) if error.is::<Superseded>() => Err(error),
            Err(error) => {
                eprintln!(
                    "failed to read X11 clipboard targets after retry: {error} (first attempt: {first_error})"
                );
                Ok(None)
            }
        },
    }
}

/// Publish mirrored content to Wayland and hand it to the isolated X11 selection server.
fn publish(
    selection: &SelectionHandle,
    job: ClipboardJob,
    x_generation: &AtomicU64,
    wayland_generation: &AtomicU64,
    sources: Vec<MimeSource>,
) -> Result<bool> {
    job.ensure_current(x_generation, wayland_generation)?;

    // Split the payload: the selection server keeps the bytes so that X11 clients (QQ included) read
    // the same content the rest of the session sees.
    let mut offered = Vec::with_capacity(sources.len());
    let mut wayland_sources = Vec::with_capacity(sources.len() + 1);
    for source in sources {
        let MimeSource {
            source: data,
            mime_type,
        } = source;
        let mime = match &mime_type {
            MimeType::Specific(mime) => Some(mime.clone()),
            MimeType::Text => Some("text/plain".to_owned()),
            MimeType::Autodetect => None,
        };
        if let Source::Bytes(bytes) = data {
            let shared: XShared = Arc::new(bytes);
            if let Some(mime) = mime {
                offered.push((mime, shared.clone()));
            }
            wayland_sources.push(MimeSource {
                source: Source::Bytes(shared.as_ref().clone()),
                mime_type,
            });
        } else {
            wayland_sources.push(MimeSource {
                source: data,
                mime_type,
            });
        }
    }
    wayland_sources.push(MimeSource {
        source: Source::Bytes(Vec::new().into_boxed_slice()),
        mime_type: MimeType::Specific(OWN_MIME.to_owned()),
    });

    // The last checkpoint before the clipboard actually changes.
    job.ensure_current(x_generation, wayland_generation)?;
    wayland::copy(wayland_sources)?;
    selection.offer_data(offered);
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_current_job_can_commit() {
        let x_generation = AtomicU64::new(3);
        let wayland_generation = AtomicU64::new(5);
        let job = ClipboardJob {
            owner: OwnerToken::new(1),
            x_generation: 3,
            wayland_generation: 5,
        };

        assert!(job.is_current(&x_generation, &wayland_generation));
        x_generation.store(4, Ordering::SeqCst);
        assert!(!job.is_current(&x_generation, &wayland_generation));
        x_generation.store(3, Ordering::SeqCst);
        wayland_generation.store(6, Ordering::SeqCst);
        assert!(!job.is_current(&x_generation, &wayland_generation));
    }

    #[test]
    fn pending_job_is_replaced_by_newer_copy() {
        let jobs = LatestJob::default();
        for x_generation in [1, 2] {
            jobs.push(ClipboardJob {
                owner: OwnerToken::new(x_generation),
                x_generation: x_generation.into(),
                wayland_generation: 0,
            });
        }

        assert_eq!(jobs.pop().x_generation, 2);
    }

    #[test]
    fn qq_file_is_exposed_as_uri_list() {
        let path = std::env::current_exe().unwrap();
        let xml = format!(
            r#"<QQRichEditFormat><EditElement type="4" filepath="{}" shortcut=""/></QQRichEditFormat>"#,
            path.display()
        );
        let uri = qq_file_uris(xml.as_bytes()).unwrap();
        let expected = format!("{}\r\n", Url::from_file_path(path).unwrap());

        assert_eq!(uri, expected.as_bytes());
    }

    #[test]
    fn qq_files_are_exposed_as_one_uri_list() {
        let first = std::env::current_exe().unwrap();
        let second = std::path::Path::new(&first).parent().unwrap().to_path_buf();
        let xml = format!(
            r#"<QQRichEditFormat><EditElement type="4" filepath="{}"/><EditElement type="0"/><EditElement filepath="{}"/><EditElement type="4" filepath="{}"/></QQRichEditFormat>"#,
            first.display(),
            first.display(),
            second.display()
        );
        let uri = qq_file_uris(xml.as_bytes()).unwrap();
        let expected = format!(
            "{}\r\n{}\r\n",
            Url::from_file_path(&first).unwrap(),
            Url::from_file_path(&second).unwrap()
        );

        assert_eq!(String::from_utf8(uri).unwrap(), expected);
    }

    #[test]
    fn missing_qq_file_is_ignored() {
        let xml =
            r#"<QQRichEditFormat><EditElement type="4" filepath="Cargo.toml"/></QQRichEditFormat>"#;

        assert_eq!(qq_file_uris(xml.as_bytes()), None);
    }
}
