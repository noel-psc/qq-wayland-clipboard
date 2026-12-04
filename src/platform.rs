pub(crate) mod x11 {
    use std::collections::{HashMap, VecDeque};
    use std::io::{Read, Write};
    use std::os::unix::net::UnixStream;
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    use anyhow::{Context, Result, bail, ensure};
    use rustix::event::{PollFd, PollFlags, Timespec, poll};
    use x11rb::connection::Connection;
    use x11rb::protocol::Event;
    use x11rb::protocol::xfixes::{self, SelectionEventMask};
    use x11rb::protocol::xproto::{
        Atom, AtomEnum, ChangeWindowAttributesAux, ConnectionExt, CreateWindowAux, EventMask,
        GetPropertyReply, PropMode, Property, SELECTION_NOTIFY_EVENT, SelectionNotifyEvent,
        SelectionRequestEvent, Timestamp, Window, WindowClass,
    };
    use x11rb::rust_connection::RustConnection;
    use x11rb::{COPY_DEPTH_FROM_PARENT, CURRENT_TIME, NONE};

    /// How long a single blocking poll may wait before cancellation checks run again.
    const POLL_SLICE: Duration = Duration::from_millis(50);
    /// Largest payload written through a single property update; bigger values use INCR.
    const INCR_THRESHOLD: usize = 64 * 1024;
    /// Chunk size of an INCR transfer, kept well below the smallest maximum request size.
    const INCR_CHUNK: usize = 64 * 1024;

    /// Clipboard payload shared between the Wayland side and the X11 selection server.
    pub(crate) type Shared = Arc<Box<[u8]>>;

    x11rb::atom_manager! {
        Atoms: AtomsCookie {
            CLIPBOARD,
            INCR,
            TARGETS,
            PROPERTY: b"WAYLAND_CLIPBOARD_PROPERTY",
        }
    }

    #[derive(Clone, Copy)]
    pub(crate) struct OwnerToken {
        window: Window,
    }

    impl OwnerToken {
        #[cfg(test)]
        pub(crate) fn new(window: u32) -> Self {
            Self { window }
        }

        pub(crate) fn id(self) -> u32 {
            self.window
        }
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    pub(crate) struct Target(Atom);

    pub(crate) struct Clipboard {
        connection: RustConnection,
        window: Window,
        atoms: Atoms,
    }

    impl Clipboard {
        pub(crate) fn new(display: &str) -> Result<Self> {
            let (connection, screen) = x11rb::connect(Some(display))?;
            let screen = &connection.setup().roots[screen];
            let window = connection.generate_id()?;
            connection
                .create_window(
                    COPY_DEPTH_FROM_PARENT,
                    window,
                    screen.root,
                    0,
                    0,
                    1,
                    1,
                    0,
                    WindowClass::INPUT_OUTPUT,
                    screen.root_visual,
                    &CreateWindowAux::new().event_mask(EventMask::PROPERTY_CHANGE),
                )?
                .check()?;

            let atoms = Atoms::new(&connection)?.reply()?;
            Ok(Self {
                connection,
                window,
                atoms,
            })
        }

        pub(crate) fn target(&self, name: &str) -> Result<Target> {
            Ok(Target(
                self.connection
                    .intern_atom(false, name.as_bytes())?
                    .reply()?
                    .atom,
            ))
        }

        pub(crate) fn targets(
            &mut self,
            max_bytes: usize,
            timeout: Duration,
            check: impl FnMut() -> Result<()>,
        ) -> Result<Vec<Target>> {
            let data = self
                .read_inner(
                    self.atoms.TARGETS,
                    AtomEnum::ATOM.into(),
                    32,
                    max_bytes,
                    timeout,
                    check,
                )?
                .context("selection owner refused TARGETS")?;
            ensure!(
                data.len().is_multiple_of(4),
                "invalid TARGETS property length"
            );
            Ok(data
                .chunks_exact(4)
                .map(|bytes| Target(u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])))
                .collect())
        }

        pub(crate) fn read(
            &mut self,
            target: Target,
            max_bytes: usize,
            timeout: Duration,
            check: impl FnMut() -> Result<()>,
        ) -> Result<Option<Vec<u8>>> {
            self.read_inner(target.0, target.0, 8, max_bytes, timeout, check)
        }

        fn read_inner(
            &mut self,
            target: Atom,
            expected_type: Atom,
            expected_format: u8,
            max_bytes: usize,
            timeout: Duration,
            mut check: impl FnMut() -> Result<()>,
        ) -> Result<Option<Vec<u8>>> {
            check()?;
            self.connection
                .convert_selection(
                    self.window,
                    self.atoms.CLIPBOARD,
                    target,
                    self.atoms.PROPERTY,
                    CURRENT_TIME,
                )?
                .check()?;
            self.connection.flush()?;

            let deadline = Instant::now() + timeout;
            let mut data = Vec::new();
            let mut incremental = false;

            loop {
                if let Err(error) = check() {
                    self.delete_property();
                    return Err(error);
                }
                if Instant::now() >= deadline {
                    self.delete_property();
                    bail!("selection timed out after {} seconds", timeout.as_secs());
                }

                let Some(event) = self.connection.poll_for_event()? else {
                    let remaining = deadline.saturating_duration_since(Instant::now());
                    self.wait_readable(remaining.min(POLL_SLICE))?;
                    continue;
                };

                match event {
                    Event::SelectionNotify(event) => {
                        if event.requestor != self.window
                            || event.selection != self.atoms.CLIPBOARD
                            || event.target != target
                        {
                            continue;
                        }
                        if event.property == x11rb::NONE {
                            return Ok(None);
                        }
                        let reply = self.read_property(true, event.property, max_bytes)?;
                        if reply.type_ == self.atoms.INCR {
                            if let Some(size) = reply.value32().and_then(|mut values| values.next())
                            {
                                let size = size as usize;
                                ensure!(
                                    size <= max_bytes,
                                    "selection exceeds {max_bytes} bytes: {size} bytes requested by INCR"
                                );
                                data.try_reserve(size)
                                    .context("failed to reserve incremental selection buffer")?;
                            }
                            self.connection.flush()?;
                            incremental = true;
                        } else {
                            ensure!(
                                reply.type_ == expected_type && reply.format == expected_format,
                                "unexpected selection type or format"
                            );
                            return Ok(Some(reply.value));
                        }
                    }
                    Event::PropertyNotify(event) => {
                        if !incremental
                            || event.window != self.window
                            || event.atom != self.atoms.PROPERTY
                            || event.state != Property::NEW_VALUE
                        {
                            continue;
                        }
                        let reply = self.read_property(true, self.atoms.PROPERTY, max_bytes)?;
                        ensure!(
                            reply.type_ == expected_type && reply.format == expected_format,
                            "unexpected INCR selection type or format"
                        );
                        if reply.value.is_empty() {
                            return Ok(Some(data));
                        }
                        ensure!(
                            data.len().saturating_add(reply.value.len()) <= max_bytes,
                            "selection exceeds {max_bytes} bytes"
                        );
                        data.extend_from_slice(&reply.value);
                    }
                    _ => {}
                }
            }
        }

        fn read_property(
            &self,
            delete: bool,
            property: Atom,
            max_bytes: usize,
        ) -> Result<GetPropertyReply> {
            let reply = self
                .connection
                .get_property(
                    delete,
                    self.window,
                    property,
                    AtomEnum::NONE,
                    0,
                    u32::try_from(max_bytes / 4).unwrap_or(u32::MAX),
                )?
                .reply()?;
            let size = reply.value.len();
            ensure!(
                reply.bytes_after == 0 && size <= max_bytes,
                "selection exceeds {max_bytes} bytes: {size} bytes"
            );
            Ok(reply)
        }

        fn delete_property(&self) {
            if let Ok(cookie) = self
                .connection
                .delete_property(self.window, self.atoms.PROPERTY)
            {
                let _ = cookie.check();
            }
            let _ = self.connection.flush();
        }

        fn wait_readable(&self, timeout: Duration) -> Result<()> {
            let mut fds = [PollFd::new(self.connection.stream(), PollFlags::IN)];
            let timeout = Timespec {
                tv_sec: timeout.as_secs() as i64,
                tv_nsec: timeout.subsec_nanos() as i64,
            };
            poll(&mut fds, Some(&timeout))?;
            Ok(())
        }
    }

    pub(crate) struct Watcher {
        connection: RustConnection,
        clipboard: Atom,
    }

    impl Watcher {
        pub(crate) fn new(display: &str) -> Result<Self> {
            let (connection, screen) = x11rb::connect(Some(display))?;
            let root = connection.setup().roots[screen].root;
            let clipboard = Atoms::new(&connection)?.reply()?.CLIPBOARD;
            xfixes::query_version(&connection, 5, 0)?.reply()?;
            xfixes::select_selection_input(
                &connection,
                root,
                clipboard,
                SelectionEventMask::SET_SELECTION_OWNER
                    | SelectionEventMask::SELECTION_WINDOW_DESTROY
                    | SelectionEventMask::SELECTION_CLIENT_CLOSE,
            )?
            .check()?;
            connection.flush()?;
            Ok(Self {
                connection,
                clipboard,
            })
        }

        pub(crate) fn run(self, mut on_owner: impl FnMut(OwnerToken)) -> Result<()> {
            loop {
                if let Event::XfixesSelectionNotify(event) = self.connection.wait_for_event()?
                    && event.selection == self.clipboard
                    && event.owner != x11rb::NONE
                {
                    on_owner(OwnerToken {
                        window: event.owner,
                    });
                }
            }
        }
    }

    #[derive(Default)]
    struct SelectionState {
        revision: u64,
        mime_types: Vec<String>,
        data: HashMap<String, Shared>,
    }

    /// Handle used by the mirror pipeline to tell the isolated X11 server what the clipboard holds.
    #[derive(Clone)]
    pub(crate) struct SelectionHandle {
        state: Arc<Mutex<SelectionState>>,
        wake: Arc<UnixStream>,
    }

    /// Server side of the control channel; wakes the selection loop when the offer changes.
    pub(crate) struct SelectionSource {
        state: Arc<Mutex<SelectionState>>,
        wake: UnixStream,
    }

    fn lock_state(state: &Mutex<SelectionState>) -> std::sync::MutexGuard<'_, SelectionState> {
        state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    impl SelectionHandle {
        pub(crate) fn pair() -> Result<(Self, SelectionSource)> {
            let (wake, watch) = UnixStream::pair()?;
            let state = Arc::new(Mutex::new(SelectionState::default()));
            Ok((
                Self {
                    state: state.clone(),
                    wake: Arc::new(wake),
                },
                SelectionSource { state, wake: watch },
            ))
        }

        fn replace(&self, state: SelectionState) {
            *lock_state(&self.state) = state;
            let _ = (&*self.wake).write_all(&[0]);
        }

        fn next_revision(&self) -> u64 {
            lock_state(&self.state).revision.wrapping_add(1)
        }

        /// Offer content we hold locally, e.g. what QQ just put on the isolated X11 clipboard.
        pub(crate) fn offer_data(&self, sources: Vec<(String, Shared)>) {
            let revision = self.next_revision();
            self.replace(SelectionState {
                revision,
                mime_types: sources.iter().map(|(mime, _)| mime.clone()).collect(),
                data: sources.into_iter().collect(),
            });
        }

        /// Announce the mime types of another Wayland client; payloads are fetched on demand.
        pub(crate) fn offer_mime_types(&self, mime_types: Vec<String>) {
            let revision = self.next_revision();
            self.replace(SelectionState {
                revision,
                mime_types,
                data: HashMap::new(),
            });
        }
    }

    struct IncrTransfer {
        window: Window,
        property: Atom,
        target: Atom,
        data: Shared,
        offset: usize,
    }

    struct Offered {
        atom: Atom,
        mime: String,
    }

    /// Owns the isolated CLIPBOARD selection and answers X11 clients with the current clipboard.
    ///
    /// Keeping a live owner means QQ's X11 side always sees up-to-date content instead of an empty
    /// selection it has to recover from, and no stale content is ever left behind.
    pub(crate) struct Server {
        connection: RustConnection,
        window: Window,
        atoms: Atoms,
        source: SelectionSource,
        revision: u64,
        offered: Vec<Offered>,
        cache: HashMap<String, Option<Shared>>,
        /// Atoms are server-global for the connection's lifetime, so interning them once is enough.
        atoms_by_name: HashMap<String, Atom>,
        incr: Vec<IncrTransfer>,
        /// Events seen while waiting for an acquisition timestamp; they are answered after the offer is current.
        pending: VecDeque<Event>,
        /// How many per-request failures were already reported.
        reported_errors: usize,
        /// Server time at which the current selection was acquired, reported for the TIMESTAMP target.
        acquired_at: Timestamp,
    }

    impl Server {
        pub(crate) fn new(display: &str, source: SelectionSource) -> Result<Self> {
            let (connection, screen) = x11rb::connect(Some(display))?;
            let screen = &connection.setup().roots[screen];
            let window = connection.generate_id()?;
            connection
                .create_window(
                    0,
                    window,
                    screen.root,
                    0,
                    0,
                    1,
                    1,
                    0,
                    WindowClass::INPUT_ONLY,
                    x11rb::NONE,
                    &CreateWindowAux::new().event_mask(EventMask::PROPERTY_CHANGE),
                )?
                .check()?;
            let atoms = Atoms::new(&connection)?.reply()?;
            source.wake.set_nonblocking(true)?;
            Ok(Self {
                connection,
                window,
                atoms,
                source,
                revision: u64::MAX,
                offered: Vec::new(),
                cache: HashMap::new(),
                atoms_by_name: HashMap::new(),
                incr: Vec::new(),
                pending: VecDeque::new(),
                reported_errors: 0,
                acquired_at: 0,
            })
        }

        pub(crate) fn window(&self) -> Window {
            self.window
        }

        pub(crate) fn serve<F>(mut self, mut fetch: F) -> Result<()>
        where
            F: FnMut(&str) -> Option<Shared>,
        {
            let mut buffer = [0u8; 64];
            loop {
                // Apply the newest offer before answering anything: a request that arrives together with
                // a clipboard change must see the new content, not the previous one.
                self.refresh()?;
                while let Some(event) = self.pending.pop_front() {
                    self.answer_event(event, &mut fetch);
                }
                while let Some(event) = self.connection.poll_for_event()? {
                    self.answer_event(event, &mut fetch);
                }

                let mut fds = [
                    PollFd::new(self.connection.stream(), PollFlags::IN),
                    PollFd::new(&self.source.wake, PollFlags::IN),
                ];
                poll(&mut fds, None)?;
                if fds[1].revents().contains(PollFlags::IN) {
                    let _ = (&self.source.wake).read(&mut buffer);
                }
            }
        }

        /// A single malformed or abandoned request must not terminate the wrapper, so failures are logged
        /// and the loop keeps serving.
        fn answer_event<F>(&mut self, event: Event, fetch: &mut F)
        where
            F: FnMut(&str) -> Option<Shared>,
        {
            let result = self.handle(event, fetch);
            if let Err(error) = result {
                if self.reported_errors < 5 {
                    self.reported_errors += 1;
                    eprintln!("failed to answer an isolated X11 request: {error:#}");
                } else if self.reported_errors == 5 {
                    self.reported_errors += 1;
                    eprintln!("further isolated X11 request failures are not reported");
                }
            }
        }

        fn refresh(&mut self) -> Result<()> {
            let mime_types = {
                let state = lock_state(&self.source.state);
                if state.revision == self.revision {
                    return Ok(());
                }
                state.mime_types.clone()
            };
            self.cache.clear();
            self.offered = self.offer_list(&mime_types)?;
            if self.offered.is_empty() {
                self.revision = {
                    let state = lock_state(&self.source.state);
                    state.revision
                };
                return Ok(());
            }
            if self.acquire()? {
                self.revision = {
                    let state = lock_state(&self.source.state);
                    state.revision
                };
            }
            Ok(())
        }

        /// Take the selection, returning false when another copy won the race; the caller retries on the
        /// next event instead of spinning.
        fn acquire(&mut self) -> Result<bool> {
            // A concurrent copy can move the selection on between the timestamp and the request, in which
            // case the server silently ignores us; retry once with a fresher timestamp.
            for _ in 0..2 {
                let timestamp = self.timestamp()?;
                self.connection.set_selection_owner(
                    self.window,
                    self.atoms.CLIPBOARD,
                    timestamp,
                )?;
                self.connection.flush()?;
                let owner = self
                    .connection
                    .get_selection_owner(self.atoms.CLIPBOARD)?
                    .reply()?
                    .owner;
                if owner == self.window {
                    self.acquired_at = timestamp;
                    return Ok(true);
                }
            }
            Ok(false)
        }

        /// Intern the targets we advertise: text aliases plus every mime type of the offer.
        fn offer_list(&mut self, mime_types: &[String]) -> Result<Vec<Offered>> {
            let mut offered = Vec::new();
            let text = mime_types
                .iter()
                .find(|mime| mime.starts_with("text/plain"))
                .cloned();
            if let Some(text) = text.clone() {
                for name in ["UTF8_STRING", "TEXT", "STRING", "text/plain"] {
                    offered.push(Offered {
                        atom: self.intern(name)?,
                        mime: text.clone(),
                    });
                }
            }
            for mime in mime_types {
                if mime.starts_with("text/plain")
                    || matches!(
                        mime.as_str(),
                        "UTF8_STRING"
                            | "TEXT"
                            | "STRING"
                            | "SAVE_TARGETS"
                            | "MULTIPLE"
                            | "TIMESTAMP"
                    )
                    || mime == crate::OWN_MIME
                {
                    continue;
                }
                offered.push(Offered {
                    atom: self.intern(mime)?,
                    mime: mime.clone(),
                });
            }
            Ok(offered)
        }

        fn intern(&mut self, name: &str) -> Result<Atom> {
            if let Some(atom) = self.atoms_by_name.get(name) {
                return Ok(*atom);
            }
            let atom = self
                .connection
                .intern_atom(false, name.as_bytes())?
                .reply()?
                .atom;
            self.atoms_by_name.insert(name.to_owned(), atom);
            Ok(atom)
        }

        /// Fetch a fresh server timestamp so that taking ownership is not refused as stale.
        fn timestamp(&mut self) -> Result<Timestamp> {
            self.connection.change_property(
                PropMode::REPLACE,
                self.window,
                self.atoms.PROPERTY,
                AtomEnum::STRING,
                8,
                0,
                &[],
            )?;
            self.connection.flush()?;
            loop {
                let event = self.connection.wait_for_event()?;
                if let Event::PropertyNotify(notify) = &event
                    && notify.window == self.window
                    && notify.atom == self.atoms.PROPERTY
                {
                    return Ok(notify.time);
                }
                self.pending.push_back(event);
            }
        }

        fn handle<F>(&mut self, event: Event, fetch: &mut F) -> Result<()>
        where
            F: FnMut(&str) -> Option<Shared>,
        {
            match event {
                Event::SelectionRequest(request) => self.answer(request, fetch)?,
                Event::PropertyNotify(notify)
                    if notify.state == Property::DELETE
                        && self.incr.iter().any(|incr| {
                            incr.window == notify.window && incr.property == notify.atom
                        }) =>
                {
                    self.advance(notify.window, notify.atom)?;
                }
                _ => {}
            }
            Ok(())
        }

        fn answer<F>(&mut self, request: SelectionRequestEvent, fetch: &mut F) -> Result<()>
        where
            F: FnMut(&str) -> Option<Shared>,
        {
            let property = if request.property == NONE {
                request.target
            } else {
                request.property
            };
            let mut granted = None;
            let timestamp_atom = self.intern("TIMESTAMP")?;
            if request.selection == self.atoms.CLIPBOARD && property != NONE {
                if request.target == self.atoms.TARGETS {
                    let mut atoms = Vec::with_capacity(self.offered.len() + 2);
                    atoms.push(self.atoms.TARGETS);
                    atoms.push(timestamp_atom);
                    atoms.extend(self.offered.iter().map(|offered| offered.atom));
                    let bytes: Vec<u8> = atoms.iter().flat_map(|atom| atom.to_ne_bytes()).collect();
                    self.write(
                        request.requestor,
                        property,
                        AtomEnum::ATOM.into(),
                        32,
                        &bytes,
                    )?;
                    granted = Some(property);
                } else if request.target == timestamp_atom {
                    // Clients that validate a selection ask for the time it was acquired; answering keeps
                    // them from treating the content as invalid.
                    self.write(
                        request.requestor,
                        property,
                        timestamp_atom,
                        32,
                        &self.acquired_at.to_ne_bytes(),
                    )?;
                    granted = Some(property);
                } else if let Some(mime) = self
                    .offered
                    .iter()
                    .find(|offered| offered.atom == request.target)
                    .map(|offered| offered.mime.clone())
                    && let Some(data) = self.data(&mime, fetch)
                {
                    if data.len() <= INCR_THRESHOLD {
                        self.write(request.requestor, property, request.target, 8, &data)?;
                    } else {
                        self.begin_incr(request.requestor, property, request.target, data)?;
                    }
                    granted = Some(property);
                }
            }
            self.notify(request, granted)
        }

        fn data<F>(&mut self, mime: &str, fetch: &mut F) -> Option<Shared>
        where
            F: FnMut(&str) -> Option<Shared>,
        {
            if let Some(data) = lock_state(&self.source.state).data.get(mime) {
                return Some(data.clone());
            }
            if let Some(cached) = self.cache.get(mime) {
                return cached.clone();
            }
            let fetched = fetch(mime);
            if fetched.is_some() {
                self.cache.insert(mime.to_owned(), fetched.clone());
            }
            fetched
        }

        fn write(
            &self,
            window: Window,
            property: Atom,
            type_: Atom,
            format: u8,
            data: &[u8],
        ) -> Result<()> {
            let unit = usize::from(format / 8).max(1);
            let length = u32::try_from(data.len() / unit).unwrap_or(u32::MAX);
            self.connection.change_property(
                PropMode::REPLACE,
                window,
                property,
                type_,
                format,
                length,
                data,
            )?;
            Ok(())
        }

        fn begin_incr(
            &mut self,
            window: Window,
            property: Atom,
            target: Atom,
            data: Shared,
        ) -> Result<()> {
            let length = u32::try_from(data.len()).unwrap_or(u32::MAX);
            self.write(window, property, self.atoms.INCR, 32, &length.to_ne_bytes())?;
            self.connection.change_window_attributes(
                window,
                &ChangeWindowAttributesAux::new().event_mask(EventMask::PROPERTY_CHANGE),
            )?;
            if self.incr.len() >= 8 {
                self.incr.remove(0);
            }
            self.incr.push(IncrTransfer {
                window,
                property,
                target,
                data,
                offset: 0,
            });
            Ok(())
        }

        fn advance(&mut self, window: Window, property: Atom) -> Result<()> {
            let Some(index) = self
                .incr
                .iter()
                .position(|incr| incr.window == window && incr.property == property)
            else {
                return Ok(());
            };

            // Every chunk must be consumed before the next one is written; only a consumed last chunk
            // is acknowledged with the empty property that terminates the transfer.
            let (target, data, start, end, finished) = {
                let transfer = &self.incr[index];
                if transfer.offset == transfer.data.len() {
                    let end = transfer.data.len();
                    (transfer.target, transfer.data.clone(), end, end, true)
                } else {
                    let start = transfer.offset;
                    let end = (start + INCR_CHUNK).min(transfer.data.len());
                    (transfer.target, transfer.data.clone(), start, end, false)
                }
            };

            self.write(window, property, target, 8, &data[start..end])?;
            if finished {
                self.incr.swap_remove(index);
            } else {
                self.incr[index].offset = end;
            }
            self.connection.flush()?;
            Ok(())
        }

        fn notify(&self, request: SelectionRequestEvent, property: Option<Atom>) -> Result<()> {
            let event = SelectionNotifyEvent {
                response_type: SELECTION_NOTIFY_EVENT,
                sequence: 0,
                time: request.time,
                requestor: request.requestor,
                selection: request.selection,
                target: request.target,
                property: property.unwrap_or(NONE),
            };
            self.connection
                .send_event(false, request.requestor, EventMask::NO_EVENT, event)?;
            self.connection.flush()?;
            Ok(())
        }
    }
}

pub(crate) mod wayland {
    use std::collections::HashMap;
    use std::io::Read;

    use anyhow::{Context, Result, ensure};
    use wayland_client::globals::{GlobalListContents, registry_queue_init};
    use wayland_client::protocol::wl_registry::WlRegistry;
    use wayland_client::protocol::wl_seat::WlSeat;
    use wayland_client::{Connection, Dispatch, EventQueue, Proxy, QueueHandle};
    use wayland_protocols::ext::data_control::v1::client::{
        ext_data_control_device_v1::{self, ExtDataControlDeviceV1},
        ext_data_control_manager_v1::ExtDataControlManagerV1,
        ext_data_control_offer_v1::{self, ExtDataControlOfferV1},
    };
    use wayland_protocols_wlr::data_control::v1::client::{
        zwlr_data_control_device_v1::{self, ZwlrDataControlDeviceV1},
        zwlr_data_control_manager_v1::ZwlrDataControlManagerV1,
        zwlr_data_control_offer_v1::{self, ZwlrDataControlOfferV1},
    };
    use wl_clipboard_rs::copy::Options;
    pub(crate) use wl_clipboard_rs::copy::{MimeSource, MimeType, Source};

    pub(crate) fn copy(sources: Vec<MimeSource>) -> Result<()> {
        Options::new()
            .copy_multi(sources)
            .context("failed to publish clipboard to Wayland")
    }

    /// Read one mime type from the current Wayland clipboard, used to answer X11 requests on demand.
    pub(crate) fn read(mime: &str, max_bytes: usize) -> Option<super::x11::Shared> {
        use std::sync::Arc;

        use wl_clipboard_rs::paste::{
            ClipboardType, MimeType as PasteMimeType, Seat, get_contents,
        };

        let (reader, _) = get_contents(
            ClipboardType::Regular,
            Seat::Unspecified,
            PasteMimeType::Specific(mime),
        )
        .ok()?;
        let mut data = Vec::new();
        let mut limited = reader.take(max_bytes as u64 + 1);
        limited.read_to_end(&mut data).ok()?;
        if data.len() > max_bytes {
            return None;
        }
        Some(Arc::new(data.into_boxed_slice()))
    }

    #[derive(Clone, PartialEq, Eq, Hash)]
    enum Offer {
        Ext(ExtDataControlOfferV1),
        Wlr(ZwlrDataControlOfferV1),
    }

    struct State {
        on_selection: Box<dyn FnMut(Vec<String>) + Send>,
        watching: bool,
        pending: Option<Vec<String>>,
        offers: HashMap<Offer, Vec<String>>,
        _seats: Vec<WlSeat>,
        _ext_manager: Option<ExtDataControlManagerV1>,
        _wlr_manager: Option<ZwlrDataControlManagerV1>,
        _ext_devices: Vec<ExtDataControlDeviceV1>,
        _wlr_devices: Vec<ZwlrDataControlDeviceV1>,
    }

    impl State {
        fn selected(&mut self, offer: Option<Offer>) {
            let mime_types = offer
                .as_ref()
                .and_then(|offer| self.offers.remove(offer))
                .unwrap_or_default();
            if self.watching {
                (self.on_selection)(mime_types);
            } else {
                // The selection that exists when the data devices are created must be replayed later.
                self.pending = Some(mime_types);
            }
        }
    }

    impl Dispatch<WlRegistry, GlobalListContents> for State {
        fn event(
            _state: &mut Self,
            _proxy: &WlRegistry,
            _event: <WlRegistry as Proxy>::Event,
            _data: &GlobalListContents,
            _connection: &Connection,
            _queue: &QueueHandle<Self>,
        ) {
        }
    }

    wayland_client::delegate_noop!(State: ignore WlSeat);
    wayland_client::delegate_noop!(State: ignore ExtDataControlManagerV1);
    wayland_client::delegate_noop!(State: ignore ZwlrDataControlManagerV1);

    impl Dispatch<ExtDataControlOfferV1, ()> for State {
        fn event(
            state: &mut Self,
            offer: &ExtDataControlOfferV1,
            event: ext_data_control_offer_v1::Event,
            _data: &(),
            _connection: &Connection,
            _queue: &QueueHandle<Self>,
        ) {
            if let ext_data_control_offer_v1::Event::Offer { mime_type } = event {
                state
                    .offers
                    .entry(Offer::Ext(offer.clone()))
                    .or_default()
                    .push(mime_type);
            }
        }
    }

    impl Dispatch<ZwlrDataControlOfferV1, ()> for State {
        fn event(
            state: &mut Self,
            offer: &ZwlrDataControlOfferV1,
            event: zwlr_data_control_offer_v1::Event,
            _data: &(),
            _connection: &Connection,
            _queue: &QueueHandle<Self>,
        ) {
            if let zwlr_data_control_offer_v1::Event::Offer { mime_type } = event {
                state
                    .offers
                    .entry(Offer::Wlr(offer.clone()))
                    .or_default()
                    .push(mime_type);
            }
        }
    }

    impl Dispatch<ExtDataControlDeviceV1, ()> for State {
        fn event(
            state: &mut Self,
            _device: &ExtDataControlDeviceV1,
            event: ext_data_control_device_v1::Event,
            _data: &(),
            _connection: &Connection,
            _queue: &QueueHandle<Self>,
        ) {
            if let ext_data_control_device_v1::Event::Selection { id } = event {
                state.selected(id.map(Offer::Ext));
            }
        }

        wayland_client::event_created_child!(State, ExtDataControlDeviceV1, [
            ext_data_control_device_v1::EVT_DATA_OFFER_OPCODE => (ExtDataControlOfferV1, ())
        ]);
    }

    impl Dispatch<ZwlrDataControlDeviceV1, ()> for State {
        fn event(
            state: &mut Self,
            _device: &ZwlrDataControlDeviceV1,
            event: zwlr_data_control_device_v1::Event,
            _data: &(),
            _connection: &Connection,
            _queue: &QueueHandle<Self>,
        ) {
            if let zwlr_data_control_device_v1::Event::Selection { id } = event {
                state.selected(id.map(Offer::Wlr));
            }
        }

        wayland_client::event_created_child!(State, ZwlrDataControlDeviceV1, [
            zwlr_data_control_device_v1::EVT_DATA_OFFER_OPCODE => (ZwlrDataControlOfferV1, ())
        ]);
    }

    pub(crate) struct Watcher {
        queue: EventQueue<State>,
        state: State,
    }

    impl Watcher {
        pub(crate) fn new(on_selection: impl FnMut(Vec<String>) + Send + 'static) -> Result<Self> {
            let connection = Connection::connect_to_env()
                .context("failed to connect Wayland clipboard watcher")?;
            let (globals, mut queue) = registry_queue_init::<State>(&connection)
                .context("failed to read Wayland globals")?;
            let queue_handle = queue.handle();
            let registry = globals.registry();
            let seats = globals.contents().with_list(|globals| {
                globals
                    .iter()
                    .filter(|global| {
                        global.interface == WlSeat::interface().name && global.version >= 1
                    })
                    .map(|global| {
                        registry.bind(global.name, global.version.min(2), &queue_handle, ())
                    })
                    .collect::<Vec<_>>()
            });
            ensure!(!seats.is_empty(), "Wayland compositor has no seats");

            let ext_manager = globals
                .bind::<ExtDataControlManagerV1, _, _>(&queue_handle, 1..=1, ())
                .ok();
            let wlr_manager = if ext_manager.is_none() {
                globals
                    .bind::<ZwlrDataControlManagerV1, _, _>(&queue_handle, 1..=1, ())
                    .ok()
            } else {
                None
            };
            ensure!(
                ext_manager.is_some() || wlr_manager.is_some(),
                "Wayland compositor supports neither ext-data-control nor wlr-data-control"
            );

            let ext_devices = ext_manager
                .iter()
                .flat_map(|manager| {
                    seats
                        .iter()
                        .map(|seat| manager.get_data_device(seat, &queue_handle, ()))
                })
                .collect();
            let wlr_devices = wlr_manager
                .iter()
                .flat_map(|manager| {
                    seats
                        .iter()
                        .map(|seat| manager.get_data_device(seat, &queue_handle, ()))
                })
                .collect();
            let mut state = State {
                on_selection: Box::new(on_selection),
                watching: false,
                pending: None,
                offers: HashMap::new(),
                _seats: seats,
                _ext_manager: ext_manager,
                _wlr_manager: wlr_manager,
                _ext_devices: ext_devices,
                _wlr_devices: wlr_devices,
            };
            queue
                .roundtrip(&mut state)
                .context("failed to initialize Wayland clipboard watcher")?;
            state.watching = true;
            if let Some(mime_types) = state.pending.take() {
                (state.on_selection)(mime_types);
            }
            Ok(Self { queue, state })
        }

        pub(crate) fn run(mut self) -> Result<()> {
            loop {
                self.queue
                    .blocking_dispatch(&mut self.state)
                    .context("Wayland clipboard watcher disconnected")?;
            }
        }
    }
}
