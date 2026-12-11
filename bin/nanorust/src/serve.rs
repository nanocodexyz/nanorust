use crate::http::{self, Request};
use crate::mirror::{Mirror, object_path, store_object};
use crate::store::Store;
use nanorust::batch::{self, Record, Route, Slot, Status};
use nanorust::meet::{self, Answer, Ask, Verb};
use nanorust::remote::{self, Object};
use nanorust::sha256::Digest;
use nanorust::shard;
use nanorust::tier::{Flights, Freshness, Step};
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::BufReader;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

macro_rules! say {
    ($($argument:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stdout(), $($argument)*);
    }};
}

pub const SERVE_CONNECTIONS_MAX: usize = 2048;
pub const SERVE_IDLE_TIMEOUT: Duration = Duration::from_secs(10);
pub const SERVE_GC_INTERVAL: Duration = Duration::from_secs(600);
pub const SERVE_LISTEN_DEFAULT: &str = "127.0.0.1:7878";
pub const FORWARD_QUEUE_MAX: usize = 4096;
pub const FLIGHT_WAIT_MAX: Duration = http::IO_TIMEOUT;
pub const UPSTREAM_IDLE_MAX: usize = 128;
pub const WATCH_INTERVAL: Duration = Duration::from_millis(500);

pub struct Idle {
    pub bound_ms: u64,
    pub current: Box<dyn Fn() -> bool + Send>,
    pub retire: Box<dyn Fn() + Send>,
}

#[derive(Default)]
pub struct Hooks {
    pub listener: Option<http::Listener>,
    pub identity: Option<String>,
    pub upstream_down: Option<PathBuf>,
    pub idle: Option<Idle>,
}

const COUNTERS: [&str; 25] = [
    "requests",
    "connections_total",
    "connections_refused",
    "lookups",
    "lookup_hits",
    "hits",
    "misses",
    "coalesced",
    "upstream_lookups",
    "upstream_objects",
    "upstream_errors",
    "upstream_connects",
    "bytes_in",
    "bytes_out",
    "uploads_stored",
    "uploads_refused",
    "forward_queued",
    "forward_sent",
    "forward_dropped",
    "lease_claims",
    "lease_granted",
    "lease_held",
    "lease_released",
    "lease_lost",
    "lease_forwarded",
];

#[derive(Default)]
struct Stats {
    counters: [AtomicU64; COUNTERS.len()],
    open: AtomicUsize,
    peak: AtomicUsize,
    busy: AtomicUsize,
    last_ms: AtomicU64,
    identity: Option<String>,
}

impl Stats {
    fn add(&self, name: &str, value: u64) {
        let index = COUNTERS.iter().position(|counter| *counter == name).expect("a known counter");
        self.counters[index].fetch_add(value, Ordering::Relaxed);
    }

    fn render(&self) -> String {
        let mut out: String = COUNTERS
            .iter()
            .zip(&self.counters)
            .map(|(name, value)| format!("{name} {}\n", value.load(Ordering::Relaxed)))
            .collect();
        out.push_str(&format!("connections_open {}\n", self.open.load(Ordering::Relaxed)));
        out.push_str(&format!("connections_peak {}\n", self.peak.load(Ordering::Relaxed)));
        out.push_str(&format!("busy {}\n", self.busy.load(Ordering::Relaxed)));
        out.push_str("batch 1\n");
        if let Some(identity) = &self.identity {
            out.push_str(&format!("{}{identity}\n", nanorust::node::NODE_STATS_LINE));
        }
        out
    }
}

struct Forward {
    family: Digest,
    objects: Vec<Object>,
}

struct Tier {
    urls: String,
    token: Option<String>,
    flights: Mutex<Flights>,
    landed: Condvar,
    fresh: Mutex<Freshness>,
    queue: Mutex<VecDeque<Forward>>,
    queued: Condvar,
    pending: Mutex<BTreeMap<Digest, usize>>,
    drained: Condvar,
    idle: Mutex<Vec<Mirror>>,
    down: Option<PathBuf>,
}

struct Server {
    store: Arc<Store>,
    read_only: bool,
    token: Option<String>,
    stats: Stats,
    tier: Option<Tier>,
    leases: Mutex<meet::Table>,
    clock: Instant,
}

struct Reply {
    status: u16,
    body: Vec<u8>,
}

fn reply(status: u16, body: impl Into<Vec<u8>>) -> Reply {
    Reply { status, body: body.into() }
}

fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX))
}

fn flag<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    args.iter()
        .position(|arg| arg == name)
        .and_then(|index| args.get(index + 1))
        .map(String::as_str)
}

impl Server {
    fn upstream<T>(&self, tier: &Tier, work: impl FnOnce(&Mirror) -> Result<T, String>) -> Result<T, String> {
        let pooled = tier.idle.lock().expect("idle").pop();
        let mirror = match pooled {
            Some(mirror) => mirror,
            None => Mirror::new(&tier.urls, tier.token.clone(), tier.down.clone())?,
        };
        if mirror.recently_down() {
            tier.idle.lock().expect("idle").push(mirror);
            return Err("upstream recently down".to_string());
        }
        let before = mirror.connects();
        let out = work(&mirror);
        self.stats.add("upstream_connects", mirror.connects() - before);
        if out.is_ok() {
            let mut idle = tier.idle.lock().expect("idle");
            if idle.len() < UPSTREAM_IDLE_MAX {
                idle.push(mirror);
            }
        }
        out
    }

    fn manifests_newest(&self, pre_key: &Digest) -> Vec<Digest> {
        let mut entries: Vec<(SystemTime, Digest)> = fs::read_dir(self.store.layout.manifest_dir(pre_key))
            .map(|entries| {
                entries
                    .filter_map(Result::ok)
                    .filter_map(|entry| {
                        let digest = entry.file_name().to_str().and_then(Digest::from_hex)?;
                        let modified = entry.metadata().and_then(|metadata| metadata.modified()).unwrap_or(UNIX_EPOCH);
                        Some((modified, digest))
                    })
                    .collect()
            })
            .unwrap_or_default();
        entries.sort_by(|a, b| b.cmp(a));
        entries.truncate(batch::LOOKUP_MANIFESTS_MAX);
        entries.into_iter().map(|(_, digest)| digest).collect()
    }

    fn records(&self, objects: &[Object]) -> Vec<Record> {
        let sizes: Vec<Option<u64>> = objects
            .iter()
            .map(|object| match object {
                Object::Manifests(_) => None,
                _ => fs::metadata(object_path(&self.store, object))
                    .ok()
                    .filter(fs::Metadata::is_file)
                    .map(|metadata| metadata.len()),
            })
            .collect();
        objects
            .iter()
            .zip(batch::plan(&sizes))
            .map(|(object, slot)| {
                let status = match slot {
                    Slot::Missing => Status::Missing,
                    Slot::Deferred => Status::Deferred,
                    Slot::Large => Status::Large,
                    Slot::Inline => match fs::read(object_path(&self.store, object)) {
                        Ok(bytes) => {
                            if let Object::Action(key) = object {
                                self.store.touch_action(key);
                            }
                            Status::Present(bytes)
                        }
                        Err(_) => Status::Missing,
                    },
                };
                match status {
                    Status::Missing => self.stats.add("misses", 1),
                    _ => self.stats.add("hits", 1),
                }
                Record {
                    object: object.clone(),
                    status,
                }
            })
            .collect()
    }

    fn wait_flights(&self, tier: &Tier, objects: &[Object]) {
        let mut flights = tier.flights.lock().expect("flights");
        for object in objects {
            while flights.in_flight(object) {
                let (next, timeout) = tier.landed.wait_timeout(flights, FLIGHT_WAIT_MAX).expect("flights");
                flights = next;
                if timeout.timed_out() {
                    break;
                }
            }
        }
    }

    fn land(&self, tier: &Tier, objects: &[Object]) {
        let mut flights = tier.flights.lock().expect("flights");
        let joined: u64 = objects.iter().map(|object| flights.finish(object)).sum();
        drop(flights);
        self.stats.add("coalesced", joined);
        tier.landed.notify_all();
    }

    fn obtain(&self, family: &Digest, objects: &[Object]) {
        let Some(tier) = &self.tier else { return };
        let (mut lead, mut wait) = (Vec::new(), Vec::new());
        {
            let mut flights = tier.flights.lock().expect("flights");
            for object in objects {
                let local = matches!(object, Object::Manifests(_)) || object_path(&self.store, object).is_file();
                match flights.plan(object, local) {
                    Step::Local => {}
                    Step::Fetch => lead.push(object.clone()),
                    Step::Wait => wait.push(object.clone()),
                }
            }
        }
        if !lead.is_empty() {
            let fetched = self.upstream(tier, |mirror| match lead.as_slice() {
                [one] => mirror.fetch_any(&self.store, one).map(|_| ()),
                _ => mirror.fetch_objects(&self.store, family, &lead),
            });
            if fetched.is_err() {
                self.stats.add("upstream_errors", 1);
            }
            let landed = lead.iter().filter(|object| object_path(&self.store, object).is_file()).count();
            self.stats.add("upstream_objects", landed as u64);
            self.land(tier, &lead);
        }
        if !wait.is_empty() {
            self.wait_flights(tier, &wait);
        }
    }

    fn refresh(&self, pre_key: &Digest) {
        let Some(tier) = &self.tier else { return };
        if tier.fresh.lock().expect("fresh").fresh(pre_key, now_ms()) {
            return;
        }
        let object = Object::Manifests(*pre_key);
        let step = tier.flights.lock().expect("flights").plan(&object, false);
        match step {
            Step::Local => {}
            Step::Wait => self.wait_flights(tier, std::slice::from_ref(&object)),
            Step::Fetch => {
                self.stats.add("upstream_lookups", 1);
                let pulled = self.upstream(tier, |mirror| mirror.pull_manifests(&self.store, pre_key));
                match pulled {
                    Ok(_) => tier.fresh.lock().expect("fresh").refreshed(pre_key, now_ms()),
                    Err(_) => self.stats.add("upstream_errors", 1),
                }
                self.land(tier, std::slice::from_ref(&object));
            }
        }
    }

    fn forward(&self, family: Digest, objects: Vec<Object>) {
        let Some(tier) = &self.tier else { return };
        let mut queue = tier.queue.lock().expect("queue");
        if queue.len() >= FORWARD_QUEUE_MAX {
            self.stats.add("forward_dropped", 1);
            return;
        }
        queue.push_back(Forward { family, objects });
        *tier.pending.lock().expect("pending").entry(family).or_insert(0) += 1;
        drop(queue);
        self.stats.add("forward_queued", 1);
        tier.queued.notify_one();
    }

    fn forwarder(self: Arc<Server>) {
        let Some(tier) = &self.tier else { return };
        let mut upstream: Option<Mirror> = None;
        loop {
            let next = {
                let mut queue = tier.queue.lock().expect("queue");
                loop {
                    if let Some(next) = queue.pop_front() {
                        break next;
                    }
                    queue = tier.queued.wait(queue).expect("queue");
                }
            };
            if upstream.is_none() {
                upstream = Mirror::new(&tier.urls, tier.token.clone(), tier.down.clone()).ok();
            }
            let pushed = match &upstream {
                Some(mirror) => mirror.push_objects(&self.store, &next.family, &next.objects, None),
                None => Err("no upstream".to_string()),
            };
            match pushed {
                Ok(_) => self.stats.add("forward_sent", 1),
                Err(_) => {
                    self.stats.add("upstream_errors", 1);
                    upstream = None;
                }
            }
            let mut pending = tier.pending.lock().expect("pending");
            if let Some(count) = pending.get_mut(&next.family) {
                *count -= 1;
                if *count == 0 {
                    pending.remove(&next.family);
                }
            }
            drop(pending);
            tier.drained.notify_all();
        }
    }

    fn pending(&self) -> usize {
        self.tier
            .as_ref()
            .map_or(0, |tier| tier.pending.lock().expect("pending").values().sum())
    }

    fn watch(self: Arc<Server>, idle: Idle) {
        let mut retired_ms: Option<u64> = None;
        loop {
            std::thread::sleep(WATCH_INTERVAL);
            let activity = nanorust::node::Activity {
                now_ms: now_ms(),
                last_ms: self.stats.last_ms.load(Ordering::SeqCst),
                retired_ms,
                open: self.stats.open.load(Ordering::SeqCst),
                pending: self.pending(),
                current: retired_ms.is_none() && (idle.current)(),
                bound_ms: idle.bound_ms,
            };
            match nanorust::node::watch(&activity) {
                nanorust::node::Watch::Stay => {}
                nanorust::node::Watch::Retire => {
                    (idle.retire)();
                    say!(
                        "nanorust node: idle {} ms, retiring",
                        activity.now_ms.saturating_sub(activity.last_ms)
                    );
                    retired_ms = Some(activity.now_ms);
                }
                nanorust::node::Watch::Exit => {
                    say!("nanorust node: exiting");
                    std::process::exit(0);
                }
            }
        }
    }

    fn lookup(&self, pre_key: &Digest) -> Reply {
        self.stats.add("lookups", 1);
        self.refresh(pre_key);
        let manifests = self.manifests_newest(pre_key);
        let mut objects = Vec::with_capacity(manifests.len() * 2);
        for manifest in &manifests {
            objects.push(Object::Manifest(*pre_key, *manifest));
            objects.push(Object::Action(nanorust::key::action_key(pre_key, manifest)));
        }
        if !manifests.is_empty() {
            self.stats.add("lookup_hits", 1);
        }
        reply(200, batch::encode_records(&self.records(&objects)))
    }

    fn batch(&self, route: Route, family: &Digest, request: &Request) -> Reply {
        match (request.method.as_str(), route) {
            ("GET", Route::Lookup) => self.lookup(family),
            ("POST", Route::Fetch) => match batch::decode_wants(&request.body) {
                Err(error) => reply(400, format!("{error}\n")),
                Ok(wants) => {
                    self.obtain(family, &wants);
                    reply(200, batch::encode_records(&self.records(&wants)))
                }
            },
            ("POST", Route::Missing) => match batch::decode_wants(&request.body) {
                Err(error) => reply(400, format!("{error}\n")),
                Ok(wants) => {
                    let absent: Vec<Object> = wants
                        .into_iter()
                        .filter(|object| !object_path(&self.store, object).is_file())
                        .collect();
                    reply(200, batch::encode_wants(&absent))
                }
            },
            ("POST", Route::Upload) if self.read_only => reply(403, "read-only\n"),
            ("POST", Route::Upload) => self.upload(family, &request.body),
            _ => reply(405, ""),
        }
    }

    fn upload(&self, family: &Digest, body: &[u8]) -> Reply {
        let records = match batch::decode_records(body) {
            Ok(records) => records,
            Err(error) => return reply(400, format!("{error}\n")),
        };
        for record in &records {
            let checked = match &record.status {
                Status::Present(bytes) => nanorust::tier::admit(&record.object, bytes),
                _ => Err("an upload record has no bytes".to_string()),
            };
            if let Err(error) = checked {
                self.stats.add("uploads_refused", 1);
                return reply(400, format!("{:?}: {error}\n", record.object));
            }
        }
        let mut stored = 0u64;
        for record in &records {
            let Status::Present(bytes) = &record.status else { continue };
            match store_object(&self.store, &record.object, bytes) {
                Ok(true) => stored += 1,
                Ok(false) => {}
                Err(error) => return reply(500, format!("{error}\n")),
            }
        }
        self.stats.add("uploads_stored", stored);
        self.forward(*family, records.into_iter().map(|record| record.object).collect());
        reply(200, format!("stored {stored}\n"))
    }

    fn object(&self, object: &Object, request: &Request) -> Reply {
        let path = object_path(&self.store, object);
        match (request.method.as_str(), object) {
            ("GET", Object::Manifests(pre_key)) => {
                self.refresh(pre_key);
                let mut names: Vec<String> = self.manifests_newest(pre_key).iter().map(Digest::hex).collect();
                names.sort();
                let body: String = names.iter().map(|name| format!("{name}\n")).collect();
                reply(if names.is_empty() { 404 } else { 200 }, body)
            }
            ("GET", _) => {
                self.obtain(&shard::key_of(object), std::slice::from_ref(object));
                match fs::read(&path) {
                    Ok(bytes) => {
                        if let Object::Action(key) = object {
                            self.store.touch_action(key);
                        }
                        self.stats.add("hits", 1);
                        reply(200, bytes)
                    }
                    Err(_) => {
                        self.stats.add("misses", 1);
                        reply(404, "")
                    }
                }
            }
            ("HEAD", _) => reply(if path.is_file() { 200 } else { 404 }, ""),
            ("PUT", _) if self.read_only => reply(403, "read-only\n"),
            ("PUT", _) => match store_object(&self.store, object, &request.body) {
                Err(error) => {
                    self.stats.add("uploads_refused", 1);
                    reply(400, format!("{error}\n"))
                }
                Ok(false) => reply(200, ""),
                Ok(true) => {
                    self.stats.add("uploads_stored", 1);
                    self.forward(shard::key_of(object), vec![object.clone()]);
                    reply(201, "")
                }
            },
            _ => reply(405, ""),
        }
    }

    fn drain(&self, tier: &Tier, family: &Digest) {
        let deadline = Instant::now() + FLIGHT_WAIT_MAX;
        let mut pending = tier.pending.lock().expect("pending");
        while pending.contains_key(family) {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return;
            }
            pending = tier.drained.wait_timeout(pending, left).expect("pending").0;
        }
    }

    fn lease(&self, pre_key: &Digest, key: &Digest, request: &Request) -> Reply {
        if self.read_only {
            return reply(404, "no leases on a read-only server\n");
        }
        if request.method != "POST" {
            return reply(405, "");
        }
        let ask = match Ask::decode(&request.body) {
            Ok(ask) => ask,
            Err(error) => return reply(400, format!("{error}\n")),
        };
        if ask.verb == Verb::Claim {
            self.stats.add("lease_claims", 1);
        }
        let mut answer = None;
        if let Some(tier) = &self.tier {
            if ask.verb == Verb::Release {
                self.drain(tier, pre_key);
            }
            match self.upstream(tier, |mirror| mirror.meet(pre_key, key, &ask)) {
                Ok(Some(forwarded)) => {
                    self.stats.add("lease_forwarded", 1);
                    if matches!(forwarded, Answer::Granted { .. }) {
                        tier.fresh.lock().expect("fresh").forget(pre_key);
                    }
                    answer = Some(forwarded);
                }
                Ok(None) => {}
                Err(_) => self.stats.add("upstream_errors", 1),
            }
        }
        let answer = answer.unwrap_or_else(|| {
            let now_ms = u64::try_from(self.clock.elapsed().as_millis()).unwrap_or(u64::MAX);
            self.leases.lock().expect("leases").decide(key, &ask, now_ms)
        });
        match answer {
            Answer::Granted { .. } => self.stats.add("lease_granted", 1),
            Answer::Held { .. } => self.stats.add("lease_held", 1),
            Answer::Released => self.stats.add("lease_released", 1),
            Answer::Lost => self.stats.add("lease_lost", 1),
            Answer::Full => {}
        }
        reply(answer.status(), answer.encode())
    }

    fn handle(&self, request: &Request) -> Reply {
        if self.token.is_some() && request.token != self.token {
            return reply(401, "token required\n");
        }
        if request.path == batch::STATS_PATH {
            return match request.method.as_str() {
                "GET" => reply(200, self.stats.render()),
                _ => reply(405, ""),
            };
        }
        if let Some((pre_key, key)) = meet::parse_path(&request.path) {
            return self.lease(&pre_key, &key, request);
        }
        if let Some((route, family)) = batch::parse_route(&request.path) {
            return self.batch(route, &family, request);
        }
        match remote::parse_path(&request.path) {
            Some(object) => self.object(&object, request),
            None => reply(404, "no such object\n"),
        }
    }

    fn connection(&self, stream: http::Stream) -> std::io::Result<()> {
        stream.set_timeouts(SERVE_IDLE_TIMEOUT, http::IO_TIMEOUT)?;
        let mut writer = stream.try_clone()?;
        let mut reader = BufReader::new(stream);
        let body_max = remote::OBJECT_BYTES_MAX.max(batch::FRAME_BYTES_MAX);
        loop {
            let request = match http::read_request(&mut reader, body_max) {
                Ok(request) => request,
                Err(error) if error.kind() == std::io::ErrorKind::InvalidData => {
                    return http::respond(&mut writer, 400, format!("{error}\n").as_bytes(), false);
                }
                Err(_) => return Ok(()),
            };
            self.stats.add("requests", 1);
            self.stats.last_ms.store(now_ms(), Ordering::SeqCst);
            self.stats.add("bytes_in", request.body.len() as u64);
            self.stats.busy.fetch_add(1, Ordering::SeqCst);
            let answer = self.handle(&request);
            self.stats.busy.fetch_sub(1, Ordering::SeqCst);
            self.stats.last_ms.store(now_ms(), Ordering::SeqCst);
            self.stats.add("bytes_out", answer.body.len() as u64);
            let body = if request.method == "HEAD" { &[][..] } else { &answer.body[..] };
            http::respond(&mut writer, answer.status, body, !request.close)?;
            if request.close {
                return Ok(());
            }
        }
    }
}

pub fn serve(store: Store, args: &[String]) -> i32 {
    serve_with(store, args, Hooks::default())
}

pub fn serve_with(store: Store, args: &[String], hooks: Hooks) -> i32 {
    let listen = flag(args, "--listen").unwrap_or(SERVE_LISTEN_DEFAULT);
    let read_only = args.iter().any(|arg| arg == "--read-only");
    let limit = match flag(args, "--max-size") {
        None if args.iter().any(|arg| arg == "--max-size") => {
            eprintln!("nanorust store serve: --max-size needs a size like 40G");
            return 2;
        }
        None => None,
        Some(text) => match crate::storecmd::parse_size(text) {
            Some(bytes) => Some(bytes),
            None => {
                eprintln!("nanorust store serve: --max-size needs a size like 40G");
                return 2;
            }
        },
    };
    let token = std::env::var("NANORUST_REMOTE_TOKEN").ok().filter(|token| !token.is_empty());
    let tier = match flag(args, "--upstream") {
        None if args.iter().any(|arg| arg == "--upstream") => {
            eprintln!("nanorust store serve: --upstream needs a URL like http://cache:7878");
            return 2;
        }
        None => None,
        Some(urls) => {
            let upstream_token = std::env::var("NANORUST_UPSTREAM_TOKEN")
                .ok()
                .filter(|token| !token.is_empty())
                .or_else(|| token.clone());
            if let Err(error) = Mirror::new(urls, upstream_token.clone(), None) {
                eprintln!("nanorust store serve: --upstream {urls}: {error}");
                return 2;
            }
            Some(Tier {
                urls: urls.to_string(),
                token: upstream_token,
                flights: Mutex::new(Flights::default()),
                landed: Condvar::new(),
                fresh: Mutex::new(Freshness::default()),
                queue: Mutex::new(VecDeque::new()),
                queued: Condvar::new(),
                pending: Mutex::new(BTreeMap::new()),
                drained: Condvar::new(),
                idle: Mutex::new(Vec::new()),
                down: hooks.upstream_down.clone(),
            })
        }
    };
    let listener = match hooks.listener {
        Some(listener) => listener,
        None => match http::bind(listen) {
            Ok(listener) => listener,
            Err(error) => {
                eprintln!("nanorust store serve: cannot listen on {listen}: {error}");
                return 1;
            }
        },
    };
    say!(
        "nanorust store serve: {} on http://{listen}{}{}{}",
        store.layout.root.display(),
        if read_only { ", read-only" } else { "" },
        if token.is_some() { ", token required" } else { "" },
        tier.as_ref().map(|tier| format!(", upstream {}", tier.urls)).unwrap_or_default()
    );
    let server = Arc::new(Server {
        store: Arc::new(store),
        read_only,
        token,
        stats: Stats {
            last_ms: AtomicU64::new(now_ms()),
            identity: hooks.identity,
            ..Stats::default()
        },
        tier,
        leases: Mutex::new(meet::Table::default()),
        clock: Instant::now(),
    });
    if let Some(limit) = limit {
        let collected = server.store.clone();
        std::thread::spawn(move || {
            loop {
                crate::storecmd::gc(&collected, limit);
                std::thread::sleep(SERVE_GC_INTERVAL);
            }
        });
    }
    if server.tier.is_some() {
        let forwarder = server.clone();
        std::thread::spawn(move || forwarder.forwarder());
    }
    if let Some(idle) = hooks.idle {
        let watcher = server.clone();
        std::thread::spawn(move || watcher.watch(idle));
    }
    loop {
        let Ok(mut stream) = listener.accept() else { continue };
        server.stats.add("connections_total", 1);
        if server.stats.open.load(Ordering::SeqCst) >= SERVE_CONNECTIONS_MAX {
            server.stats.add("connections_refused", 1);
            let _ = http::respond(&mut stream, 503, b"busy\n", false);
            continue;
        }
        let open = server.stats.open.fetch_add(1, Ordering::SeqCst) + 1;
        server.stats.peak.fetch_max(open, Ordering::SeqCst);
        let server = server.clone();
        std::thread::spawn(move || {
            let _ = server.connection(stream);
            server.stats.open.fetch_sub(1, Ordering::SeqCst);
        });
    }
}
