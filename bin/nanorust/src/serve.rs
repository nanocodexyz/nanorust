use crate::config::{FileStamp, TokenSource, file_stamp};
use crate::http::{self, RequestBuffers, S3Client, S3Config, s3_manifest_prefix, s3_object_key};
use crate::http::{Mirror, object_path, store_object_verified};
use crate::store::Store;
use nanorust::batch::{self, BorrowedRecord, BorrowedStatus, Route, Slot};
use nanorust::cas_core::{
    CACHE_EPOCH_NAMESPACES_DEFAULT, CacheEpochTable, EvictedObject, FLIGHT_SLOTS_PER_SHARD_DEFAULT, FRESH_SLOTS_PER_SHARD_DEFAULT,
    FlightKey, FlightShard, FlightStep, FreshnessShard, HOT_CACHE_BYTES_DEFAULT, HOT_CACHE_ENTRY_BYTES_MAX,
    HOT_CACHE_SLOTS_PER_SHARD_DEFAULT, HotCacheShard, INDEX_SLOTS_PER_SHARD_DEFAULT, LEASE_SLOTS_PER_SHARD_DEFAULT, LeaseShard,
    MANIFEST_RING_PER_KEY_MAX, ManifestEntry, ManifestShard, OBJECT_SLOTS_PER_SHARD_DEFAULT, ObjectKey, ObjectKind, ObjectShard,
    PutOutcome, Refusal, SESSION_PIN_SESSIONS_DEFAULT, SHARD_COUNT, SHARD_MASK, SLAB_BYTES_MAX, SessionPinTable,
    hot_cache_shard_budget_bytes, shard_budget_bytes, shard_of_digest,
};
use nanorust::meet::{self, Answer, Ask, Verb};
use nanorust::remote::{self, Object};
use nanorust::sha256::Digest;
use nanorust::shard;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::{self, BufReader, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

macro_rules! say {
    ($($argument:tt)*) => {{
        use std::io::Write as _;
        let mut out = std::io::stdout();
        let _ = writeln!(out, $($argument)*);
        let _ = out.flush();
    }};
}

pub const SERVE_CONNECTIONS_MAX: usize = 2048;
pub const SERVE_WORKERS_MIN: usize = 16;
pub const SERVE_WORKERS_DEFAULT_MAX: usize = 64;
pub const SERVE_WORKERS_MAX: usize = 128;
pub const SERVE_PIPELINE_BURST_MAX: usize = 16;
pub const SERVE_SLAB_BYTES_INITIAL: usize = 256 * 1024;
pub const SERVE_SLAB_BYTES_RETAIN_MAX: usize = SLAB_BYTES_MAX;
pub const SERVE_IDLE_TIMEOUT: Duration = Duration::from_secs(60);
pub const SERVE_REAP_INTERVAL: Duration = Duration::from_secs(1);
pub const SERVE_LISTEN_DEFAULT: &str = "127.0.0.1:7878";
pub const FORWARD_QUEUE_MAX: usize = 4096;
pub const FORWARD_WORKERS_MAX: usize = 16;
pub const FLIGHT_WAIT_MAX: Duration = http::IO_TIMEOUT;
pub const WATCH_INTERVAL: Duration = Duration::from_millis(500);

const ZERO_DIGEST: Digest = Digest([0u8; 32]);

#[cfg(target_os = "linux")]
const EPOLL_CLOEXEC: i32 = 0x80000;
#[cfg(target_os = "linux")]
const EPOLL_CTL_ADD: i32 = 1;
#[cfg(target_os = "linux")]
const EPOLL_CTL_DEL: i32 = 2;
#[cfg(target_os = "linux")]
const EPOLL_CTL_MOD: i32 = 3;
#[cfg(target_os = "linux")]
const EPOLLIN: u32 = 0x001;
#[cfg(target_os = "linux")]
const EPOLLRDHUP: u32 = 0x2000;
#[cfg(target_os = "linux")]
const EPOLLONESHOT: u32 = 1 << 30;
#[cfg(target_os = "linux")]
const EPOLL_EVENTS_MAX: usize = 256;
#[cfg(target_os = "linux")]
const EPOLL_WAIT_MILLISECONDS: i32 = 250;

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[cfg_attr(target_arch = "x86_64", repr(C, packed))]
#[cfg_attr(not(target_arch = "x86_64"), repr(C))]
struct EpollEvent {
    events: u32,
    data: u64,
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn epoll_create1(flags: i32) -> i32;
    fn epoll_ctl(epfd: i32, op: i32, fd: i32, event: *mut EpollEvent) -> i32;
    fn epoll_wait(epfd: i32, events: *mut EpollEvent, maxevents: i32, timeout: i32) -> i32;
    fn close(fd: i32) -> i32;
}

#[cfg(target_os = "linux")]
struct EpollFd(i32);

#[cfg(target_os = "linux")]
impl EpollFd {
    fn open() -> io::Result<Self> {
        let fd = unsafe { epoll_create1(EPOLL_CLOEXEC) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(EpollFd(fd))
    }

    fn add_oneshot(&self, fd: i32, slot_id: usize) -> io::Result<()> {
        let mut ev = EpollEvent {
            events: EPOLLIN | EPOLLRDHUP | EPOLLONESHOT,
            data: slot_id as u64,
        };
        if unsafe { epoll_ctl(self.0, EPOLL_CTL_ADD, fd, &mut ev) } < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    fn mod_oneshot(&self, fd: i32, slot_id: usize) -> io::Result<()> {
        let mut ev = EpollEvent {
            events: EPOLLIN | EPOLLRDHUP | EPOLLONESHOT,
            data: slot_id as u64,
        };
        if unsafe { epoll_ctl(self.0, EPOLL_CTL_MOD, fd, &mut ev) } < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    fn del(&self, fd: i32) {
        unsafe {
            let _ = epoll_ctl(self.0, EPOLL_CTL_DEL, fd, std::ptr::null_mut());
        }
    }

    fn wait(&self, events: &mut [EpollEvent; EPOLL_EVENTS_MAX], timeout_ms: i32) -> io::Result<usize> {
        let count = unsafe { epoll_wait(self.0, events.as_mut_ptr(), events.len() as i32, timeout_ms) };
        if count < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::Interrupted {
                return Ok(0);
            }
            return Err(err);
        }
        Ok(count as usize)
    }
}

#[cfg(target_os = "linux")]
impl Drop for EpollFd {
    fn drop(&mut self) {
        unsafe {
            let _ = close(self.0);
        }
    }
}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Read,
    Write,
}

#[derive(Default)]
struct TokenListCache {
    stamp: Option<FileStamp>,
    tokens: BTreeSet<String>,
}

struct TokenListFile {
    path: PathBuf,
    cache: RwLock<TokenListCache>,
}

impl TokenListFile {
    fn new(path: PathBuf) -> TokenListFile {
        let file = TokenListFile {
            path,
            cache: RwLock::new(TokenListCache::default()),
        };
        let _ = file.reload_if_changed(file_stamp(&file.path));
        file
    }

    fn reload_if_changed(&self, stamp: Option<FileStamp>) -> bool {
        let mut cache = self.cache.write().unwrap_or_else(|poisoned| poisoned.into_inner());
        if cache.stamp == stamp && stamp.is_some() {
            return false;
        }
        if stamp.is_none() {
            cache.stamp = None;
            cache.tokens.clear();
            return true;
        }
        let tokens = fs::read_to_string(&self.path)
            .ok()
            .map(|text| remote::parse_token_list(&text).into_iter().collect())
            .unwrap_or_default();
        cache.tokens = tokens;
        cache.stamp = stamp;
        true
    }

    fn matches(&self, candidate: &str) -> bool {
        let stamp = file_stamp(&self.path);
        {
            let cache = self.cache.read().unwrap_or_else(|poisoned| poisoned.into_inner());
            if cache.stamp == stamp {
                return cache
                    .tokens
                    .iter()
                    .any(|token| remote::constant_time_eq(token.as_bytes(), candidate.as_bytes()));
            }
        }
        let _ = self.reload_if_changed(stamp);
        let cache = self.cache.read().unwrap_or_else(|poisoned| poisoned.into_inner());
        cache
            .tokens
            .iter()
            .any(|token| remote::constant_time_eq(token.as_bytes(), candidate.as_bytes()))
    }
}

struct Auth {
    enabled: bool,
    write_tokens: BTreeSet<String>,
    read_tokens: BTreeSet<String>,
    write_files: Vec<TokenListFile>,
    read_files: Vec<TokenListFile>,
}

impl Auth {
    fn authenticate(&self, token: Option<&str>) -> Option<Role> {
        if !self.enabled {
            return Some(Role::Write);
        }
        let candidate = token.filter(|value| !value.is_empty())?;
        if self
            .write_tokens
            .iter()
            .any(|expected| remote::constant_time_eq(expected.as_bytes(), candidate.as_bytes()))
            || self.write_files.iter().any(|file| file.matches(candidate))
        {
            return Some(Role::Write);
        }
        if self
            .read_tokens
            .iter()
            .any(|expected| remote::constant_time_eq(expected.as_bytes(), candidate.as_bytes()))
            || self.read_files.iter().any(|file| file.matches(candidate))
        {
            return Some(Role::Read);
        }
        None
    }
}

#[derive(Default)]
struct Stats {
    entries: AtomicU64,
    bytes: AtomicU64,
    hits: AtomicU64,
    misses: AtomicU64,
    uploads_accepted: AtomicU64,
    uploads_rejected: AtomicU64,
    quarantine_uploads: AtomicU64,
    requests: AtomicU64,
    connections_total: AtomicU64,
    connections_refused: AtomicU64,
    lookups: AtomicU64,
    lookup_hits: AtomicU64,
    coalesced: AtomicU64,
    upstream_lookups: AtomicU64,
    upstream_objects: AtomicU64,
    upstream_errors: AtomicU64,
    upstream_connects: AtomicU64,
    bytes_in: AtomicU64,
    bytes_out: AtomicU64,
    forward_queued: AtomicU64,
    forward_sent: AtomicU64,
    forward_dropped: AtomicU64,
    lease_claims: AtomicU64,
    lease_granted: AtomicU64,
    lease_held: AtomicU64,
    lease_released: AtomicU64,
    lease_lost: AtomicU64,
    lease_forwarded: AtomicU64,
    open: AtomicUsize,
    peak: AtomicUsize,
    busy: AtomicUsize,
    last_ms: AtomicU64,
    identity: Option<String>,
}

impl Stats {
    fn write_json_into(&self, uptime_secs: u64, out: &mut Vec<u8>) {
        use std::io::Write as _;
        out.clear();
        let entries = self.entries.load(Ordering::Relaxed);
        let bytes = self.bytes.load(Ordering::Relaxed);
        let hits = self.hits.load(Ordering::Relaxed);
        let misses = self.misses.load(Ordering::Relaxed);
        let uploads_accepted = self.uploads_accepted.load(Ordering::Relaxed);
        let uploads_rejected = self.uploads_rejected.load(Ordering::Relaxed);
        let quarantine_uploads = self.quarantine_uploads.load(Ordering::Relaxed);
        match &self.identity {
            Some(identity) => {
                let _ = writeln!(
                    out,
                    "{{\"entries\":{entries},\"bytes\":{bytes},\"hits\":{hits},\"misses\":{misses},\"uploads_accepted\":{uploads_accepted},\"uploads_rejected\":{uploads_rejected},\"quarantine_uploads\":{quarantine_uploads},\"uptime_secs\":{uptime_secs},\"node\":\"{identity}\"}}"
                );
            }
            None => {
                let _ = writeln!(
                    out,
                    "{{\"entries\":{entries},\"bytes\":{bytes},\"hits\":{hits},\"misses\":{misses},\"uploads_accepted\":{uploads_accepted},\"uploads_rejected\":{uploads_rejected},\"quarantine_uploads\":{quarantine_uploads},\"uptime_secs\":{uptime_secs}}}"
                );
            }
        }
    }

    fn write_status_json_into(&self, uptime_secs: u64, namespace: &str, cache_epoch: &str, out: &mut Vec<u8>) {
        use std::io::Write as _;
        out.clear();
        let entries = self.entries.load(Ordering::Relaxed);
        let bytes = self.bytes.load(Ordering::Relaxed);
        let hits = self.hits.load(Ordering::Relaxed);
        let misses = self.misses.load(Ordering::Relaxed);
        match &self.identity {
            Some(identity) => {
                let _ = writeln!(
                    out,
                    "{{\"namespace\":\"{namespace}\",\"cache_epoch\":\"{cache_epoch}\",\"entries\":{entries},\"bytes\":{bytes},\"hits\":{hits},\"misses\":{misses},\"uptime_secs\":{uptime_secs},\"node\":\"{identity}\"}}"
                );
            }
            None => {
                let _ = writeln!(
                    out,
                    "{{\"namespace\":\"{namespace}\",\"cache_epoch\":\"{cache_epoch}\",\"entries\":{entries},\"bytes\":{bytes},\"hits\":{hits},\"misses\":{misses},\"uptime_secs\":{uptime_secs}}}"
                );
            }
        }
    }
}

struct Forward {
    family: Digest,
    objects: Vec<Object>,
}

struct FlightWaitShard {
    inner: Mutex<FlightShard>,
    landed: Condvar,
}

impl FlightWaitShard {
    fn new() -> Self {
        FlightWaitShard {
            inner: Mutex::new(FlightShard::new(FLIGHT_SLOTS_PER_SHARD_DEFAULT)),
            landed: Condvar::new(),
        }
    }
}

struct PendingShard {
    map: Mutex<BTreeMap<Digest, usize>>,
    drained: Condvar,
}

impl PendingShard {
    fn new() -> Self {
        PendingShard {
            map: Mutex::new(BTreeMap::new()),
            drained: Condvar::new(),
        }
    }
}

struct Tier {
    urls: String,
    mirror: Mirror,
    queue: Mutex<VecDeque<Forward>>,
    queued: Condvar,
    pending: Box<[PendingShard]>,
    pending_total: AtomicUsize,
}

struct ConnState {
    reader: BufReader<http::Stream>,
    last_active: Instant,
}

impl ConnState {
    fn new(stream: http::Stream) -> Self {
        ConnState {
            reader: BufReader::with_capacity(http::HTTP_READ_BUF_BYTES, stream),
            last_active: Instant::now(),
        }
    }

    #[cfg(target_os = "linux")]
    fn raw_fd(&self) -> i32 {
        self.reader.get_ref().raw_fd()
    }
}

#[cfg(target_os = "linux")]
enum SlotState {
    Empty,
    Idle(ConnState),
    Busy,
}

#[cfg(target_os = "linux")]
struct Reactor {
    epfd: EpollFd,
    slots: Box<[Mutex<SlotState>]>,
    free_ids: Mutex<Vec<usize>>,
}

#[cfg(target_os = "linux")]
impl Reactor {
    fn new() -> io::Result<Self> {
        let epfd = EpollFd::open()?;
        let slots = (0..SERVE_CONNECTIONS_MAX)
            .map(|_| Mutex::new(SlotState::Empty))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let free_ids: Vec<usize> = (0..SERVE_CONNECTIONS_MAX).rev().collect();
        Ok(Reactor {
            epfd,
            slots,
            free_ids: Mutex::new(free_ids),
        })
    }

    fn alloc_id(&self) -> Option<usize> {
        self.free_ids.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).pop()
    }

    fn release_id(&self, slot_id: usize) {
        self.free_ids.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).push(slot_id);
    }

    fn register(&self, stream: http::Stream) -> Result<usize, http::Stream> {
        let Some(slot_id) = self.alloc_id() else {
            return Err(stream);
        };
        let conn = ConnState::new(stream);
        let fd = conn.raw_fd();
        let mut guard = self.slots[slot_id].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard = SlotState::Idle(conn);
        if self.epfd.add_oneshot(fd, slot_id).is_err() {
            let taken = std::mem::replace(&mut *guard, SlotState::Empty);
            drop(guard);
            self.release_id(slot_id);
            let SlotState::Idle(conn) = taken else {
                unreachable!("slot was just set to Idle");
            };
            return Err(conn.reader.into_inner());
        }
        Ok(slot_id)
    }

    fn park(&self, slot_id: usize, mut conn: ConnState) -> bool {
        conn.last_active = Instant::now();
        let fd = conn.raw_fd();
        let mut guard = self.slots[slot_id].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard = SlotState::Idle(conn);
        if self.epfd.mod_oneshot(fd, slot_id).is_err() {
            self.epfd.del(fd);
            let dead = std::mem::replace(&mut *guard, SlotState::Empty);
            drop(guard);
            drop(dead);
            self.release_id(slot_id);
            return false;
        }
        true
    }

    fn close_busy(&self, slot_id: usize, conn: ConnState) {
        let fd = conn.raw_fd();
        self.epfd.del(fd);
        {
            let mut guard = self.slots[slot_id].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            *guard = SlotState::Empty;
        }
        drop(conn);
        self.release_id(slot_id);
    }

    fn take_ready(&self, slot_id: usize) -> Option<ConnState> {
        let mut guard = self.slots[slot_id].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if matches!(*guard, SlotState::Idle(_)) {
            let SlotState::Idle(conn) = std::mem::replace(&mut *guard, SlotState::Busy) else {
                unreachable!();
            };
            Some(conn)
        } else {
            None
        }
    }

    fn reap_idle(&self) -> usize {
        let mut reaped = 0usize;
        for slot_id in 0..SERVE_CONNECTIONS_MAX {
            let expired = {
                let mut guard = self.slots[slot_id].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                if let SlotState::Idle(ref conn) = *guard
                    && conn.last_active.elapsed() >= SERVE_IDLE_TIMEOUT
                {
                    let fd = conn.raw_fd();
                    self.epfd.del(fd);
                    Some(std::mem::replace(&mut *guard, SlotState::Empty))
                } else {
                    None
                }
            };
            if let Some(dead) = expired {
                drop(dead);
                self.release_id(slot_id);
                reaped += 1;
            }
        }
        reaped
    }
}

struct WorkQueue {
    ring: Mutex<VecDeque<(usize, ConnState)>>,
    ready: Condvar,
}

impl WorkQueue {
    fn new() -> Self {
        WorkQueue {
            ring: Mutex::new(VecDeque::with_capacity(SERVE_CONNECTIONS_MAX)),
            ready: Condvar::new(),
        }
    }

    fn push(&self, slot_id: usize, conn: ConnState) {
        let mut ring = self.ring.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        ring.push_back((slot_id, conn));
        drop(ring);
        self.ready.notify_one();
    }

    fn pop(&self) -> (usize, ConnState) {
        let mut ring = self.ring.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        loop {
            if let Some(item) = ring.pop_front() {
                return item;
            }
            ring = self.ready.wait(ring).unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }
}

struct WorkerSlabs {
    req: RequestBuffers,
    resp_body: Vec<u8>,
    resp_head: Vec<u8>,
    manifest_scratch: [Digest; MANIFEST_RING_PER_KEY_MAX],
    manifest_list: Vec<Digest>,
    objects_scratch: Vec<Object>,
    wants_scratch: Vec<Object>,
    absent_scratch: Vec<Object>,
    sizes_scratch: Vec<Option<u64>>,
    slots_scratch: Vec<Slot>,
    evict_scratch: Vec<EvictedObject>,
}

impl WorkerSlabs {
    fn new() -> Self {
        WorkerSlabs {
            req: RequestBuffers::with_capacity(SERVE_SLAB_BYTES_INITIAL),
            resp_body: Vec::with_capacity(SERVE_SLAB_BYTES_INITIAL),
            resp_head: Vec::with_capacity(512),
            manifest_scratch: [ZERO_DIGEST; MANIFEST_RING_PER_KEY_MAX],
            manifest_list: Vec::with_capacity(MANIFEST_RING_PER_KEY_MAX),
            objects_scratch: Vec::with_capacity(MANIFEST_RING_PER_KEY_MAX * 2),
            wants_scratch: Vec::with_capacity(64),
            absent_scratch: Vec::with_capacity(64),
            sizes_scratch: Vec::with_capacity(64),
            slots_scratch: Vec::with_capacity(64),
            evict_scratch: Vec::with_capacity(16),
        }
    }

    fn trim(&mut self) {
        self.req.trim_to(SERVE_SLAB_BYTES_RETAIN_MAX);
        self.resp_body.clear();
        if self.resp_body.capacity() > SERVE_SLAB_BYTES_RETAIN_MAX {
            self.resp_body.shrink_to(SERVE_SLAB_BYTES_RETAIN_MAX);
        }
        self.resp_head.clear();
        self.manifest_list.clear();
        self.objects_scratch.clear();
        self.wants_scratch.clear();
        self.absent_scratch.clear();
        self.sizes_scratch.clear();
        self.slots_scratch.clear();
        self.evict_scratch.clear();
    }
}

struct Server {
    store: Arc<Store>,
    quarantine: Option<Arc<Store>>,
    read_only: bool,
    max_bytes: Option<u64>,
    hot_cache_enabled: bool,
    auth: Auth,
    stats: Stats,
    tier: Option<Tier>,
    s3: Option<Arc<S3Client>>,
    manifest_shards: Box<[RwLock<ManifestShard>]>,
    object_shards: Box<[RwLock<ObjectShard>]>,
    hot_cache_shards: Box<[RwLock<HotCacheShard>]>,
    flight_shards: Box<[FlightWaitShard]>,
    fresh_shards: Box<[Mutex<FreshnessShard>]>,
    lease_shards: Box<[Mutex<LeaseShard>]>,
    cache_epochs: Mutex<CacheEpochTable>,
    session_pins: Mutex<SessionPinTable>,
    disk_indexed: AtomicBool,
    #[cfg(target_os = "linux")]
    reactor: Option<Reactor>,
    work_queue: WorkQueue,
    clock: Instant,
}

enum ReplyBody {
    Slab,
    Hot(Arc<[u8]>),
}

struct ReplyHead {
    status: u16,
    content_type: Option<&'static str>,
    body: ReplyBody,
}

fn reply_slab(status: u16, content_type: Option<&'static str>) -> ReplyHead {
    ReplyHead {
        status,
        content_type,
        body: ReplyBody::Slab,
    }
}

fn reply_text(out: &mut Vec<u8>, status: u16, text: &str) -> ReplyHead {
    out.clear();
    out.extend_from_slice(text.as_bytes());
    reply_slab(status, None)
}

fn reply_typed(out: &mut Vec<u8>, status: u16, content_type: &'static str, body: &[u8]) -> ReplyHead {
    out.clear();
    out.extend_from_slice(body);
    reply_slab(status, Some(content_type))
}

fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX))
}

fn now_ns() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX))
}

fn metadata_mtime_ns(metadata: &fs::Metadata) -> u64 {
    metadata
        .modified()
        .ok()
        .and_then(|modified| modified.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |elapsed| u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX))
}

fn dir_has_any_entry(path: &Path) -> bool {
    fs::read_dir(path).ok().and_then(|mut entries| entries.next()).is_some()
}

fn store_has_existing_files(store: &Store) -> bool {
    dir_has_any_entry(&store.layout.blobs())
        || dir_has_any_entry(&store.layout.actions())
        || dir_has_any_entry(&store.layout.manifests())
        || dir_has_any_entry(&store.layout.root.join("incremental"))
}

fn verify_upload_object(object: &Object, bytes: &[u8]) -> Result<(), String> {
    if nanorust::remote::check_upload(object, bytes).is_ok() {
        return Ok(());
    }
    if matches!(object, Object::Blob(_)) && nanorust::lz4::is_frame(bytes) {
        let decoded = nanorust::lz4::decompress_frame(bytes).map_err(|err| err.to_string())?;
        return nanorust::remote::check_upload(object, &decoded).map_err(|e| e.to_string());
    }
    nanorust::remote::check_upload(object, bytes).map_err(|e| e.to_string())
}

fn logical_upload_bytes<'a>(object: &Object, bytes: &'a [u8]) -> Result<(std::borrow::Cow<'a, [u8]>, bool), String> {
    if let Object::Blob(expected) = object
        && nanorust::lz4::is_frame(bytes)
        && nanorust::sha256::digest(bytes) != *expected
    {
        return nanorust::lz4::decompress_frame(bytes)
            .map(|decoded| (std::borrow::Cow::Owned(decoded), true))
            .map_err(|err| err.to_string());
    }
    Ok((std::borrow::Cow::Borrowed(bytes), false))
}

fn store_object_on_disk(store: &Store, object: &Object, raw_or_framed: &[u8], already_framed: bool) -> Result<bool, String> {
    if matches!(object, Object::Blob(_)) && !already_framed {
        let encoded = nanorust::lz4::maybe_compress(raw_or_framed);
        return store_object_verified(store, object, &encoded);
    }
    store_object_verified(store, object, raw_or_framed)
}

fn read_manifest_dir_entries(path: &Path) -> Vec<ManifestEntry> {
    let Ok(entries) = fs::read_dir(path) else {
        return Vec::new();
    };
    let mut out: Vec<ManifestEntry> = entries
        .filter_map(Result::ok)
        .filter_map(|entry| {
            let digest = entry.file_name().to_str().and_then(Digest::from_hex)?;
            let mtime_ns = entry.metadata().ok().map_or(0, |meta| metadata_mtime_ns(&meta));
            Some(ManifestEntry { mtime_ns, digest })
        })
        .collect();
    out.sort_by_key(|entry| std::cmp::Reverse((entry.mtime_ns, entry.digest)));
    out.truncate(MANIFEST_RING_PER_KEY_MAX);
    out
}

impl Server {
    fn total_max_bytes(&self) -> u64 {
        self.max_bytes.unwrap_or(u64::MAX)
    }

    fn hot_cache_get(&self, object: &Object) -> Option<Arc<[u8]>> {
        if !self.hot_cache_enabled {
            return None;
        }
        let key = ObjectKey::from_object(object)?;
        let shard_idx = key.shard();
        let (payload, is_head) = {
            let guard = self.hot_cache_shards[shard_idx]
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard.get_peek(&key)?
        };
        if !is_head && let Ok(mut guard) = self.hot_cache_shards[shard_idx].try_write() {
            guard.touch_only(&key);
        }
        Some(payload)
    }

    fn hot_cache_put(&self, object: &Object, bytes: &[u8]) {
        if !self.hot_cache_enabled || bytes.len() > HOT_CACHE_ENTRY_BYTES_MAX {
            return;
        }
        let Some(key) = ObjectKey::from_object(object) else {
            return;
        };
        let payload: Arc<[u8]> = Arc::from(bytes);
        let mut guard = self.hot_cache_shards[key.shard()]
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let _ = guard.put(key, payload);
    }

    fn hot_cache_remove(&self, key: &ObjectKey) {
        if !self.hot_cache_enabled {
            return;
        }
        let mut guard = self.hot_cache_shards[key.shard()]
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let _ = guard.remove(key);
    }

    fn open_object_file(&self, object: &Object) -> io::Result<fs::File> {
        match object {
            Object::Blob(digest) => self.store.open_blob_fast(digest),
            Object::Action(key) => self.store.open_action_fast(key),
            _ => fs::File::open(object_path(&self.store, object)),
        }
    }

    fn read_object_append(&self, object: &Object, out: &mut Vec<u8>) -> io::Result<usize> {
        let mut file = self.open_object_file(object)?;
        let start = out.len();
        if let Ok(meta) = file.metadata() {
            let size = usize::try_from(meta.len()).unwrap_or(0);
            if size > 0 {
                out.reserve(size);
            }
        }
        let read_bytes = file.read_to_end(out)?;
        debug_assert_eq!(out.len() - start, read_bytes);
        if matches!(object, Object::Blob(_)) && nanorust::lz4::is_frame(&out[start..]) {
            let decoded = nanorust::lz4::decompress_frame(&out[start..])
                .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
            out.truncate(start);
            out.extend_from_slice(&decoded);
            return Ok(decoded.len());
        }
        Ok(read_bytes)
    }

    fn apply_evictions(&self, evicted: &[EvictedObject]) {
        if self.max_bytes.is_none() {
            return;
        }
        for item in evicted {
            self.hot_cache_remove(&item.key);
            let obj = item.key.to_object();
            let _ = fs::remove_file(object_path(&self.store, &obj));
            if item.key.kind == ObjectKind::Manifest {
                let m_shard = shard_of_digest(&item.key.primary);
                let mut guard = self.manifest_shards[m_shard]
                    .write()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                guard.remove_manifest(&item.key.primary, &item.key.secondary);
            }
        }
    }

    fn enforce_global_budget(&self, origin_shard: usize, scratch: &mut Vec<EvictedObject>) {
        let Some(limit) = self.max_bytes else { return };
        if self.stats.bytes.load(Ordering::Relaxed) <= limit {
            return;
        }
        scratch.clear();
        let mut cursor = (origin_shard + 1) & SHARD_MASK;
        for _ in 0..SHARD_COUNT {
            if self.stats.bytes.load(Ordering::Relaxed) <= limit {
                break;
            }
            if cursor != origin_shard {
                let mut shard = self.object_shards[cursor].write().unwrap_or_else(|poisoned| poisoned.into_inner());
                while self.stats.bytes.load(Ordering::Relaxed) > limit {
                    match shard.evict_one() {
                        Some(item) => {
                            self.stats.entries.fetch_sub(1, Ordering::Relaxed);
                            self.stats.bytes.fetch_sub(item.bytes, Ordering::Relaxed);
                            scratch.push(item);
                        }
                        None => break,
                    }
                }
            }
            cursor = (cursor + 1) & SHARD_MASK;
        }
        if !scratch.is_empty() {
            self.apply_evictions(scratch);
            scratch.clear();
        }
    }

    fn record_object(&self, object: &Object, size_bytes: u64, mtime_ns: u64, evicted: &mut Vec<EvictedObject>) -> Result<bool, Refusal> {
        let Some(key) = ObjectKey::from_object(object) else {
            return Ok(false);
        };
        evicted.clear();
        let shard_idx = key.shard();
        let total_limit = self.total_max_bytes();
        let created = {
            let mut shard = self.object_shards[shard_idx]
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let outcome = shard.put(key, size_bytes, total_limit, evicted)?;
            for item in evicted.iter() {
                self.stats.entries.fetch_sub(1, Ordering::Relaxed);
                self.stats.bytes.fetch_sub(item.bytes, Ordering::Relaxed);
            }
            match outcome {
                PutOutcome::Inserted => {
                    self.stats.entries.fetch_add(1, Ordering::Relaxed);
                    self.stats.bytes.fetch_add(size_bytes, Ordering::Relaxed);
                    true
                }
                PutOutcome::Existing { previous_bytes } => {
                    if size_bytes > previous_bytes {
                        self.stats.bytes.fetch_add(size_bytes - previous_bytes, Ordering::Relaxed);
                    } else if previous_bytes > size_bytes {
                        self.stats.bytes.fetch_sub(previous_bytes - size_bytes, Ordering::Relaxed);
                    }
                    false
                }
            }
        };
        if !evicted.is_empty() {
            self.apply_evictions(evicted);
            evicted.clear();
        }
        self.enforce_global_budget(shard_idx, evicted);
        if let Object::Manifest(pre_key, manifest) = object {
            let m_shard = shard_of_digest(pre_key);
            let indexed = self.disk_indexed.load(Ordering::Acquire);
            let mut guard = self.manifest_shards[m_shard]
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let _ = guard.record_manifest(*pre_key, mtime_ns, *manifest, indexed);
        }
        Ok(created)
    }

    fn object_size_fast(&self, object: &Object) -> Option<u64> {
        let key = ObjectKey::from_object(object)?;
        let shard_idx = key.shard();
        let (tracked, shard_entries) = {
            let shard = self.object_shards[shard_idx]
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            (shard.contains(&key), shard.entries())
        };
        if let Some(size) = tracked {
            return Some(size);
        }
        if self.disk_indexed.load(Ordering::Acquire) && (self.max_bytes.is_some() || shard_entries < OBJECT_SLOTS_PER_SHARD_DEFAULT as u64)
        {
            return None;
        }
        let path = object_path(&self.store, object);
        let metadata = fs::metadata(&path).ok()?;
        if !metadata.is_file() {
            return None;
        }
        let size = if matches!(object, Object::Blob(_)) {
            crate::store::peek_blob_uncompressed_len(&path).unwrap_or(metadata.len())
        } else {
            metadata.len()
        };
        let mut scratch = Vec::new();
        let _ = self.record_object(object, size, metadata_mtime_ns(&metadata), &mut scratch);
        Some(size)
    }

    fn forget_missing_object(&self, object: &Object) {
        let Some(key) = ObjectKey::from_object(object) else { return };
        self.hot_cache_remove(&key);
        {
            let mut shard = self.object_shards[key.shard()]
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            if let Some(bytes) = shard.remove(&key) {
                self.stats.entries.fetch_sub(1, Ordering::Relaxed);
                self.stats.bytes.fetch_sub(bytes, Ordering::Relaxed);
            }
        }
        if let Object::Manifest(pre_key, manifest) = object {
            let mut guard = self.manifest_shards[shard_of_digest(pre_key)]
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard.remove_manifest(pre_key, manifest);
        }
    }

    fn touch_object_lru(&self, object: &Object) {
        if self.max_bytes.is_none() {
            return;
        }
        let Some(key) = ObjectKey::from_object(object) else { return };
        let shard_idx = key.shard();
        let is_head = {
            let shard = self.object_shards[shard_idx]
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            match shard.contains_is_head(&key) {
                Some((_, head)) => head,
                None => return,
            }
        };
        if is_head {
            return;
        }
        if self.max_bytes.is_some() {
            let mut shard = self.object_shards[shard_idx]
                .write()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let _ = shard.touch(&key);
        } else if let Ok(mut shard) = self.object_shards[shard_idx].try_write() {
            let _ = shard.touch(&key);
        }
    }

    fn seed_store_background(self: Arc<Server>) {
        let mut evict_scratch = Vec::new();
        let mut walk_two_deep = |directory: &Path, kind: ObjectKind| {
            let Ok(fans) = fs::read_dir(directory) else { return };
            for fan in fans.filter_map(Result::ok) {
                let path = fan.path();
                if !path.is_dir() {
                    continue;
                }
                let Ok(children) = fs::read_dir(&path) else { continue };
                for child in children.filter_map(Result::ok) {
                    let Some(digest) = child.file_name().to_str().and_then(Digest::from_hex) else {
                        continue;
                    };
                    let Ok(metadata) = child.metadata() else { continue };
                    if !metadata.is_file() {
                        continue;
                    }
                    let obj = match kind {
                        ObjectKind::Blob => Object::Blob(digest),
                        ObjectKind::Action => Object::Action(digest),
                        ObjectKind::Incremental => Object::Incremental(digest),
                        ObjectKind::Manifest => continue,
                    };
                    let logical_len = if kind == ObjectKind::Blob {
                        crate::store::peek_blob_uncompressed_len(&child.path()).unwrap_or(metadata.len())
                    } else {
                        metadata.len()
                    };
                    let _ = self.record_object(&obj, logical_len, metadata_mtime_ns(&metadata), &mut evict_scratch);
                }
            }
        };
        walk_two_deep(&self.store.layout.blobs(), ObjectKind::Blob);
        walk_two_deep(&self.store.layout.actions(), ObjectKind::Action);
        walk_two_deep(&self.store.layout.root.join("incremental"), ObjectKind::Incremental);
        if let Ok(fans) = fs::read_dir(self.store.layout.manifests()) {
            for fan in fans.filter_map(Result::ok) {
                let Ok(pre_keys) = fs::read_dir(fan.path()) else { continue };
                for pre_key_entry in pre_keys.filter_map(Result::ok) {
                    let Some(pre_key) = pre_key_entry.file_name().to_str().and_then(Digest::from_hex) else {
                        continue;
                    };
                    let entries = read_manifest_dir_entries(&pre_key_entry.path());
                    if let Ok(files) = fs::read_dir(pre_key_entry.path()) {
                        for file in files.filter_map(Result::ok) {
                            let Some(manifest) = file.file_name().to_str().and_then(Digest::from_hex) else {
                                continue;
                            };
                            let Ok(meta) = file.metadata() else { continue };
                            if !meta.is_file() {
                                continue;
                            }
                            let _ = self.record_object(
                                &Object::Manifest(pre_key, manifest),
                                meta.len(),
                                metadata_mtime_ns(&meta),
                                &mut evict_scratch,
                            );
                        }
                    }
                    let m_shard = shard_of_digest(&pre_key);
                    let mut guard = self.manifest_shards[m_shard]
                        .write()
                        .unwrap_or_else(|poisoned| poisoned.into_inner());
                    let _ = guard.seed(pre_key, &entries);
                }
            }
        }
        self.disk_indexed.store(true, Ordering::Release);
    }

    fn upstream<T>(&self, tier: &Tier, work: impl FnOnce(&Mirror) -> Result<T, String>) -> Result<T, String> {
        if tier.mirror.recently_down() {
            return Err("upstream recently down".to_string());
        }
        let before = tier.mirror.connects();
        let out = work(&tier.mirror);
        let after = tier.mirror.connects();
        if after > before {
            self.stats.upstream_connects.fetch_add(after - before, Ordering::Relaxed);
        }
        out
    }

    fn manifests_newest_into(&self, pre_key: &Digest, scratch: &mut [Digest; MANIFEST_RING_PER_KEY_MAX], out: &mut Vec<Digest>) {
        out.clear();
        let shard_idx = shard_of_digest(pre_key);
        let indexed = self.disk_indexed.load(Ordering::Acquire);
        let hit = {
            let guard = self.manifest_shards[shard_idx]
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard.lookup_is_head_into(pre_key, scratch)
        };
        if let Some((count, seeded, is_head)) = hit
            && (seeded || indexed)
        {
            out.extend_from_slice(&scratch[..count]);
            if !is_head && let Ok(mut guard) = self.manifest_shards[shard_idx].try_write() {
                guard.touch_only(pre_key);
            }
            return;
        }
        if indexed {
            return;
        }
        let disk_entries = read_manifest_dir_entries(&self.store.layout.manifest_dir(pre_key));
        let mut guard = self.manifest_shards[shard_idx]
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let _ = guard.seed(*pre_key, &disk_entries);
        if let Some((count, _)) = guard.lookup_into(pre_key, scratch) {
            out.extend_from_slice(&scratch[..count]);
        }
    }

    fn write_records_into(&self, objects: &[Object], slabs: &mut WorkerSlabs) {
        slabs.sizes_scratch.clear();
        let mut estimated_bytes = batch::FRAME_HEAD_BYTES as usize;
        for object in objects {
            let size = match object {
                Object::Manifests(_) => None,
                _ => self.object_size_fast(object),
            };
            estimated_bytes += batch::RECORD_HEAD_BYTES_MAX as usize;
            if let Some(bytes) = size
                && bytes <= batch::BATCH_INLINE_BYTES_MAX
            {
                estimated_bytes = estimated_bytes.saturating_add(bytes as usize);
            }
            slabs.sizes_scratch.push(size);
        }
        batch::plan_into(&slabs.sizes_scratch, &mut slabs.slots_scratch);
        let reserve_cap = estimated_bytes.min(batch::FRAME_BYTES_MAX as usize);
        slabs.resp_body.clear();
        if slabs.resp_body.capacity() < reserve_cap {
            slabs.resp_body.reserve(reserve_cap - slabs.resp_body.capacity());
        }
        batch::write_records_head(&mut slabs.resp_body, objects.len());
        let mut hits = 0u64;
        let mut misses = 0u64;
        for (index, object) in objects.iter().enumerate() {
            let slot = slabs.slots_scratch[index];
            match slot {
                Slot::Missing => {
                    batch::write_record_empty(&mut slabs.resp_body, object, Slot::Missing);
                    misses += 1;
                }
                Slot::Deferred => {
                    batch::write_record_empty(&mut slabs.resp_body, object, Slot::Deferred);
                    hits += 1;
                }
                Slot::Large => {
                    batch::write_record_empty(&mut slabs.resp_body, object, Slot::Large);
                    hits += 1;
                }
                Slot::Inline => {
                    if let Some(cached) = self.hot_cache_get(object) {
                        batch::write_record_present(&mut slabs.resp_body, object, &cached);
                        self.touch_object_lru(object);
                        hits += 1;
                        continue;
                    }
                    let (status_pos, len_pos) = batch::begin_record_present(&mut slabs.resp_body, object);
                    let payload_start = slabs.resp_body.len();
                    match self.read_object_append(object, &mut slabs.resp_body) {
                        Ok(read_bytes) => {
                            batch::finish_record_present(&mut slabs.resp_body, len_pos, read_bytes as u64);
                            self.hot_cache_put(object, &slabs.resp_body[payload_start..payload_start + read_bytes]);
                            self.touch_object_lru(object);
                            if let Object::Action(key) = object {
                                self.store.touch_action(key);
                            }
                            hits += 1;
                        }
                        Err(_) => {
                            batch::abort_record_as_missing(&mut slabs.resp_body, status_pos);
                            self.forget_missing_object(object);
                            misses += 1;
                        }
                    }
                }
            }
        }
        if hits > 0 {
            self.stats.hits.fetch_add(hits, Ordering::Relaxed);
        }
        if misses > 0 {
            self.stats.misses.fetch_add(misses, Ordering::Relaxed);
        }
    }

    fn wait_flights(&self, objects: &[Object]) {
        for object in objects {
            let key = FlightKey::from_object(object);
            let shard = &self.flight_shards[key.shard()];
            let mut guard = shard.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            while guard.in_flight(&key) {
                let (next, timeout) = shard
                    .landed
                    .wait_timeout(guard, FLIGHT_WAIT_MAX)
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                guard = next;
                if timeout.timed_out() {
                    break;
                }
            }
        }
    }

    fn land_flights(&self, objects: &[Object]) {
        let mut total_joined = 0u64;
        for object in objects {
            let key = FlightKey::from_object(object);
            let shard = &self.flight_shards[key.shard()];
            let joined = {
                let mut guard = shard.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                guard.finish(&key)
            };
            total_joined += joined;
            shard.landed.notify_all();
        }
        if total_joined > 0 {
            self.stats.coalesced.fetch_add(total_joined, Ordering::Relaxed);
        }
    }

    fn pull_object_from_s3(&self, s3: &S3Client, object: &Object, evict_scratch: &mut Vec<EvictedObject>) -> Result<bool, String> {
        let key = s3_object_key(object);
        let Some(bytes) = s3.get_object(&key)? else {
            return Ok(false);
        };
        verify_upload_object(object, &bytes)?;
        let (_, framed) = logical_upload_bytes(object, &bytes)?;
        let _ = store_object_on_disk(&self.store, object, &bytes, framed)?;
        if self.record_object(object, bytes.len() as u64, now_ns(), evict_scratch).is_ok() {
            self.hot_cache_put(object, &bytes);
        }
        Ok(true)
    }

    fn obtain(&self, family: &Digest, objects: &[Object], evict_scratch: &mut Vec<EvictedObject>) {
        if self.tier.is_none() && self.s3.is_none() {
            return;
        }
        let (mut lead, mut wait) = (Vec::new(), Vec::new());
        for object in objects {
            let local = matches!(object, Object::Manifests(_)) || self.object_size_fast(object).is_some();
            let key = FlightKey::from_object(object);
            let shard = &self.flight_shards[key.shard()];
            let decision = {
                let mut guard = shard.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                guard.plan(key, local)
            };
            match decision {
                Ok(FlightStep::Local) => {}
                Ok(FlightStep::Fetch) => lead.push(object.clone()),
                Ok(FlightStep::Wait) => wait.push(object.clone()),
                Err(_) => {}
            }
        }
        if !lead.is_empty() {
            let mut landed = 0u64;
            if let Some(tier) = &self.tier {
                let fetched = self.upstream(tier, |mirror| match lead.as_slice() {
                    [one] => mirror.fetch_any(&self.store, one).map(|_| ()),
                    _ => mirror.fetch_objects(&self.store, family, &lead),
                });
                if fetched.is_err() {
                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                }
                for object in &lead {
                    if let Ok(metadata) = fs::metadata(object_path(&self.store, object))
                        && metadata.is_file()
                    {
                        landed += 1;
                        let _ = self.record_object(object, metadata.len(), metadata_mtime_ns(&metadata), evict_scratch);
                    }
                }
            }
            if let Some(s3) = &self.s3 {
                for object in &lead {
                    if self.object_size_fast(object).is_some() {
                        continue;
                    }
                    match self.pull_object_from_s3(s3, object, evict_scratch) {
                        Ok(true) => {
                            landed += 1;
                        }
                        Ok(false) => {}
                        Err(_) => {
                            self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
            }
            if landed > 0 {
                self.stats.upstream_objects.fetch_add(landed, Ordering::Relaxed);
            }
            self.land_flights(&lead);
        }
        if !wait.is_empty() {
            self.wait_flights(&wait);
        }
    }

    fn refresh(&self, pre_key: &Digest, evict_scratch: &mut Vec<EvictedObject>) {
        if self.tier.is_none() && self.s3.is_none() {
            return;
        }
        let f_shard = shard_of_digest(pre_key);
        {
            let guard = self.fresh_shards[f_shard].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            if guard.fresh(pre_key, now_ms()) {
                return;
            }
        }
        let object = Object::Manifests(*pre_key);
        let key = FlightKey::from_object(&object);
        let step = {
            let mut guard = self.flight_shards[key.shard()]
                .inner
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard.plan(key, false)
        };
        match step {
            Ok(FlightStep::Local) | Err(_) => {}
            Ok(FlightStep::Wait) => self.wait_flights(std::slice::from_ref(&object)),
            Ok(FlightStep::Fetch) => {
                self.stats.upstream_lookups.fetch_add(1, Ordering::Relaxed);
                let mut ok = true;
                if let Some(tier) = &self.tier {
                    match self.upstream(tier, |mirror| mirror.pull_manifests(&self.store, pre_key)) {
                        Ok(_) => {
                            let entries = read_manifest_dir_entries(&self.store.layout.manifest_dir(pre_key));
                            for entry in &entries {
                                let m_obj = Object::Manifest(*pre_key, entry.digest);
                                if let Ok(meta) = fs::metadata(object_path(&self.store, &m_obj))
                                    && meta.is_file()
                                {
                                    let _ = self.record_object(&m_obj, meta.len(), entry.mtime_ns, evict_scratch);
                                }
                                let a_obj = Object::Action(nanorust::key::action_key(pre_key, &entry.digest));
                                if let Ok(meta) = fs::metadata(object_path(&self.store, &a_obj))
                                    && meta.is_file()
                                {
                                    let _ = self.record_object(&a_obj, meta.len(), metadata_mtime_ns(&meta), evict_scratch);
                                }
                            }
                            let mut guard = self.manifest_shards[f_shard]
                                .write()
                                .unwrap_or_else(|poisoned| poisoned.into_inner());
                            let _ = guard.seed(*pre_key, &entries);
                        }
                        Err(_) => {
                            ok = false;
                            self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
                if let Some(s3) = &self.s3 {
                    let prefix = s3_manifest_prefix(pre_key);
                    match s3.list_prefix(&prefix) {
                        Ok(keys) => {
                            let mut pulled_entries = Vec::new();
                            let ts = now_ns();
                            for s3_key in keys {
                                let Some(hex) = s3_key.strip_prefix(&prefix) else { continue };
                                let Some(manifest) = Digest::from_hex(hex) else { continue };
                                let m_obj = Object::Manifest(*pre_key, manifest);
                                if self.object_size_fast(&m_obj).is_none() && self.pull_object_from_s3(s3, &m_obj, evict_scratch).is_err() {
                                    ok = false;
                                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                                    continue;
                                }
                                let a_obj = Object::Action(nanorust::key::action_key(pre_key, &manifest));
                                if self.object_size_fast(&a_obj).is_none() && self.pull_object_from_s3(s3, &a_obj, evict_scratch).is_err() {
                                    ok = false;
                                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                                    continue;
                                }
                                pulled_entries.push(ManifestEntry {
                                    mtime_ns: ts,
                                    digest: manifest,
                                });
                            }
                            let mut guard = self.manifest_shards[f_shard]
                                .write()
                                .unwrap_or_else(|poisoned| poisoned.into_inner());
                            let _ = guard.seed(*pre_key, &pulled_entries);
                        }
                        Err(_) => {
                            ok = false;
                            self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
                if ok {
                    let mut guard = self.fresh_shards[f_shard].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                    guard.refreshed(pre_key, now_ms());
                }
                self.land_flights(std::slice::from_ref(&object));
            }
        }
    }

    fn forward(&self, family: Digest, objects: Vec<Object>) {
        let Some(tier) = &self.tier else { return };
        let mut queue = tier.queue.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if queue.len() >= FORWARD_QUEUE_MAX {
            self.stats.forward_dropped.fetch_add(1, Ordering::Relaxed);
            return;
        }
        queue.push_back(Forward { family, objects });
        drop(queue);
        let p_shard = &tier.pending[shard_of_digest(&family)];
        {
            let mut map = p_shard.map.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            *map.entry(family).or_insert(0) += 1;
        }
        tier.pending_total.fetch_add(1, Ordering::SeqCst);
        self.stats.forward_queued.fetch_add(1, Ordering::Relaxed);
        tier.queued.notify_one();
    }

    fn forwarder(self: Arc<Server>) {
        let Some(tier) = &self.tier else { return };
        loop {
            let next = {
                let mut queue = tier.queue.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                loop {
                    if let Some(next) = queue.pop_front() {
                        break next;
                    }
                    queue = tier.queued.wait(queue).unwrap_or_else(|poisoned| poisoned.into_inner());
                }
            };
            let pushed = tier.mirror.push_objects(&self.store, &next.family, &next.objects, None);
            match pushed {
                Ok(_) => {
                    self.stats.forward_sent.fetch_add(1, Ordering::Relaxed);
                }
                Err(_) => {
                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                }
            }
            let p_shard = &tier.pending[shard_of_digest(&next.family)];
            {
                let mut map = p_shard.map.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                if let Some(count) = map.get_mut(&next.family) {
                    *count -= 1;
                    if *count == 0 {
                        map.remove(&next.family);
                    }
                }
            }
            tier.pending_total.fetch_sub(1, Ordering::SeqCst);
            p_shard.drained.notify_all();
        }
    }

    fn pending(&self) -> usize {
        self.tier.as_ref().map_or(0, |tier| tier.pending_total.load(Ordering::SeqCst))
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

    fn epoch_file_path(&self) -> PathBuf {
        self.store.layout.root.join("cache_epochs.txt")
    }

    fn persist_epochs(&self, encoded: &str) {
        let _ = crate::store::write_atomic(&self.epoch_file_path(), encoded.as_bytes(), 0o644);
    }

    fn current_epoch(&self, namespace: &str) -> String {
        let (epoch, encoded) = {
            let mut guard = self.cache_epochs.lock().unwrap_or_else(|p| p.into_inner());
            let (ep, created) = guard.get_or_create(namespace, now_ns());
            let enc = created.then(|| guard.encode_text());
            (ep, enc)
        };
        if let Some(text) = encoded {
            self.persist_epochs(&text);
        }
        epoch
    }

    fn rotate_epoch(&self, namespace: &str) -> (Option<String>, String) {
        let (prev, next, encoded) = {
            let mut guard = self.cache_epochs.lock().unwrap_or_else(|p| p.into_inner());
            let (prev, next) = guard.rotate(namespace, now_ns());
            let enc = guard.encode_text();
            (prev, next, enc)
        };
        self.persist_epochs(&encoded);
        (prev, next)
    }

    fn unpin_object_blobs(&self, digests: &[Digest]) {
        for digest in digests {
            let Some(key) = ObjectKey::from_object(&Object::Blob(*digest)) else {
                continue;
            };
            let mut shard = self.object_shards[key.shard()].write().unwrap_or_else(|p| p.into_inner());
            shard.unpin(&key);
        }
    }

    fn touch_session_lease(&self, session_id: &str, ttl_ms: u64) -> (bool, u64) {
        let elapsed_ms = u64::try_from(self.clock.elapsed().as_millis()).unwrap_or(u64::MAX);
        let (created, bounded_ttl, released) = {
            let mut guard = self.session_pins.lock().unwrap_or_else(|p| p.into_inner());
            guard.touch_or_create(session_id, elapsed_ms, ttl_ms)
        };
        if !released.is_empty() {
            self.unpin_object_blobs(&released);
        }
        (created, bounded_ttl)
    }

    fn pin_blob_for_session(&self, session_id: &str, digest: Digest) -> bool {
        let added = {
            let mut guard = self.session_pins.lock().unwrap_or_else(|p| p.into_inner());
            guard.pin_digest(session_id, digest)
        };
        match added {
            Some(true) => {
                if let Some(key) = ObjectKey::from_object(&Object::Blob(digest)) {
                    let mut shard = self.object_shards[key.shard()].write().unwrap_or_else(|p| p.into_inner());
                    let _ = shard.pin(&key);
                }
                true
            }
            Some(false) => true,
            None => false,
        }
    }

    fn read_action_payload(&self, key: &Digest) -> Option<Vec<u8>> {
        let obj = Object::Action(*key);
        if let Some(cached) = self.hot_cache_get(&obj) {
            self.touch_object_lru(&obj);
            return Some(cached.to_vec());
        }
        let mut out = Vec::new();
        if self.read_object_append(&obj, &mut out).is_ok() {
            self.hot_cache_put(&obj, &out);
            self.touch_object_lru(&obj);
            self.store.touch_action(key);
            return Some(out);
        }
        None
    }

    fn prepare_action(&self, pre_key: &Digest, slabs: &mut WorkerSlabs) -> ReplyHead {
        self.stats.lookups.fetch_add(1, Ordering::Relaxed);
        let req = match batch::PrepareRequest::decode_json(&slabs.req.body) {
            Ok(req) => req,
            Err(error) => return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n")),
        };
        let (lease_created, ttl_ms) = self.touch_session_lease(&req.session_id, req.pin_ttl_ms);
        let cache_epoch = self.current_epoch(&req.namespace);
        let epoch_mismatch = req
            .known_cache_epoch
            .as_deref()
            .is_some_and(|known| !known.is_empty() && known != cache_epoch);

        self.refresh(pre_key, &mut slabs.evict_scratch);
        self.manifests_newest_into(pre_key, &mut slabs.manifest_scratch, &mut slabs.manifest_list);
        let manifests = slabs.manifest_list.clone();

        let mut matched: Option<(Digest, Vec<u8>)> = None;
        if let Some(key) = req.action_key
            && let Some(bytes) = self.read_action_payload(&key)
        {
            matched = Some((key, bytes));
        }
        if matched.is_none() {
            for manifest in &manifests {
                let candidate = nanorust::key::action_key(pre_key, manifest);
                if let Some(bytes) = self.read_action_payload(&candidate) {
                    matched = Some((candidate, bytes));
                    break;
                }
            }
        }

        if let Some((matched_key, action_bytes)) = matched {
            self.stats.hits.fetch_add(1, Ordering::Relaxed);
            self.stats.lookup_hits.fetch_add(1, Ordering::Relaxed);
            let mut pinned_count = 0usize;
            if let Some(out_blobs) = nanorust::key::action_blobs(&action_bytes) {
                let mut seen = BTreeSet::new();
                for digest in out_blobs {
                    if seen.insert(digest)
                        && self.object_size_fast(&Object::Blob(digest)).is_some()
                        && self.pin_blob_for_session(&req.session_id, digest)
                    {
                        pinned_count += 1;
                    }
                }
            }
            let response = batch::PrepareResponse {
                hit: true,
                cache_epoch,
                epoch_mismatch,
                matched_action_key: Some(matched_key),
                action_bytes: Some(action_bytes),
                manifests,
                missing_blobs: Vec::new(),
                probed_inputs: false,
                pinned_count,
                lease_created,
                ttl_ms,
            };
            let json = response.encode_json();
            return reply_typed(&mut slabs.resp_body, 200, "application/json", json.as_bytes());
        }

        self.stats.misses.fetch_add(1, Ordering::Relaxed);
        let mut seen = BTreeSet::new();
        let mut missing_blobs = Vec::new();
        let mut pinned_count = 0usize;
        for digest in req.input_blobs {
            if !seen.insert(digest) {
                continue;
            }
            if self.object_size_fast(&Object::Blob(digest)).is_some() {
                if self.pin_blob_for_session(&req.session_id, digest) {
                    pinned_count += 1;
                }
            } else {
                missing_blobs.push(digest);
            }
        }
        let response = batch::PrepareResponse {
            hit: false,
            cache_epoch,
            epoch_mismatch,
            matched_action_key: None,
            action_bytes: None,
            manifests,
            missing_blobs,
            probed_inputs: true,
            pinned_count,
            lease_created,
            ttl_ms,
        };
        let json = response.encode_json();
        reply_typed(&mut slabs.resp_body, 200, "application/json", json.as_bytes())
    }

    fn verify_and_pin(&self, slabs: &mut WorkerSlabs) -> ReplyHead {
        if slabs.req.method != "POST" {
            return reply_text(&mut slabs.resp_body, 405, "");
        }
        let req = match batch::VerifyAndPinRequest::decode_json(&slabs.req.body) {
            Ok(req) => req,
            Err(error) => return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n")),
        };
        let (lease_created, ttl_ms) = self.touch_session_lease(&req.session_id, req.pin_ttl_ms);
        let cache_epoch = self.current_epoch(&req.namespace);
        let epoch_mismatch = req
            .known_cache_epoch
            .as_deref()
            .is_some_and(|known| !known.is_empty() && known != cache_epoch);
        if epoch_mismatch {
            let response = batch::VerifyAndPinResponse {
                cache_epoch,
                epoch_mismatch: true,
                lease_created,
                ttl_ms,
                pinned_count: 0,
                missing_digests: Vec::new(),
                unpinned_digests: Vec::new(),
            };
            let json = response.encode_json();
            return reply_typed(&mut slabs.resp_body, 200, "application/json", json.as_bytes());
        }

        let mut seen = BTreeSet::new();
        let mut missing_digests = Vec::new();
        let mut unpinned_digests = Vec::new();
        let mut pinned_count = 0usize;
        for digest in req.digests {
            if !seen.insert(digest) {
                continue;
            }
            if self.object_size_fast(&Object::Blob(digest)).is_none() {
                missing_digests.push(digest);
            } else if self.pin_blob_for_session(&req.session_id, digest) {
                pinned_count += 1;
            } else {
                unpinned_digests.push(digest);
            }
        }
        let response = batch::VerifyAndPinResponse {
            cache_epoch,
            epoch_mismatch: false,
            lease_created,
            ttl_ms,
            pinned_count,
            missing_digests,
            unpinned_digests,
        };
        let json = response.encode_json();
        reply_typed(&mut slabs.resp_body, 200, "application/json", json.as_bytes())
    }

    fn purge(&self, role: Role, slabs: &mut WorkerSlabs) -> ReplyHead {
        if slabs.req.method != "POST" {
            return reply_text(&mut slabs.resp_body, 405, "");
        }
        if self.read_only {
            return reply_text(&mut slabs.resp_body, 403, "read-only\n");
        }
        if role != Role::Write {
            return reply_text(&mut slabs.resp_body, 403, "read-only token\n");
        }
        let (namespace, clear_objects) = if slabs.req.body.is_empty() {
            (batch::DEFAULT_NAMESPACE.to_string(), false)
        } else {
            let Ok(text) = std::str::from_utf8(&slabs.req.body) else {
                return reply_text(&mut slabs.resp_body, 400, "purge body is not UTF-8\n");
            };
            let val = match nanorust::json::parse(text) {
                Ok(val) => val,
                Err(err) => return reply_text(&mut slabs.resp_body, 400, &format!("{err}\n")),
            };
            let ns = val
                .get("namespace")
                .and_then(nanorust::json::Value::text)
                .unwrap_or(batch::DEFAULT_NAMESPACE)
                .to_string();
            if !batch::is_valid_namespace(&ns) {
                return reply_text(&mut slabs.resp_body, 400, "invalid namespace\n");
            }
            let clear = matches!(val.get("clear_objects"), Some(nanorust::json::Value::Bool(true)));
            (ns, clear)
        };
        let (previous_epoch, cache_epoch) = self.rotate_epoch(&namespace);
        let mut purged_objects = 0u64;
        if clear_objects {
            let released = {
                let mut pins = self.session_pins.lock().unwrap_or_else(|p| p.into_inner());
                pins.clear_all()
            };
            if !released.is_empty() {
                self.unpin_object_blobs(&released);
            }
            for shard in &self.hot_cache_shards {
                let mut guard = shard.write().unwrap_or_else(|p| p.into_inner());
                let keys: Vec<ObjectKey> = guard.iter_keys().collect();
                for k in keys {
                    let _ = guard.remove(&k);
                }
            }
            for shard in &self.object_shards {
                let mut guard = shard.write().unwrap_or_else(|p| p.into_inner());
                while let Some(item) = guard.evict_one() {
                    self.stats.entries.fetch_sub(1, Ordering::Relaxed);
                    self.stats.bytes.fetch_sub(item.bytes, Ordering::Relaxed);
                    let obj = item.key.to_object();
                    let _ = fs::remove_file(object_path(&self.store, &obj));
                    if item.key.kind == ObjectKind::Manifest {
                        let m_shard = shard_of_digest(&item.key.primary);
                        let mut mguard = self.manifest_shards[m_shard].write().unwrap_or_else(|p| p.into_inner());
                        mguard.remove_manifest(&item.key.primary, &item.key.secondary);
                    }
                    purged_objects += 1;
                }
            }
        }
        let prev_json = match previous_epoch {
            Some(prev) => format!("\"{prev}\""),
            None => "null".to_string(),
        };
        let body = format!(
            "{{\"namespace\":\"{namespace}\",\"previous_epoch\":{prev_json},\"cache_epoch\":\"{cache_epoch}\",\"purged_objects\":{purged_objects}}}
"
        );
        reply_typed(&mut slabs.resp_body, 200, "application/json", body.as_bytes())
    }

    fn shard_select(&self, slabs: &mut WorkerSlabs) -> ReplyHead {
        if slabs.req.method != "POST" {
            return reply_text(&mut slabs.resp_body, 405, "");
        }
        let Ok(text) = std::str::from_utf8(&slabs.req.body) else {
            return reply_text(&mut slabs.resp_body, 400, "shard select body is not UTF-8\n");
        };
        let val = match nanorust::json::parse(text) {
            Ok(val) => val,
            Err(err) => return reply_text(&mut slabs.resp_body, 400, &format!("{err}\n")),
        };
        let estimated_work_ms = match val.get("estimated_work_ms") {
            Some(nanorust::json::Value::Number(num)) => num.parse::<u64>().unwrap_or(1000),
            _ => 1000,
        };
        let affinity_key = match val.get("affinity_key") {
            None | Some(nanorust::json::Value::Null) => None,
            Some(nanorust::json::Value::Text(hex)) => match Digest::from_hex(hex) {
                Some(digest) => Some(digest),
                None => return reply_text(&mut slabs.resp_body, 400, "invalid affinity_key\n"),
            },
            _ => return reply_text(&mut slabs.resp_body, 400, "affinity_key must be a string\n"),
        };
        let Some(nanorust::json::Value::List(items)) = val.get("workers") else {
            return reply_text(&mut slabs.resp_body, 400, "missing workers array\n");
        };
        if items.is_empty() || items.len() > shard::SHARDS_MAX {
            return reply_text(&mut slabs.resp_body, 400, "workers count out of range\n");
        }
        let mut workers = Vec::with_capacity(items.len());
        let mut ids = Vec::with_capacity(items.len());
        for item in items {
            let Some(id) = item.get("id").and_then(nanorust::json::Value::text) else {
                return reply_text(&mut slabs.resp_body, 400, "worker missing id\n");
            };
            let speed_score = match item.get("speed_score") {
                Some(nanorust::json::Value::Number(num)) => num.parse::<u32>().unwrap_or(1000),
                _ => 1000,
            };
            let rtt_ms = match item.get("rtt_ms") {
                Some(nanorust::json::Value::Number(num)) => num.parse::<u32>().unwrap_or(1),
                _ => 1,
            };
            let active_jobs = match item.get("active_jobs") {
                Some(nanorust::json::Value::Number(num)) => num.parse::<u32>().unwrap_or(0),
                _ => 0,
            };
            let max_slots = match item.get("max_slots") {
                Some(nanorust::json::Value::Number(num)) => num.parse::<u32>().unwrap_or(1),
                _ => 1,
            };
            let healthy = match item.get("healthy") {
                Some(nanorust::json::Value::Bool(flag)) => *flag,
                _ => true,
            };
            ids.push(id.to_string());
            workers.push(shard::WorkerProfile {
                id: id.to_string(),
                speed_score,
                rtt_ms,
                active_jobs,
                max_slots,
                healthy,
            });
        }
        let ranked = shard::rank_workers(&workers, estimated_work_ms, affinity_key.as_ref());
        let cas_owner = affinity_key.as_ref().map(|key| ids[shard::owner(key, &ids)].clone());
        use std::fmt::Write as _;
        let mut out = String::from("{");
        match ranked.first() {
            Some(best) => {
                let _ = write!(out, "\"selected\":\"{}\"", best.id);
            }
            None => out.push_str("\"selected\":null"),
        }
        match cas_owner {
            Some(owner) => {
                let _ = write!(out, ",\"cas_owner\":\"{owner}\"");
            }
            None => out.push_str(",\"cas_owner\":null"),
        }
        out.push_str(",\"ranked\":[");
        for (i, entry) in ranked.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                "{{\"id\":\"{}\",\"predicted_completion_us\":{},\"load_factor_milli\":{},\"affinity_score\":{}}}",
                entry.id, entry.predicted_completion_us, entry.load_factor_milli, entry.affinity_score
            );
        }
        out.push_str("]}\n");
        reply_typed(&mut slabs.resp_body, 200, "application/json", out.as_bytes())
    }

    fn lookup(&self, pre_key: &Digest, slabs: &mut WorkerSlabs) -> ReplyHead {
        self.stats.lookups.fetch_add(1, Ordering::Relaxed);
        self.refresh(pre_key, &mut slabs.evict_scratch);
        self.manifests_newest_into(pre_key, &mut slabs.manifest_scratch, &mut slabs.manifest_list);
        slabs.objects_scratch.clear();
        for index in 0..slabs.manifest_list.len() {
            let manifest = slabs.manifest_list[index];
            slabs.objects_scratch.push(Object::Manifest(*pre_key, manifest));
            slabs
                .objects_scratch
                .push(Object::Action(nanorust::key::action_key(pre_key, &manifest)));
        }
        if !slabs.manifest_list.is_empty() {
            self.stats.lookup_hits.fetch_add(1, Ordering::Relaxed);
        }
        let objects = std::mem::take(&mut slabs.objects_scratch);
        self.write_records_into(&objects, slabs);
        slabs.objects_scratch = objects;
        reply_slab(200, None)
    }

    fn batch(&self, role: Role, route: Route, family: &Digest, slabs: &mut WorkerSlabs) -> ReplyHead {
        match (slabs.req.method.as_str(), route) {
            ("GET", Route::Lookup) => self.lookup(family, slabs),
            ("POST", Route::Fetch) => match batch::decode_wants_into(&slabs.req.body, &mut slabs.wants_scratch) {
                Err(error) => reply_text(&mut slabs.resp_body, 400, &format!("{error}\n")),
                Ok(()) => {
                    let wants = std::mem::take(&mut slabs.wants_scratch);
                    self.obtain(family, &wants, &mut slabs.evict_scratch);
                    self.write_records_into(&wants, slabs);
                    slabs.wants_scratch = wants;
                    reply_slab(200, None)
                }
            },
            ("POST", Route::Missing) => match batch::decode_wants_into(&slabs.req.body, &mut slabs.wants_scratch) {
                Err(error) => reply_text(&mut slabs.resp_body, 400, &format!("{error}\n")),
                Ok(()) => {
                    slabs.absent_scratch.clear();
                    for object in &slabs.wants_scratch {
                        if self.object_size_fast(object).is_none() {
                            slabs.absent_scratch.push(object.clone());
                        }
                    }
                    batch::encode_wants_into(&slabs.absent_scratch, &mut slabs.resp_body);
                    reply_slab(200, None)
                }
            },
            ("POST", Route::Upload) if self.read_only => {
                self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                reply_text(&mut slabs.resp_body, 403, "read-only\n")
            }
            ("POST", Route::Upload) => self.upload(role, family, slabs),
            ("POST", Route::Prepare) => self.prepare_action(family, slabs),
            _ => reply_text(&mut slabs.resp_body, 405, ""),
        }
    }

    fn upload(&self, role: Role, family: &Digest, slabs: &mut WorkerSlabs) -> ReplyHead {
        let target_store = match role {
            Role::Write => self.store.as_ref(),
            Role::Read => match &self.quarantine {
                Some(quarantine) => quarantine.as_ref(),
                None => {
                    self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                    return reply_text(&mut slabs.resp_body, 403, "read-only token\n");
                }
            },
        };
        let mut records: Vec<BorrowedRecord<'_>> = Vec::new();
        if let Err(error) = batch::decode_records_borrowed(&slabs.req.body, &mut records) {
            self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
            return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"));
        }
        for record in &records {
            let checked = match record.status {
                BorrowedStatus::Present(bytes) => verify_upload_object(&record.object, bytes),
                _ => Err("an upload record has no bytes".to_string()),
            };
            if let Err(error) = checked {
                self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                return reply_text(&mut slabs.resp_body, 400, &format!("{:?}: {error}\n", record.object));
            }
        }
        let mut stored = 0u64;
        let ts = now_ns();
        for record in &records {
            let BorrowedStatus::Present(bytes) = record.status else { continue };
            let (logical, already_framed) = match logical_upload_bytes(&record.object, bytes) {
                Ok(data) => data,
                Err(error) => {
                    self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                    return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"));
                }
            };
            if role == Role::Write && (logical.len() as u64) > self.total_max_bytes() {
                self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                return reply_text(
                    &mut slabs.resp_body,
                    503,
                    &format!(
                        "{}\n",
                        Refusal::ObjectTooLarge {
                            bytes: logical.len() as u64,
                            max_bytes: self.total_max_bytes(),
                        }
                    ),
                );
            }
            if role == Role::Write
                && let Some(s3) = &self.s3
                && let Err(error) = s3.put_object(&s3_object_key(&record.object), &logical)
            {
                self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                return reply_text(&mut slabs.resp_body, 503, &format!("{error}\n"));
            }
            match store_object_on_disk(target_store, &record.object, bytes, already_framed) {
                Ok(created) => {
                    if role == Role::Write {
                        if let Err(refusal) = self.record_object(&record.object, logical.len() as u64, ts, &mut slabs.evict_scratch) {
                            self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                            return reply_text(&mut slabs.resp_body, 503, &format!("{refusal}\n"));
                        }
                        self.hot_cache_put(&record.object, &logical);
                        if created {
                            stored += 1;
                        }
                    } else if created {
                        stored += 1;
                    }
                }
                Err(error) => {
                    return reply_text(&mut slabs.resp_body, 500, &format!("{error}\n"));
                }
            }
        }
        let total_records = records.len() as u64;
        match role {
            Role::Write => {
                self.stats.uploads_accepted.fetch_add(total_records, Ordering::Relaxed);
                if self.tier.is_some() {
                    self.forward(*family, records.into_iter().map(|record| record.object).collect());
                }
            }
            Role::Read => {
                self.stats.quarantine_uploads.fetch_add(total_records, Ordering::Relaxed);
            }
        }
        reply_text(&mut slabs.resp_body, 200, &format!("stored {stored}\n"))
    }

    fn object(&self, role: Role, object: &Object, slabs: &mut WorkerSlabs) -> ReplyHead {
        match (slabs.req.method.as_str(), object) {
            ("GET", Object::Manifests(pre_key)) => {
                self.refresh(pre_key, &mut slabs.evict_scratch);
                self.manifests_newest_into(pre_key, &mut slabs.manifest_scratch, &mut slabs.manifest_list);
                let mut names: Vec<String> = slabs.manifest_list.iter().map(Digest::hex).collect();
                names.sort();
                slabs.resp_body.clear();
                for name in &names {
                    slabs.resp_body.extend_from_slice(name.as_bytes());
                    slabs.resp_body.push(b'\n');
                }
                reply_slab(if names.is_empty() { 404 } else { 200 }, None)
            }
            ("GET", _) => {
                if let Some(cached) = self.hot_cache_get(object) {
                    self.touch_object_lru(object);
                    self.stats.hits.fetch_add(1, Ordering::Relaxed);
                    return ReplyHead {
                        status: 200,
                        content_type: None,
                        body: ReplyBody::Hot(cached),
                    };
                }
                self.obtain(&shard::key_of(object), std::slice::from_ref(object), &mut slabs.evict_scratch);
                if let Some(cached) = self.hot_cache_get(object) {
                    self.touch_object_lru(object);
                    self.stats.hits.fetch_add(1, Ordering::Relaxed);
                    return ReplyHead {
                        status: 200,
                        content_type: None,
                        body: ReplyBody::Hot(cached),
                    };
                }
                slabs.resp_body.clear();
                match self.read_object_append(object, &mut slabs.resp_body) {
                    Ok(_) => {
                        self.hot_cache_put(object, &slabs.resp_body);
                        self.touch_object_lru(object);
                        if let Object::Action(key) = object {
                            self.store.touch_action(key);
                        }
                        self.stats.hits.fetch_add(1, Ordering::Relaxed);
                        reply_slab(200, None)
                    }
                    Err(_) => {
                        self.forget_missing_object(object);
                        self.stats.misses.fetch_add(1, Ordering::Relaxed);
                        reply_text(&mut slabs.resp_body, 404, "")
                    }
                }
            }
            ("HEAD", _) => {
                let exists = self.object_size_fast(object).is_some()
                    || self
                        .s3
                        .as_ref()
                        .is_some_and(|s3| s3.head_object(&s3_object_key(object)).unwrap_or(false));
                reply_text(&mut slabs.resp_body, if exists { 200 } else { 404 }, "")
            }
            ("PUT", _) if self.read_only => {
                self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                reply_text(&mut slabs.resp_body, 403, "read-only\n")
            }
            ("PUT", _) => {
                let target_store = match role {
                    Role::Write => self.store.as_ref(),
                    Role::Read => match &self.quarantine {
                        Some(quarantine) => quarantine.as_ref(),
                        None => {
                            self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                            return reply_text(&mut slabs.resp_body, 403, "read-only token\n");
                        }
                    },
                };
                if let Err(error) = verify_upload_object(object, &slabs.req.body) {
                    self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                    return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"));
                }
                let (logical, already_framed) = match logical_upload_bytes(object, &slabs.req.body) {
                    Ok(data) => data,
                    Err(error) => {
                        self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                        return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"));
                    }
                };
                if role == Role::Write && (logical.len() as u64) > self.total_max_bytes() {
                    self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                    return reply_text(
                        &mut slabs.resp_body,
                        503,
                        &format!(
                            "{}\n",
                            Refusal::ObjectTooLarge {
                                bytes: logical.len() as u64,
                                max_bytes: self.total_max_bytes(),
                            }
                        ),
                    );
                }
                if role == Role::Write
                    && let Some(s3) = &self.s3
                    && let Err(error) = s3.put_object(&s3_object_key(object), &logical)
                {
                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                    return reply_text(&mut slabs.resp_body, 503, &format!("{error}\n"));
                }
                match store_object_on_disk(target_store, object, &slabs.req.body, already_framed) {
                    Err(error) => {
                        self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                        reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"))
                    }
                    Ok(created) => {
                        match role {
                            Role::Write => {
                                if let Err(refusal) = self.record_object(object, logical.len() as u64, now_ns(), &mut slabs.evict_scratch) {
                                    self.stats.uploads_rejected.fetch_add(1, Ordering::Relaxed);
                                    return reply_text(&mut slabs.resp_body, 503, &format!("{refusal}\n"));
                                }
                                self.hot_cache_put(object, &logical);
                                if created && self.tier.is_some() {
                                    self.forward(shard::key_of(object), vec![object.clone()]);
                                }
                                self.stats.uploads_accepted.fetch_add(1, Ordering::Relaxed);
                            }
                            Role::Read => {
                                self.stats.quarantine_uploads.fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        reply_text(&mut slabs.resp_body, if created { 201 } else { 200 }, "")
                    }
                }
            }
            _ => reply_text(&mut slabs.resp_body, 405, ""),
        }
    }

    fn drain(&self, tier: &Tier, family: &Digest) {
        let deadline = Instant::now() + FLIGHT_WAIT_MAX;
        let p_shard = &tier.pending[shard_of_digest(family)];
        let mut pending = p_shard.map.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        while pending.contains_key(family) {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return;
            }
            pending = p_shard
                .drained
                .wait_timeout(pending, left)
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .0;
        }
    }

    fn lease(&self, role: Role, pre_key: &Digest, key: &Digest, slabs: &mut WorkerSlabs) -> ReplyHead {
        if self.read_only {
            return reply_text(&mut slabs.resp_body, 404, "no leases on a read-only server\n");
        }
        if role != Role::Write {
            return reply_text(&mut slabs.resp_body, 403, "read-only token\n");
        }
        if slabs.req.method != "POST" {
            return reply_text(&mut slabs.resp_body, 405, "");
        }
        let ask = match Ask::decode(&slabs.req.body) {
            Ok(ask) => ask,
            Err(error) => {
                return reply_text(&mut slabs.resp_body, 400, &format!("{error}\n"));
            }
        };
        if ask.verb == Verb::Claim {
            self.stats.lease_claims.fetch_add(1, Ordering::Relaxed);
        }
        let mut answer = None;
        if let Some(tier) = &self.tier {
            if ask.verb == Verb::Release {
                self.drain(tier, pre_key);
            }
            match self.upstream(tier, |mirror| mirror.meet(pre_key, key, &ask)) {
                Ok(Some(forwarded)) => {
                    self.stats.lease_forwarded.fetch_add(1, Ordering::Relaxed);
                    if matches!(forwarded, Answer::Granted { .. }) {
                        let mut guard = self.fresh_shards[shard_of_digest(pre_key)]
                            .lock()
                            .unwrap_or_else(|poisoned| poisoned.into_inner());
                        guard.forget(pre_key);
                    }
                    answer = Some(forwarded);
                }
                Ok(None) => {}
                Err(_) => {
                    self.stats.upstream_errors.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
        let answer = answer.unwrap_or_else(|| {
            let now_ms = u64::try_from(self.clock.elapsed().as_millis()).unwrap_or(u64::MAX);
            let mut guard = self.lease_shards[shard_of_digest(key)]
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            guard.decide(key, &ask, now_ms)
        });
        match answer {
            Answer::Granted { .. } => {
                self.stats.lease_granted.fetch_add(1, Ordering::Relaxed);
            }
            Answer::Held { .. } => {
                self.stats.lease_held.fetch_add(1, Ordering::Relaxed);
            }
            Answer::Released => {
                self.stats.lease_released.fetch_add(1, Ordering::Relaxed);
            }
            Answer::Lost => {
                self.stats.lease_lost.fetch_add(1, Ordering::Relaxed);
            }
            Answer::Full => {}
        }
        reply_text(&mut slabs.resp_body, answer.status(), &answer.encode())
    }

    fn handle(&self, slabs: &mut WorkerSlabs) -> ReplyHead {
        if slabs.req.path == remote::HEALTHZ_PATH {
            return match slabs.req.method.as_str() {
                "GET" => reply_typed(&mut slabs.resp_body, 200, "text/plain", b"ok\n"),
                _ => reply_text(&mut slabs.resp_body, 405, ""),
            };
        }
        let Some(role) = self.auth.authenticate(slabs.req.token()) else {
            return reply_text(&mut slabs.resp_body, 401, "token required\n");
        };
        if slabs.req.path == batch::STATS_PATH {
            return match slabs.req.method.as_str() {
                "GET" => {
                    self.stats.write_json_into(self.clock.elapsed().as_secs(), &mut slabs.resp_body);
                    reply_slab(200, Some("application/json"))
                }
                _ => reply_text(&mut slabs.resp_body, 405, ""),
            };
        }
        if slabs.req.path == batch::STATUS_PATH || slabs.req.path.starts_with("/v1/status?") {
            return match slabs.req.method.as_str() {
                "GET" => {
                    let namespace = slabs
                        .req
                        .path
                        .split_once("?namespace=")
                        .map_or(batch::DEFAULT_NAMESPACE, |(_, ns)| ns);
                    if !batch::is_valid_namespace(namespace) {
                        return reply_text(&mut slabs.resp_body, 400, "invalid namespace\n");
                    }
                    let epoch = self.current_epoch(namespace);
                    self.stats
                        .write_status_json_into(self.clock.elapsed().as_secs(), namespace, &epoch, &mut slabs.resp_body);
                    reply_slab(200, Some("application/json"))
                }
                _ => reply_text(&mut slabs.resp_body, 405, ""),
            };
        }
        if slabs.req.path == batch::VERIFY_AND_PIN_PATH {
            return self.verify_and_pin(slabs);
        }
        if slabs.req.path == batch::PURGE_PATH {
            return self.purge(role, slabs);
        }
        if slabs.req.path == batch::SHARD_SELECT_PATH {
            return self.shard_select(slabs);
        }
        if let Some((pre_key, key)) = meet::parse_path(&slabs.req.path) {
            return self.lease(role, &pre_key, &key, slabs);
        }
        if let Some((route, family)) = batch::parse_route(&slabs.req.path) {
            return self.batch(role, route, &family, slabs);
        }
        match remote::parse_path(&slabs.req.path) {
            Some(object) => self.object(role, &object, slabs),
            None => reply_text(&mut slabs.resp_body, 404, "no such object\n"),
        }
    }

    fn process_one_request(&self, reader: &mut BufReader<http::Stream>, slabs: &mut WorkerSlabs) -> io::Result<bool> {
        let body_max = remote::OBJECT_BYTES_MAX.max(batch::FRAME_BYTES_MAX);
        match http::read_request_into(reader, body_max, &mut slabs.req) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::InvalidData => {
                let message = format!("{error}\n");
                let _ = http::respond_into(reader.get_mut(), &mut slabs.resp_head, 400, None, message.as_bytes(), false);
                slabs.trim();
                return Ok(false);
            }
            Err(_) => {
                slabs.trim();
                return Ok(false);
            }
        }
        self.stats.requests.fetch_add(1, Ordering::Relaxed);
        self.stats.bytes_in.fetch_add(slabs.req.body.len() as u64, Ordering::Relaxed);
        self.stats.busy.fetch_add(1, Ordering::Relaxed);
        let head = self.handle(slabs);
        self.stats.busy.fetch_sub(1, Ordering::Relaxed);
        self.stats.last_ms.store(now_ms(), Ordering::Relaxed);
        let keep = !slabs.req.close;
        let body_slice: &[u8] = if slabs.req.method == "HEAD" {
            &[]
        } else {
            match &head.body {
                ReplyBody::Slab => &slabs.resp_body,
                ReplyBody::Hot(cached) => cached,
            }
        };
        self.stats.bytes_out.fetch_add(body_slice.len() as u64, Ordering::Relaxed);
        let result = http::respond_into(
            reader.get_mut(),
            &mut slabs.resp_head,
            head.status,
            head.content_type,
            body_slice,
            keep,
        );
        slabs.trim();
        result?;
        Ok(keep)
    }

    #[cfg(target_os = "linux")]
    fn reactor_loop(self: Arc<Server>) {
        let Some(reactor) = &self.reactor else { return };
        let mut events = [EpollEvent { events: 0, data: 0 }; EPOLL_EVENTS_MAX];
        let mut last_reap = Instant::now();
        loop {
            if let Ok(count) = reactor.epfd.wait(&mut events, EPOLL_WAIT_MILLISECONDS) {
                for event in &events[..count] {
                    let slot_id = event.data as usize;
                    if slot_id < SERVE_CONNECTIONS_MAX
                        && let Some(conn) = reactor.take_ready(slot_id)
                    {
                        self.work_queue.push(slot_id, conn);
                    }
                }
            }
            if last_reap.elapsed() >= SERVE_REAP_INTERVAL {
                last_reap = Instant::now();
                let reaped = reactor.reap_idle();
                if reaped > 0 {
                    self.stats.open.fetch_sub(reaped, Ordering::SeqCst);
                }
            }
        }
    }

    fn worker_loop(self: Arc<Server>) {
        let mut slabs = WorkerSlabs::new();
        loop {
            let (slot_id, mut conn) = self.work_queue.pop();
            #[cfg(target_os = "linux")]
            if let Some(reactor) = &self.reactor {
                let mut keep_open = true;
                for _ in 0..SERVE_PIPELINE_BURST_MAX {
                    match self.process_one_request(&mut conn.reader, &mut slabs) {
                        Ok(true) => {
                            if conn.reader.buffer().is_empty() {
                                break;
                            }
                        }
                        Ok(false) | Err(_) => {
                            keep_open = false;
                            break;
                        }
                    }
                }
                if keep_open {
                    if !conn.reader.buffer().is_empty() {
                        self.work_queue.push(slot_id, conn);
                    } else if !reactor.park(slot_id, conn) {
                        self.stats.open.fetch_sub(1, Ordering::SeqCst);
                    }
                } else {
                    reactor.close_busy(slot_id, conn);
                    self.stats.open.fetch_sub(1, Ordering::SeqCst);
                }
                continue;
            }
            let _ = slot_id;
            let _ = conn.reader.get_ref().set_timeouts(SERVE_IDLE_TIMEOUT, http::IO_TIMEOUT);
            while let Ok(true) = self.process_one_request(&mut conn.reader, &mut slabs) {}
            self.stats.open.fetch_sub(1, Ordering::SeqCst);
        }
    }
}

struct ServeArgs {
    listen: String,
    read_only: bool,
    limit: Option<u64>,
    hot_cache_bytes: Option<u64>,
    workers: Option<usize>,
    upstream: Option<String>,
    s3_endpoint: Option<String>,
    s3_bucket: Option<String>,
    s3_region: Option<String>,
    write_tokens: BTreeSet<String>,
    read_tokens: BTreeSet<String>,
    write_token_files: Vec<PathBuf>,
    read_token_files: Vec<PathBuf>,
    quarantine_dir: Option<PathBuf>,
    explicit_auth: bool,
}

fn take_value<'a>(args: &'a [String], index: &mut usize, name: &str) -> Result<&'a str, String> {
    if let Some(rest) = args[*index].strip_prefix(&format!("{name}=")) {
        if rest.is_empty() {
            return Err(format!("nanorust store serve: {name} needs a value"));
        }
        return Ok(rest);
    }
    let Some(next) = args.get(*index + 1) else {
        return Err(format!("nanorust store serve: {name} needs a value"));
    };
    *index += 1;
    Ok(next.as_str())
}

fn parse_serve_args(args: &[String]) -> Result<ServeArgs, String> {
    let mut out = ServeArgs {
        listen: SERVE_LISTEN_DEFAULT.to_string(),
        read_only: false,
        limit: None,
        hot_cache_bytes: None,
        workers: None,
        upstream: None,
        s3_endpoint: None,
        s3_bucket: None,
        s3_region: None,
        write_tokens: BTreeSet::new(),
        read_tokens: BTreeSet::new(),
        write_token_files: Vec::new(),
        read_token_files: Vec::new(),
        quarantine_dir: None,
        explicit_auth: false,
    };
    let mut index = 0usize;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--read-only" {
            out.read_only = true;
        } else if arg == "--listen" || arg.starts_with("--listen=") {
            out.listen = take_value(args, &mut index, "--listen")?.to_string();
        } else if arg == "--max-size" || arg.starts_with("--max-size=") {
            let text = take_value(args, &mut index, "--max-size")
                .map_err(|_| "nanorust store serve: --max-size needs a size like 40G".to_string())?;
            out.limit = Some(
                crate::storecmd::parse_size(text).ok_or_else(|| "nanorust store serve: --max-size needs a size like 40G".to_string())?,
            );
        } else if arg == "--hot-cache-size" || arg.starts_with("--hot-cache-size=") {
            let text = take_value(args, &mut index, "--hot-cache-size")
                .map_err(|_| "nanorust store serve: --hot-cache-size needs a size like 256M".to_string())?;
            out.hot_cache_bytes = Some(
                crate::storecmd::parse_size(text)
                    .ok_or_else(|| "nanorust store serve: --hot-cache-size needs a size like 256M".to_string())?,
            );
        } else if arg == "--workers" || arg.starts_with("--workers=") {
            let text = take_value(args, &mut index, "--workers")?;
            let count = text
                .parse::<usize>()
                .ok()
                .filter(|&value| (1..=SERVE_WORKERS_MAX).contains(&value))
                .ok_or_else(|| format!("nanorust store serve: --workers must be 1..={SERVE_WORKERS_MAX}"))?;
            out.workers = Some(count);
        } else if arg == "--upstream" || arg.starts_with("--upstream=") {
            let urls = take_value(args, &mut index, "--upstream")
                .map_err(|_| "nanorust store serve: --upstream needs a URL like http://cache:7878".to_string())?;
            out.upstream = Some(urls.to_string());
        } else if arg == "--s3-endpoint" || arg.starts_with("--s3-endpoint=") {
            out.s3_endpoint = Some(take_value(args, &mut index, "--s3-endpoint")?.to_string());
        } else if arg == "--s3-bucket" || arg.starts_with("--s3-bucket=") {
            out.s3_bucket = Some(take_value(args, &mut index, "--s3-bucket")?.to_string());
        } else if arg == "--s3-region" || arg.starts_with("--s3-region=") {
            out.s3_region = Some(take_value(args, &mut index, "--s3-region")?.to_string());
        } else if arg == "--token" || arg.starts_with("--token=") {
            let tok = take_value(args, &mut index, "--token")?;
            if let Some(tok) = remote::parse_token(tok) {
                out.write_tokens.insert(tok);
                out.explicit_auth = true;
            }
        } else if arg == "--write-token" || arg.starts_with("--write-token=") {
            let tok = take_value(args, &mut index, "--write-token")?;
            if let Some(tok) = remote::parse_token(tok) {
                out.write_tokens.insert(tok);
                out.explicit_auth = true;
            }
        } else if arg == "--write-tokens-file" || arg.starts_with("--write-tokens-file=") {
            let path = take_value(args, &mut index, "--write-tokens-file")?;
            out.write_token_files.push(PathBuf::from(path));
            out.explicit_auth = true;
        } else if arg == "--read-token" || arg.starts_with("--read-token=") {
            let tok = take_value(args, &mut index, "--read-token")?;
            if let Some(tok) = remote::parse_token(tok) {
                out.read_tokens.insert(tok);
                out.explicit_auth = true;
            }
        } else if arg == "--read-tokens-file" || arg.starts_with("--read-tokens-file=") {
            let path = take_value(args, &mut index, "--read-tokens-file")?;
            out.read_token_files.push(PathBuf::from(path));
            out.explicit_auth = true;
        } else if arg == "--quarantine-dir" || arg.starts_with("--quarantine-dir=") {
            let path = take_value(args, &mut index, "--quarantine-dir")?;
            out.quarantine_dir = Some(PathBuf::from(path));
        } else {
            return Err(format!("nanorust store serve: unknown flag {arg}"));
        }
        index += 1;
    }
    Ok(out)
}

pub fn serve(store: Store, args: &[String]) -> i32 {
    serve_with(store, args, Hooks::default())
}

pub fn serve_with(store: Store, args: &[String], hooks: Hooks) -> i32 {
    let mut parsed = match parse_serve_args(args) {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("{error}");
            return 2;
        }
    };
    if let Ok(env_token) = std::env::var(remote::ENV_TOKEN)
        && let Some(token) = remote::parse_token(&env_token)
    {
        parsed.write_tokens.insert(token);
    } else if !parsed.explicit_auth
        && let Some(path) = std::env::var_os(remote::ENV_TOKEN_FILE).filter(|value| !value.is_empty())
    {
        parsed.write_token_files.push(PathBuf::from(path));
    }
    if let Ok(env_write) = std::env::var("NANORUST_WRITE_TOKENS") {
        for token in remote::parse_token_csv(&env_write) {
            parsed.write_tokens.insert(token);
        }
    }
    if let Ok(env_read) = std::env::var("NANORUST_READ_TOKENS") {
        for token in remote::parse_token_csv(&env_read) {
            parsed.read_tokens.insert(token);
        }
    }
    let write_files: Vec<TokenListFile> = parsed.write_token_files.into_iter().map(TokenListFile::new).collect();
    let read_files: Vec<TokenListFile> = parsed.read_token_files.into_iter().map(TokenListFile::new).collect();
    let auth_enabled =
        !parsed.write_tokens.is_empty() || !parsed.read_tokens.is_empty() || !write_files.is_empty() || !read_files.is_empty();
    let fallback_upstream_token = parsed.write_tokens.iter().next().cloned().map(TokenSource::Static);
    let auth = Auth {
        enabled: auth_enabled,
        write_tokens: parsed.write_tokens,
        read_tokens: parsed.read_tokens,
        write_files,
        read_files,
    };
    let quarantine = match parsed.quarantine_dir {
        Some(dir) => match Store::open(&dir) {
            Ok(qstore) => Some(Arc::new(qstore)),
            Err(error) => {
                eprintln!("nanorust store serve: cannot open quarantine {}: {error}", dir.display());
                return 1;
            }
        },
        None => None,
    };
    let s3_endpoint = parsed
        .s3_endpoint
        .or_else(|| std::env::var("NANORUST_S3_ENDPOINT").ok().filter(|value| !value.is_empty()));
    let s3_bucket = parsed
        .s3_bucket
        .or_else(|| std::env::var("NANORUST_S3_BUCKET").ok().filter(|value| !value.is_empty()));
    let s3_region = parsed
        .s3_region
        .or_else(|| std::env::var("NANORUST_S3_REGION").ok().filter(|value| !value.is_empty()))
        .unwrap_or_else(|| "us-east-1".to_string());
    let s3 = match (s3_endpoint, s3_bucket) {
        (Some(endpoint), Some(bucket)) => {
            let access_key = std::env::var("NANORUST_S3_ACCESS_KEY").ok();
            let secret_key = std::env::var("NANORUST_S3_SECRET_KEY").ok();
            match S3Client::new(S3Config {
                endpoint,
                bucket,
                region: s3_region,
                access_key,
                secret_key,
            }) {
                Ok(client) => Some(Arc::new(client)),
                Err(error) => {
                    eprintln!("nanorust store serve: s3 config error: {error}");
                    return 2;
                }
            }
        }
        (None, None) => None,
        _ => {
            eprintln!("nanorust store serve: --s3-endpoint and --s3-bucket must both be set");
            return 2;
        }
    };
    let tier = match parsed.upstream {
        None => None,
        Some(urls) => {
            let upstream_token = std::env::var("NANORUST_UPSTREAM_TOKEN")
                .ok()
                .filter(|token| !token.is_empty())
                .map(TokenSource::Static)
                .or_else(TokenSource::from_env)
                .or(fallback_upstream_token);
            let mirror = match Mirror::new(&urls, upstream_token, hooks.upstream_down.clone()) {
                Ok(mirror) => mirror,
                Err(error) => {
                    eprintln!("nanorust store serve: --upstream {urls}: {error}");
                    return 2;
                }
            };
            let pending = (0..SHARD_COUNT).map(|_| PendingShard::new()).collect::<Vec<_>>().into_boxed_slice();
            Some(Tier {
                urls,
                mirror,
                queue: Mutex::new(VecDeque::with_capacity(FORWARD_QUEUE_MAX)),
                queued: Condvar::new(),
                pending,
                pending_total: AtomicUsize::new(0),
            })
        }
    };
    let listener = match hooks.listener {
        Some(listener) => listener,
        None => match http::bind(&parsed.listen) {
            Ok(listener) => listener,
            Err(error) => {
                eprintln!("nanorust store serve: cannot listen on {}: {error}", parsed.listen);
                return 1;
            }
        },
    };
    let bound = listener.display_addr(&parsed.listen);
    let has_existing = store_has_existing_files(&store);
    let per_shard_bytes = shard_budget_bytes(parsed.limit.unwrap_or(u64::MAX));
    let hot_total_bytes = parsed
        .hot_cache_bytes
        .unwrap_or(HOT_CACHE_BYTES_DEFAULT)
        .min(parsed.limit.unwrap_or(u64::MAX));
    let hot_shard_bytes = hot_cache_shard_budget_bytes(hot_total_bytes);
    let hot_cache_enabled = hot_shard_bytes > 0;
    let manifest_shards = (0..SHARD_COUNT)
        .map(|_| RwLock::new(ManifestShard::new(INDEX_SLOTS_PER_SHARD_DEFAULT)))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let object_shards = (0..SHARD_COUNT)
        .map(|_| RwLock::new(ObjectShard::new(OBJECT_SLOTS_PER_SHARD_DEFAULT, per_shard_bytes)))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let hot_cache_shards = (0..SHARD_COUNT)
        .map(|_| RwLock::new(HotCacheShard::new(HOT_CACHE_SLOTS_PER_SHARD_DEFAULT, hot_shard_bytes)))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let flight_shards = (0..SHARD_COUNT)
        .map(|_| FlightWaitShard::new())
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let fresh_shards = (0..SHARD_COUNT)
        .map(|_| Mutex::new(FreshnessShard::new(FRESH_SLOTS_PER_SHARD_DEFAULT)))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let lease_shards = (0..SHARD_COUNT)
        .map(|_| Mutex::new(LeaseShard::new(LEASE_SLOTS_PER_SHARD_DEFAULT)))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let epoch_file = store.layout.root.join("cache_epochs.txt");
    let mut epoch_table = match fs::read_to_string(&epoch_file) {
        Ok(text) => CacheEpochTable::decode_text(&text, CACHE_EPOCH_NAMESPACES_DEFAULT),
        Err(_) => CacheEpochTable::new(CACHE_EPOCH_NAMESPACES_DEFAULT),
    };
    let (_, epoch_created) = epoch_table.get_or_create(batch::DEFAULT_NAMESPACE, now_ns());
    if epoch_created || !epoch_file.is_file() {
        let _ = crate::store::write_atomic(&epoch_file, epoch_table.encode_text().as_bytes(), 0o644);
    }
    #[cfg(target_os = "linux")]
    let reactor = Reactor::new().ok();
    say!(
        "nanorust store serve: {} on http://{bound}{}{}{}{}{}",
        store.layout.root.display(),
        if parsed.read_only { ", read-only" } else { "" },
        if auth.enabled { ", token required" } else { "" },
        quarantine
            .as_ref()
            .map(|q| format!(", quarantine {}", q.layout.root.display()))
            .unwrap_or_default(),
        tier.as_ref().map(|tier| format!(", upstream {}", tier.urls)).unwrap_or_default(),
        s3.as_ref()
            .map(|client| format!(", s3 {}", client.display_target()))
            .unwrap_or_default()
    );
    let server = Arc::new(Server {
        store: Arc::new(store),
        quarantine,
        read_only: parsed.read_only,
        max_bytes: parsed.limit,
        hot_cache_enabled,
        auth,
        stats: Stats {
            last_ms: AtomicU64::new(now_ms()),
            identity: hooks.identity,
            ..Stats::default()
        },
        tier,
        s3,
        manifest_shards,
        object_shards,
        hot_cache_shards,
        flight_shards,
        fresh_shards,
        lease_shards,
        cache_epochs: Mutex::new(epoch_table),
        session_pins: Mutex::new(SessionPinTable::new(SESSION_PIN_SESSIONS_DEFAULT)),
        disk_indexed: AtomicBool::new(!has_existing),
        #[cfg(target_os = "linux")]
        reactor,
        work_queue: WorkQueue::new(),
        clock: Instant::now(),
    });
    if has_existing {
        let seeder = server.clone();
        std::thread::spawn(move || seeder.seed_store_background());
    }
    let worker_count = parsed.workers.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map_or(SERVE_WORKERS_MIN, |cpus| usize::from(cpus).saturating_mul(4))
            .clamp(SERVE_WORKERS_MIN, SERVE_WORKERS_DEFAULT_MAX)
    });
    for _ in 0..worker_count {
        let worker = server.clone();
        std::thread::spawn(move || worker.worker_loop());
    }
    #[cfg(target_os = "linux")]
    if server.reactor.is_some() {
        let poller = server.clone();
        std::thread::spawn(move || poller.reactor_loop());
    }
    if server.tier.is_some() {
        for _ in 0..FORWARD_WORKERS_MAX {
            let forwarder = server.clone();
            std::thread::spawn(move || forwarder.forwarder());
        }
    }
    if let Some(idle) = hooks.idle {
        let watcher = server.clone();
        std::thread::spawn(move || watcher.watch(idle));
    }
    loop {
        let Ok(mut stream) = listener.accept() else { continue };
        server.stats.connections_total.fetch_add(1, Ordering::Relaxed);
        if server.stats.open.load(Ordering::SeqCst) >= SERVE_CONNECTIONS_MAX {
            server.stats.connections_refused.fetch_add(1, Ordering::Relaxed);
            let _ = http::respond(&mut stream, 503, b"busy\n", false);
            continue;
        }
        if stream.set_timeouts(http::IO_TIMEOUT, http::IO_TIMEOUT).is_err() {
            continue;
        }
        #[cfg(target_os = "linux")]
        if let Some(reactor) = &server.reactor {
            let open = server.stats.open.fetch_add(1, Ordering::SeqCst) + 1;
            server.stats.peak.fetch_max(open, Ordering::SeqCst);
            if let Err(mut rejected) = reactor.register(stream) {
                server.stats.open.fetch_sub(1, Ordering::SeqCst);
                server.stats.connections_refused.fetch_add(1, Ordering::Relaxed);
                let _ = http::respond(&mut rejected, 503, b"busy\n", false);
            }
            continue;
        }
        let open = server.stats.open.fetch_add(1, Ordering::SeqCst) + 1;
        server.stats.peak.fetch_max(open, Ordering::SeqCst);
        server.work_queue.push(0, ConnState::new(stream));
    }
}
