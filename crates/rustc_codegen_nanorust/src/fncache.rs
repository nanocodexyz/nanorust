use nanorust_backend::{BackendError, CodeTarget, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_fncache::{
    CHUNK_FUNCTIONS, FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, SALT_BYTES, Stats, StreamDigest, decode, encode,
    encode_fnids, link_id,
};
use nanorust_ir::{Callee, DataId, DataInit, FuncId, InlineHint, InstData, Linkage, Module, SymbolRef, Visibility};
use rustc_data_structures::fx::FxHashMap;
use std::collections::{BTreeMap, VecDeque};
use std::ffi::c_void;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};
use std::time::{Duration, Instant};

pub const ENV_ROOT: &str = "NANORUST_FNCACHE";
pub const ENV_SALT: &str = "NANORUST_FNCACHE_SALT";
pub const ENV_STATS: &str = "NANORUST_FNCACHE_STATS";
pub const ENV_MISSES: &str = "NANORUST_FNCACHE_MISSES";
pub const ENV_FNIDS: &str = "NANORUST_FNIDS";
pub const BACKEND_FLAG: &str = "-Zcodegen-backend=";
pub const BACKEND_NAME_PREFIX: &str = "nanorust_";
pub const NULL_ROOT: &str = "null";
pub const USED_STAMP: &str = "used";
pub const SALT_DIRECTORY_BYTES: usize = 8;
const WRITER_THREADS: usize = 2;
const SHARD_COUNT: usize = 64;
const REFRESH_INTERVAL: Duration = Duration::from_millis(25);
const IDX_MAGIC: u32 = u32::from_le_bytes(*b"NRFI");
const IDX_ENTRY_BYTES: usize = 32;
const PROT_READ: i32 = 1;
const MAP_PRIVATE: i32 = 2;
const MAP_FAILED: *mut c_void = !0usize as *mut c_void;
const LOCK_EX: i32 = 2;
const LOCK_UN: i32 = 8;
#[cfg(target_os = "linux")]
const CLOCK_THREAD_CPUTIME_ID: i32 = 3;
#[cfg(target_os = "macos")]
const CLOCK_THREAD_CPUTIME_ID: i32 = 16;

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanos: i64,
}

unsafe extern "C" {
    fn clock_gettime(clock: i32, time: *mut Timespec) -> i32;
    fn mmap(address: *mut c_void, length: usize, protection: i32, flags: i32, descriptor: i32, offset: i64) -> *mut c_void;
    fn munmap(address: *mut c_void, length: usize) -> i32;
    fn flock(fd: i32, operation: i32) -> i32;
}

fn thread_cpu_nanos() -> u64 {
    let mut time = Timespec { seconds: 0, nanos: 0 };
    let status = unsafe { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &mut time) };
    if status != 0 {
        return 0;
    }
    (time.seconds as u64) * 1_000_000_000 + time.nanos as u64
}

fn bucket_of(key: Key) -> usize {
    (key.0[0] >> 58) as usize
}

fn shard_path(root: &Path, bucket: usize) -> PathBuf {
    root.join(format!("p{bucket:02x}.nrp"))
}

fn index_path(root: &Path, bucket: usize) -> PathBuf {
    root.join(format!("p{bucket:02x}.idx"))
}

struct MmapRegion {
    ptr: *const u8,
    len: usize,
}

unsafe impl Send for MmapRegion {}
unsafe impl Sync for MmapRegion {}

impl MmapRegion {
    fn open(path: &Path) -> Option<MmapRegion> {
        let file = fs::File::open(path).ok()?;
        let len = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if len == 0 {
            return None;
        }
        let ptr = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
        if ptr == MAP_FAILED || ptr.is_null() {
            return None;
        }
        Some(MmapRegion {
            ptr: ptr as *const u8,
            len,
        })
    }

    fn as_slice(&self) -> &[u8] {
        if self.len == 0 {
            &[]
        } else {
            unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
        }
    }
}

impl Drop for MmapRegion {
    fn drop(&mut self) {
        if self.len > 0 && !self.ptr.is_null() {
            unsafe {
                munmap(self.ptr as *mut c_void, self.len);
            }
        }
    }
}

#[derive(Default)]
struct BucketState {
    idx_loaded: bool,
    idx_len: u64,
    last_refresh: Option<Instant>,
    mapped: Option<MmapRegion>,
    disk: FxHashMap<Key, (u64, usize)>,
    mem: FxHashMap<Key, Arc<[u8]>>,
}

fn load_index_tail(path: &Path, from_off: u64, disk: &mut FxHashMap<Key, (u64, usize)>) -> u64 {
    let Ok(mut file) = fs::File::open(path) else {
        return from_off;
    };
    let Ok(meta) = file.metadata() else {
        return from_off;
    };
    let file_len = meta.len();
    if file_len <= from_off {
        return from_off;
    }
    let avail = (file_len - from_off) as usize;
    let full_bytes = (avail / IDX_ENTRY_BYTES) * IDX_ENTRY_BYTES;
    if full_bytes == 0 {
        return from_off;
    }
    if from_off > 0 && file.seek(SeekFrom::Start(from_off)).is_err() {
        return from_off;
    }
    let mut raw = vec![0u8; full_bytes];
    if file.read_exact(&mut raw).is_err() {
        return from_off;
    }
    let count = raw.len() / IDX_ENTRY_BYTES;
    disk.reserve(count);
    let mut parsed = 0usize;
    for chunk in raw.as_chunks::<IDX_ENTRY_BYTES>().0 {
        let magic = u32::from_le_bytes(chunk[0..4].try_into().expect("four bytes"));
        if magic != IDX_MAGIC {
            break;
        }
        let len = u32::from_le_bytes(chunk[4..8].try_into().expect("four bytes")) as usize;
        let off = u64::from_le_bytes(chunk[8..16].try_into().expect("eight bytes"));
        let key_bytes: [u8; 16] = chunk[16..32].try_into().expect("sixteen bytes");
        disk.entry(Key::from_bytes(key_bytes)).or_insert((off, len));
        parsed += 1;
    }
    from_off + (parsed * IDX_ENTRY_BYTES) as u64
}

fn append_bucket(root: &Path, disk_present: &[AtomicBool; SHARD_COUNT], bucket: usize, items: &[(Key, Arc<[u8]>)]) {
    if items.is_empty() {
        return;
    }
    let total_data: usize = items.iter().map(|(_, bytes)| bytes.len()).sum();
    let path = shard_path(root, bucket);
    let Ok(mut data_file) = fs::OpenOptions::new().create(true).append(true).open(&path) else {
        return;
    };
    let fd = data_file.as_raw_fd();
    let locked = loop {
        if unsafe { flock(fd, LOCK_EX) } == 0 {
            break true;
        }
        if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            break false;
        }
    };
    if !locked {
        return;
    }
    let ok = (|| -> std::io::Result<()> {
        let base_off = data_file.seek(SeekFrom::End(0))?;
        let mut data_buf = Vec::with_capacity(total_data);
        let mut idx_buf = Vec::with_capacity(items.len() * IDX_ENTRY_BYTES);
        for (key, bytes) in items {
            let Ok(len) = u32::try_from(bytes.len()) else {
                continue;
            };
            let off = base_off + data_buf.len() as u64;
            data_buf.extend_from_slice(bytes);
            idx_buf.extend_from_slice(&IDX_MAGIC.to_le_bytes());
            idx_buf.extend_from_slice(&len.to_le_bytes());
            idx_buf.extend_from_slice(&off.to_le_bytes());
            idx_buf.extend_from_slice(&key.to_bytes());
        }
        if data_buf.is_empty() {
            return Ok(());
        }
        data_file.write_all(&data_buf)?;
        let mut idx_file = fs::OpenOptions::new().create(true).append(true).open(index_path(root, bucket))?;
        idx_file.write_all(&idx_buf)?;
        Ok(())
    })()
    .is_ok();
    let _ = unsafe { flock(fd, LOCK_UN) };
    if ok {
        disk_present[bucket].store(true, Ordering::Release);
    }
}

type PutEntry = (usize, Key, Arc<[u8]>);
type BucketItems = Vec<(Key, Arc<[u8]>)>;
type GeneratedPart = (Vec<(usize, Result<CompiledFunction, BackendError>)>, Stats);

struct WriterState {
    queue: VecDeque<Vec<PutEntry>>,
    active: usize,
}

struct AsyncWriter {
    state: Mutex<WriterState>,
    has_work: Condvar,
    drained: Condvar,
}

impl AsyncWriter {
    fn start(root: PathBuf, disk_present: Arc<[AtomicBool; SHARD_COUNT]>) -> Arc<Self> {
        let writer = Arc::new(Self {
            state: Mutex::new(WriterState {
                queue: VecDeque::new(),
                active: 0,
            }),
            has_work: Condvar::new(),
            drained: Condvar::new(),
        });
        for _ in 0..WRITER_THREADS {
            let w = Arc::clone(&writer);
            let r = root.clone();
            let p = Arc::clone(&disk_present);
            let _ = std::thread::Builder::new().name("nanorust-fncache".to_string()).spawn(move || {
                let mut by_bucket: [BucketItems; SHARD_COUNT] = std::array::from_fn(|_| Vec::new());
                let mut touched: Vec<usize> = Vec::with_capacity(SHARD_COUNT);
                loop {
                    let batches: Vec<Vec<PutEntry>> = {
                        let mut guard = w.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                        while guard.queue.is_empty() {
                            guard = w.has_work.wait(guard).unwrap_or_else(std::sync::PoisonError::into_inner);
                        }
                        guard.active += 1;
                        let take = guard.queue.len().min(16);
                        guard.queue.drain(..take).collect()
                    };
                    touched.clear();
                    for batch in batches {
                        for (bucket, key, bytes) in batch {
                            if by_bucket[bucket].is_empty() {
                                touched.push(bucket);
                            }
                            by_bucket[bucket].push((key, bytes));
                        }
                    }
                    for &bucket in &touched {
                        append_bucket(&r, &p, bucket, &by_bucket[bucket]);
                        by_bucket[bucket].clear();
                    }
                    let mut guard = w.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    guard.active -= 1;
                    if guard.queue.is_empty() && guard.active == 0 {
                        w.drained.notify_all();
                    }
                }
            });
        }
        writer
    }

    fn enqueue_batch(&self, batch: Vec<PutEntry>) {
        if batch.is_empty() {
            return;
        }
        let mut guard = self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        guard.queue.push_back(batch);
        self.has_work.notify_one();
    }

    fn flush(&self) {
        let mut guard = self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        while !guard.queue.is_empty() || guard.active > 0 {
            guard = self.drained.wait(guard).unwrap_or_else(std::sync::PoisonError::into_inner);
        }
    }
}

pub struct DirStore {
    root: PathBuf,
    null: bool,
    stats_enabled: bool,
    misses: Option<PathBuf>,
    disk_present: Arc<[AtomicBool; SHARD_COUNT]>,
    shards: Arc<[RwLock<BucketState>; SHARD_COUNT]>,
    writer: Option<Arc<AsyncWriter>>,
    get_nanos: AtomicU64,
    put_nanos: AtomicU64,
}

impl DirStore {
    pub(crate) fn get_with<R>(&self, key: Key, mut f: impl FnMut(&[u8]) -> R) -> Option<R> {
        if self.null {
            return None;
        }
        let clock = self.stats_enabled.then(Instant::now);
        let bucket = bucket_of(key);
        let mut needs_write = false;
        let result = {
            let guard = self.shards[bucket].read().unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(bytes) = guard.mem.get(&key) {
                Some(f(bytes))
            } else if guard.idx_loaded {
                if let Some(&(off, len)) = guard.disk.get(&key) {
                    let end = (off as usize).saturating_add(len);
                    if let Some(mapped) = &guard.mapped
                        && end <= mapped.len
                    {
                        Some(f(&mapped.as_slice()[off as usize..end]))
                    } else {
                        needs_write = true;
                        None
                    }
                } else {
                    needs_write = guard.last_refresh.is_none_or(|t| t.elapsed() >= REFRESH_INTERVAL);
                    None
                }
            } else {
                needs_write =
                    self.disk_present[bucket].load(Ordering::Acquire) || guard.last_refresh.is_none_or(|t| t.elapsed() >= REFRESH_INTERVAL);
                None
            }
        };
        let result = if result.is_some() || !needs_write {
            result
        } else {
            let mut guard = self.shards[bucket].write().unwrap_or_else(std::sync::PoisonError::into_inner);
            let due = !guard.idx_loaded || guard.last_refresh.is_none_or(|t| t.elapsed() >= REFRESH_INTERVAL);
            if due {
                let from_off = guard.idx_len;
                let new_len = load_index_tail(&index_path(&self.root, bucket), from_off, &mut guard.disk);
                guard.idx_len = new_len;
                guard.idx_loaded = true;
                guard.last_refresh = Some(Instant::now());
                if new_len > 0 {
                    self.disk_present[bucket].store(true, Ordering::Release);
                }
            }
            if let Some(bytes) = guard.mem.get(&key) {
                Some(f(bytes))
            } else if let Some(&(off, len)) = guard.disk.get(&key) {
                let end = (off as usize).saturating_add(len);
                let need_map = guard.mapped.as_ref().is_none_or(|mapped| end > mapped.len);
                if need_map {
                    guard.mapped = MmapRegion::open(&shard_path(&self.root, bucket));
                }
                guard
                    .mapped
                    .as_ref()
                    .filter(|mapped| end <= mapped.len)
                    .map(|mapped| f(&mapped.as_slice()[off as usize..end]))
            } else {
                None
            }
        };
        if let Some(clock) = clock {
            self.get_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
        result
    }

    fn record_compiled(&self, key: Key, bytes: &[u8]) -> Option<(usize, Key, Arc<[u8]>)> {
        if self.null {
            return None;
        }
        let bucket = bucket_of(key);
        let mut guard = self.shards[bucket].write().unwrap_or_else(std::sync::PoisonError::into_inner);
        if guard.mem.contains_key(&key) || guard.disk.contains_key(&key) {
            return None;
        }
        let shared: Arc<[u8]> = Arc::from(bytes);
        guard.mem.insert(key, Arc::clone(&shared));
        Some((bucket, key, shared))
    }

    fn record_compiled_batch(&self, entries: Vec<(Key, Arc<[u8]>)>) -> Vec<PutEntry> {
        if self.null || entries.is_empty() {
            return Vec::new();
        }
        let mut by_bucket: [Vec<(Key, Arc<[u8]>)>; SHARD_COUNT] = std::array::from_fn(|_| Vec::new());
        for (key, shared) in entries {
            by_bucket[bucket_of(key)].push((key, shared));
        }
        let mut out = Vec::new();
        for (bucket, items) in by_bucket.into_iter().enumerate() {
            if items.is_empty() {
                continue;
            }
            let mut guard = self.shards[bucket].write().unwrap_or_else(std::sync::PoisonError::into_inner);
            for (key, shared) in items {
                if !guard.mem.contains_key(&key) && !guard.disk.contains_key(&key) {
                    guard.mem.insert(key, Arc::clone(&shared));
                    out.push((bucket, key, shared));
                }
            }
        }
        out
    }
}

impl DirStore {
    pub(crate) fn is_null(&self) -> bool {
        self.null
    }

    pub(crate) fn has_disk_entries(&self) -> bool {
        !self.null && self.disk_present.iter().any(|b| b.load(Ordering::Relaxed))
    }

    pub(crate) fn put_batch(&self, entries: &[(Key, Vec<u8>)]) {
        if self.null || entries.is_empty() {
            return;
        }
        let clock = self.stats_enabled.then(Instant::now);
        let raw: Vec<(Key, Arc<[u8]>)> = entries.iter().map(|(key, bytes)| (*key, Arc::from(bytes.as_slice()))).collect();
        let pending = self.record_compiled_batch(raw);
        if !pending.is_empty() {
            if let Some(writer) = &self.writer {
                writer.enqueue_batch(pending);
            } else {
                let mut by_bucket: BTreeMap<usize, BucketItems> = BTreeMap::new();
                for (bucket, key, bytes) in pending {
                    by_bucket.entry(bucket).or_default().push((key, bytes));
                }
                for (bucket, items) in by_bucket {
                    append_bucket(&self.root, &self.disk_present, bucket, &items);
                }
            }
        }
        if let Some(clock) = clock {
            self.put_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
    }
}

impl RecordStore for DirStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        out.clear();
        self.get_with(key, |bytes| out.extend_from_slice(bytes)).is_some()
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        if self.null {
            return;
        }
        let clock = self.stats_enabled.then(Instant::now);
        if let Some(entry) = self.record_compiled(key, bytes) {
            if let Some(writer) = &self.writer {
                writer.enqueue_batch(vec![entry]);
            } else {
                append_bucket(&self.root, &self.disk_present, entry.0, &[(entry.1, entry.2)]);
            }
        }
        if let Some(clock) = clock {
            self.put_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
    }

    fn missed(&self, key: Key, symbol: &str) {
        let Some(path) = &self.misses else {
            return;
        };
        if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(path) {
            let _ = file.write_all(format!("{} {symbol}\n", key.hex()).as_bytes());
        }
    }
}

fn salt_from_hex(hex: &str) -> Option<[u8; SALT_BYTES]> {
    let hex = hex.trim();
    if hex.is_empty() || hex.len() > SALT_BYTES * 2 || hex.len() % 2 != 0 {
        return None;
    }
    let mut salt = [0u8; SALT_BYTES];
    for (index, pair) in hex.as_bytes().chunks(2).enumerate() {
        let text = std::str::from_utf8(pair).ok()?;
        salt[index] = u8::from_str_radix(text, 16).ok()?;
    }
    Some(salt)
}

fn salt_from_backend() -> Option<[u8; SALT_BYTES]> {
    let mut args = std::env::args();
    let mut backend = None;
    while let Some(arg) = args.next() {
        if let Some(path) = arg.strip_prefix(BACKEND_FLAG) {
            backend = Some(path.to_string());
            break;
        }
        if arg == "-Z"
            && let Some(next) = args.next()
            && let Some(path) = next.strip_prefix("codegen-backend=")
        {
            backend = Some(path.to_string());
            break;
        }
    }
    let backend = backend?;
    let metadata = fs::metadata(&backend).ok();
    if metadata.is_none() && !backend.starts_with(BACKEND_NAME_PREFIX) {
        return None;
    }
    let mut salt = [0u8; SALT_BYTES];
    let mut lanes = [0u64; SALT_BYTES / 8];
    for (lane, value) in lanes.iter_mut().enumerate() {
        let mut hasher = DefaultHasher::new();
        hasher.write_usize(lane);
        hasher.write(backend.as_bytes());
        if let Some(metadata) = &metadata {
            hasher.write_u64(metadata.len());
            hasher.write_i64(metadata.mtime());
            hasher.write_i64(metadata.mtime_nsec());
            hasher.write_u64(metadata.ino());
        }
        *value = hasher.finish();
    }
    for (chunk, lane) in salt.chunks_mut(8).zip(lanes) {
        chunk.copy_from_slice(&lane.to_le_bytes());
    }
    Some(salt)
}

struct Config {
    root: PathBuf,
    null: bool,
    salt: [u8; SALT_BYTES],
    identities: bool,
    stats_path: Option<PathBuf>,
    misses_path: Option<PathBuf>,
    disk_present: Arc<[AtomicBool; SHARD_COUNT]>,
    shards: Arc<[RwLock<BucketState>; SHARD_COUNT]>,
    writer: Option<Arc<AsyncWriter>>,
}

static CONFIG: OnceLock<Option<Config>> = OnceLock::new();

fn configure() -> Option<Config> {
    let root = std::env::var_os(ENV_ROOT).filter(|value| !value.is_empty() && value != "0")?;
    let mut salt = match std::env::var(ENV_SALT) {
        Ok(hex) => salt_from_hex(&hex)?,
        Err(_) => salt_from_backend()?,
    };
    if sync_tier() {
        salt[0] ^= 0xa5;
    }
    let null = root == NULL_ROOT;
    let mut directory = PathBuf::from(root);
    let disk_present = Arc::new(std::array::from_fn(|_| AtomicBool::new(false)));
    let shards = Arc::new(std::array::from_fn(|_| RwLock::new(BucketState::default())));
    let writer = if !null {
        let prefix: String = salt[..SALT_DIRECTORY_BYTES].iter().map(|byte| format!("{byte:02x}")).collect();
        directory.push(prefix);
        fs::create_dir_all(&directory).ok()?;
        fs::File::create(directory.join(USED_STAMP)).ok()?;
        if let Ok(entries) = fs::read_dir(&directory) {
            for entry in entries.flatten() {
                if let Some(name) = entry.file_name().to_str()
                    && name.len() == 7
                    && name.starts_with('p')
                    && name.ends_with(".idx")
                    && let Ok(bucket) = u8::from_str_radix(&name[1..3], 16)
                    && usize::from(bucket) < SHARD_COUNT
                {
                    disk_present[bucket as usize].store(true, Ordering::Relaxed);
                }
            }
        }
        Some(AsyncWriter::start(directory.clone(), Arc::clone(&disk_present)))
    } else {
        None
    };
    let stats_path = std::env::var_os(ENV_STATS).filter(|value| !value.is_empty()).map(PathBuf::from);
    let misses_path = std::env::var_os(ENV_MISSES).filter(|value| !value.is_empty()).map(PathBuf::from);
    Some(Config {
        root: directory,
        null,
        salt,
        identities: std::env::var(ENV_FNIDS).is_ok_and(|value| value == "1"),
        stats_path,
        misses_path,
        disk_present,
        shards,
        writer,
    })
}

pub fn flush() {
    if let Some(Some(config)) = CONFIG.get()
        && let Some(writer) = &config.writer
    {
        writer.flush();
    }
}

pub fn root() -> Option<PathBuf> {
    CONFIG
        .get_or_init(configure)
        .as_ref()
        .filter(|config| !config.null)
        .map(|config| config.root.clone())
}

pub fn identities() -> bool {
    CONFIG.get_or_init(configure).as_ref().is_some_and(|config| config.identities)
}

static FULL_TIER: OnceLock<bool> = OnceLock::new();

fn sync_tier() -> bool {
    *FULL_TIER.get_or_init(|| {
        let full = std::env::var("NANORUST_TIER").is_ok_and(|tier| tier == "full");
        nanorust_backend::set_full_tier(full);
        full
    })
}

pub(crate) fn open_mono_store() -> Option<(DirStore, [u8; SALT_BYTES])> {
    let _ = sync_tier();
    let config = CONFIG.get_or_init(configure).as_ref()?;
    if config.null || config.misses_path.is_some() {
        return None;
    }
    let (store, salt) = open()?;
    Some((store, salt))
}

pub fn open() -> Option<(DirStore, [u8; SALT_BYTES])> {
    let _ = sync_tier();
    let config = CONFIG.get_or_init(configure).as_ref()?;
    let store = DirStore {
        root: config.root.clone(),
        null: config.null,
        stats_enabled: config.stats_path.is_some(),
        misses: config.misses_path.clone(),
        disk_present: Arc::clone(&config.disk_present),
        shards: Arc::clone(&config.shards),
        writer: config.writer.clone(),
        get_nanos: AtomicU64::new(0),
        put_nanos: AtomicU64::new(0),
    };
    Some((store, config.salt))
}

fn note(path: &Path, name: &str, stats: Stats, store: &DirStore, nanos: u128, cpu_nanos: u64) {
    let line = format!(
        "fncache cgu={name} functions={} hits={} misses={} rejected={} unencodable={} ns={nanos} cpu_ns={cpu_nanos} get_ns={} put_ns={}\n",
        stats.functions,
        stats.hits,
        stats.misses,
        stats.rejected,
        stats.unencodable,
        store.get_nanos.load(Ordering::Relaxed),
        store.put_nanos.load(Ordering::Relaxed)
    );
    if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(line.as_bytes());
    }
}

fn check_code(symbol: &str, code: &CompiledFunction) -> Result<(), BackendError> {
    if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(BackendError::BadCode {
            symbol: symbol.to_string(),
            what: format!("alignment {}", code.align),
        });
    }
    for reloc in &code.relocs {
        if reloc.offset >= code.code.len() as u64 {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("relocation at {}", reloc.offset),
            });
        }
    }
    Ok(())
}

pub struct CompileOptions {
    pub target: Target,
    pub opt: OptLevel,
    pub verify: bool,
    pub threads: usize,
}

#[allow(clippy::too_many_arguments)]
pub fn compile_owned_with_mono(
    store: &DirStore,
    salt: [u8; SALT_BYTES],
    name: &str,
    module: &mut Module,
    precompiled: &BTreeMap<String, Precompiled>,
    func_aligns: &BTreeMap<String, u32>,
    mono_hits: Vec<crate::monoprelower::MonoHit>,
    mono_misses: Vec<(FuncId, Key)>,
    local_crate_suffix: Option<&str>,
    options: CompileOptions,
) -> Result<Vec<u8>, BackendError> {
    let CompileOptions {
        target,
        opt,
        verify,
        threads,
    } = options;
    let timing_on = store.stats_enabled;
    let clock = timing_on.then(Instant::now);
    let cpu = if timing_on { thread_cpu_nanos() } else { 0 };
    let context = KeyContext { target, opt, salt };
    let mut stats = Stats::default();
    let mut preopt_pending: Vec<Option<(Key, Vec<SymbolRef>, bool)>> = Vec::new();
    let mut preopt_hits: Vec<crate::monoprelower::MonoHit> = Vec::new();
    if opt.is_optimized() {
        let pre_pinned = prepare_prelowered_hits_for_opt(module, &mono_hits);
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
            pin_locals(module, &pre_pinned);
            nanorust_backend::optimize_module_unchecked(module, opt, threads, &mut || {});
            restore_pinned_locals(module, &pre_pinned);
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        } else {
            let plan = preopt_prepare(store, salt, target, opt, module, &pre_pinned, threads);
            preopt_hits = plan.hits;
            let pinned = plan.pinned_locals;
            if !plan.pending.is_empty() && !store.null {
                preopt_pending.resize_with(module.funcs.len(), || None);
                for item in plan.pending {
                    if item.func < preopt_pending.len() {
                        preopt_pending[item.func] = Some((item.key, item.refs, item.mono_eligible));
                    }
                }
            }
            pin_locals(module, &pre_pinned);
            if module.funcs.iter().any(|function| function.body.is_some()) {
                nanorust_backend::optimize_module_unchecked(module, opt, threads, &mut || {});
            }
            restore_pinned_locals(module, &pinned);
            restore_pinned_locals(module, &pre_pinned);
        }
    } else if verify {
        nanorust_ir::verify_decls(module).map_err(BackendError::Verify)?;
    }
    let with_ids = identities();
    let count = module.funcs.len();
    let mut pre_hit: Vec<Option<crate::monoprelower::MonoHit>> = if mono_hits.is_empty() && preopt_hits.is_empty() {
        Vec::new()
    } else {
        let mut map: Vec<Option<crate::monoprelower::MonoHit>> = (0..count).map(|_| None).collect();
        for hit in mono_hits {
            let idx = hit.func.index();
            if idx < count {
                map[idx] = Some(hit);
            }
        }
        for hit in preopt_hits {
            let idx = hit.func.index();
            if idx < count && map[idx].is_none() {
                map[idx] = Some(hit);
            }
        }
        map
    };
    let miss_keys: Vec<Option<Key>> = if mono_misses.is_empty() || store.null {
        Vec::new()
    } else {
        let mut map = vec![None; count];
        for (id, key) in mono_misses {
            if id.index() < count {
                map[id.index()] = Some(key);
            }
        }
        map
    };
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(count);
    let mut ids: Vec<FnId> = Vec::new();
    if threads <= 1 {
        let mut generator = nanorust_backend::code_generator(target);
        let mut keyer = Keyer::new();
        let mut record = Vec::new();
        let mut scratch = Vec::new();
        let mut mono_scratch = crate::monoprelower::MonoEncodeScratch::default();
        let mut pending_puts: Vec<(usize, Key, Arc<[u8]>)> = Vec::new();
        let mut recorded_mono = false;
        for (index, function) in module.funcs.iter().enumerate() {
            if let Some(hit) = pre_hit.get_mut(index).and_then(Option::take) {
                check_code(&function.name, &hit.code)?;
                if with_ids {
                    ids.push(FnId {
                        func: FuncId::new(index),
                        code: hit.code_key,
                        link: hit.link_key,
                    });
                }
                stats.functions += 1;
                stats.hits += 1;
                compiled.push(Some(hit.code));
                continue;
            }
            if function.body.is_none() {
                compiled.push(None);
                continue;
            }
            stats.functions += 1;
            let func = FuncId::new(index);
            let key = keyer.key(module, func, &context);
            let pentry = preopt_pending.get(index).and_then(Option::as_ref);
            let allow_mono = !opt.is_optimized() || pentry.is_some_and(|(_, _, eligible)| *eligible);
            let mkey = if allow_mono {
                miss_keys.get(index).copied().flatten()
            } else {
                None
            };
            if with_ids {
                ids.push(FnId {
                    func: FuncId::new(index),
                    code: key,
                    link: link_id(module, key, keyer.refs(), &mut scratch),
                });
            }
            if let Some(decoded) = store.get_with(key, |bytes| decode(key, bytes, keyer.refs())) {
                match decoded {
                    Ok(code) => {
                        check_code(&function.name, &code)?;
                        if let Some((pkey, prefs, _)) = pentry
                            && !store.null
                            && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                            && let Some(entry) = store.record_compiled(*pkey, &record)
                        {
                            pending_puts.push(entry);
                        }
                        if let Some(mkey) = mkey
                            && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                module,
                                precompiled,
                                local_crate_suffix,
                                func,
                                mkey,
                                key,
                                crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                &code,
                                &mut mono_scratch,
                            )
                            && let Some(entry) = store.record_compiled(mkey, &bytes)
                        {
                            recorded_mono = true;
                            pending_puts.push(entry);
                        }

                        stats.hits += 1;
                        compiled.push(Some(code));
                        continue;
                    }
                    Err(_) => {
                        stats.rejected += 1;
                    }
                }
            }
            stats.misses += 1;
            store.missed(key, &function.name);
            if verify && !opt.is_optimized() {
                nanorust_ir::verify_function(module, func).map_err(BackendError::Verify)?;
            }
            let code = generator.compile_function(module, func, opt)?;
            check_code(&function.name, &code)?;
            if !store.null {
                if encode(key, &code, |target| keyer.ref_index(target), &mut record) {
                    if let Some(entry) = store.record_compiled(key, &record) {
                        pending_puts.push(entry);
                    }
                } else {
                    stats.unencodable += 1;
                }
                if let Some((pkey, prefs, _)) = pentry
                    && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                    && let Some(entry) = store.record_compiled(*pkey, &record)
                {
                    pending_puts.push(entry);
                }
                if let Some(mkey) = mkey
                    && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                        module,
                        precompiled,
                        local_crate_suffix,
                        func,
                        mkey,
                        key,
                        crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                        &code,
                        &mut mono_scratch,
                    )
                    && let Some(entry) = store.record_compiled(mkey, &bytes)
                {
                    recorded_mono = true;
                    pending_puts.push(entry);
                }
            }
            compiled.push(Some(code));
        }
        if recorded_mono {
            crate::monoprelower::mark_store_populated();
        }
        if let Some(writer) = &store.writer {
            writer.enqueue_batch(pending_puts);
        }
    } else {
        let mut work: Vec<(usize, u32)> = Vec::with_capacity(count);
        for (index, function) in module.funcs.iter().enumerate() {
            if pre_hit.get(index).is_some_and(Option::is_some) {
                continue;
            }
            if let Some(body) = &function.body {
                work.push((index, (body.insts.len() + body.blocks.len()).max(1) as u32));
            }
        }
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = work.partition_point(|&(_, w)| w >= 64);
        let worker_count = threads.min(work.len().max(1));
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = work.as_slice();
        let mut parts = Vec::new();
        let shared_module: &Module = module;
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut generator = nanorust_backend::code_generator(target);
                        let mut keyer = Keyer::new();
                        let mut record = Vec::new();
                        let mut scratch = Vec::new();
                        let mut mono_scratch = crate::monoprelower::MonoEncodeScratch::default();
                        let mut local_stats = Stats::default();
                        let mut pending_puts: Vec<PutEntry> = Vec::new();
                        let mut recorded_mono = false;
                        let mut done: Vec<(usize, Result<CompiledFunction, BackendError>, Option<FnId>)> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, CHUNK_FUNCTIONS);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(index, _) in &work_slice[start..stop] {
                                let function = &shared_module.funcs[FuncId::new(index)];
                                local_stats.functions += 1;
                                let func = FuncId::new(index);
                                let key = keyer.key(shared_module, func, &context);
                                let pentry = preopt_pending.get(index).and_then(Option::as_ref);
                                let allow_mono = !opt.is_optimized() || pentry.is_some_and(|(_, _, eligible)| *eligible);
                                let mkey = if allow_mono {
                                    miss_keys.get(index).copied().flatten()
                                } else {
                                    None
                                };
                                let fnid = with_ids.then(|| FnId {
                                    func: FuncId::new(index),
                                    code: key,
                                    link: link_id(shared_module, key, keyer.refs(), &mut scratch),
                                });
                                if let Some(decoded) = store.get_with(key, |bytes| decode(key, bytes, keyer.refs())) {
                                    match decoded {
                                        Ok(code) => {
                                            if let Err(err) = check_code(&function.name, &code) {
                                                done.push((index, Err(err), fnid));
                                                continue;
                                            }
                                            if let Some((pkey, prefs, _)) = pentry
                                                && !store.null
                                                && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                                                && let Some(entry) = store.record_compiled(*pkey, &record)
                                            {
                                                pending_puts.push(entry);
                                            }
                                            if let Some(mkey) = mkey
                                                && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                                    shared_module,
                                                    precompiled,
                                                    local_crate_suffix,
                                                    func,
                                                    mkey,
                                                    key,
                                                    crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                                    &code,
                                                    &mut mono_scratch,
                                                )
                                                && let Some(entry) = store.record_compiled(mkey, &bytes)
                                            {
                                                recorded_mono = true;
                                                pending_puts.push(entry);
                                            }

                                            local_stats.hits += 1;
                                            done.push((index, Ok(code), fnid));
                                            continue;
                                        }
                                        Err(_) => {
                                            local_stats.rejected += 1;
                                        }
                                    }
                                }
                                local_stats.misses += 1;
                                store.missed(key, &function.name);
                                if verify
                                    && !opt.is_optimized()
                                    && let Err(err) = nanorust_ir::verify_function(shared_module, func)
                                {
                                    done.push((index, Err(BackendError::Verify(err)), fnid));
                                    continue;
                                }
                                match generator.compile_function(shared_module, func, opt) {
                                    Ok(code) => {
                                        if let Err(err) = check_code(&function.name, &code) {
                                            done.push((index, Err(err), fnid));
                                            continue;
                                        }
                                        if !store.null {
                                            if encode(key, &code, |target| keyer.ref_index(target), &mut record) {
                                                if let Some(entry) = store.record_compiled(key, &record) {
                                                    pending_puts.push(entry);
                                                }
                                            } else {
                                                local_stats.unencodable += 1;
                                            }
                                            if let Some((pkey, prefs, _)) = pentry
                                                && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                                                && let Some(entry) = store.record_compiled(*pkey, &record)
                                            {
                                                pending_puts.push(entry);
                                            }
                                            if let Some(mkey) = mkey
                                                && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                                    shared_module,
                                                    precompiled,
                                                    local_crate_suffix,
                                                    func,
                                                    mkey,
                                                    key,
                                                    crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                                    &code,
                                                    &mut mono_scratch,
                                                )
                                                && let Some(entry) = store.record_compiled(mkey, &bytes)
                                            {
                                                recorded_mono = true;
                                                pending_puts.push(entry);
                                            }
                                        }
                                        done.push((index, Ok(code), fnid));
                                    }
                                    Err(err) => done.push((index, Err(err), fnid)),
                                }
                            }
                            if pending_puts.len() >= 16
                                && let Some(writer) = &store.writer
                            {
                                writer.enqueue_batch(std::mem::take(&mut pending_puts));
                            }
                        }
                        if recorded_mono {
                            crate::monoprelower::mark_store_populated();
                        }
                        if let Some(writer) = &store.writer {
                            writer.enqueue_batch(pending_puts);
                        }
                        (done, local_stats)
                    })
                })
                .collect();
            for worker in workers {
                parts.push(worker.join().expect("fncache codegen worker panicked"));
            }
        });
        compiled.resize_with(count, || None);
        let mut first_error: Option<(usize, BackendError)> = None;
        for (index, slot) in pre_hit.into_iter().enumerate() {
            if let Some(hit) = slot {
                if let Err(err) = check_code(&module.funcs[FuncId::new(index)].name, &hit.code) {
                    if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                        first_error = Some((index, err));
                    }
                    continue;
                }
                if with_ids {
                    ids.push(FnId {
                        func: FuncId::new(index),
                        code: hit.code_key,
                        link: hit.link_key,
                    });
                }
                stats.functions += 1;
                stats.hits += 1;
                compiled[index] = Some(hit.code);
            }
        }
        for (done, local_stats) in parts {
            stats.functions += local_stats.functions;
            stats.hits += local_stats.hits;
            stats.misses += local_stats.misses;
            stats.rejected += local_stats.rejected;
            stats.unencodable += local_stats.unencodable;
            for (index, result, fnid) in done {
                if let Some(fnid) = fnid {
                    ids.push(fnid);
                }
                match result {
                    Ok(code) => compiled[index] = Some(code),
                    Err(err) => {
                        if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                            first_error = Some((index, err));
                        }
                    }
                }
            }
        }
        if let Some((_, err)) = first_error {
            return Err(err);
        }
        ids.sort_by_key(|id| id.func);
    }
    crate::driver::apply_func_aligns(module, &mut compiled, func_aligns);
    let mut fnid_bytes = Vec::new();
    let mut extra: Vec<(&str, &[u8])> = Vec::with_capacity(2);
    if with_ids && !ids.is_empty() {
        encode_fnids(module, &mut ids, &mut fnid_bytes);
        extra.push((FNID_SECTION, &fnid_bytes));
    }
    extra.extend_from_slice(nanorust_backend::size_marker_extra(target, opt));
    let result = nanorust_backend::write_object_owned_for_opt(module, target, compiled, precompiled, false, opt, &extra);
    if let Some(clock) = clock
        && let Some(Some(config)) = CONFIG.get()
        && let Some(path) = &config.stats_path
    {
        note(
            path,
            name,
            stats,
            store,
            clock.elapsed().as_nanos(),
            thread_cpu_nanos().saturating_sub(cpu),
        );
    }
    result
}

const PREOPT_KEY_DOMAIN: &[u8] = b"nanorust-preopt-v8";
const PREOPT_CALLEES_MAX: usize = 256;
const PREOPT_DATA_MAX: usize = 256;
const PREOPT_DATA_BYTES_MAX: usize = 64 * 1024;

pub struct PreoptPending {
    pub func: usize,
    pub key: Key,
    pub refs: Vec<SymbolRef>,
    pub mono_eligible: bool,
}

pub struct PreoptPlan {
    pub hits: Vec<crate::monoprelower::MonoHit>,
    pub pending: Vec<PreoptPending>,
    pub pinned_locals: Vec<usize>,
    pub candidates: usize,
    pub eligible: usize,
}

pub fn prepare_prelowered_hits_for_opt(module: &mut Module, hits: &[crate::monoprelower::MonoHit]) -> Vec<usize> {
    if hits.is_empty() {
        return Vec::new();
    }
    let count = module.funcs.len();
    let data_count = module.datas.len();
    for hit in hits {
        let idx = hit.func.index();
        if idx < count {
            module.funcs[FuncId::new(idx)].body = None;
        }
    }
    let mut pinned = Vec::new();
    let mut seen = vec![false; count];
    let mut visited_data = vec![false; data_count];
    let mut queue: VecDeque<SymbolRef> = VecDeque::new();
    for hit in hits {
        if let Some(CodeTarget::Symbol(sym)) = hit.code.personality {
            queue.push_back(sym);
        }
        for reloc in &hit.code.relocs {
            if let CodeTarget::Symbol(sym) = reloc.target {
                queue.push_back(sym);
            }
        }
    }
    while let Some(sym) = queue.pop_front() {
        match sym {
            SymbolRef::Func(g) => {
                let gi = g.index();
                if gi < count
                    && !seen[gi]
                    && module.funcs[FuncId::new(gi)].linkage == Linkage::Local
                    && module.funcs[FuncId::new(gi)].body.is_some()
                {
                    seen[gi] = true;
                    pinned.push(gi);
                }
            }
            SymbolRef::Data(d) => {
                let di = d.index();
                if di < data_count && !visited_data[di] {
                    visited_data[di] = true;
                    match &module.datas[DataId::new(di)].init {
                        Some(DataInit::Bytes { relocs, .. }) => {
                            for reloc in relocs {
                                queue.push_back(reloc.target);
                            }
                        }
                        Some(DataInit::Alias(target)) => {
                            queue.push_back(SymbolRef::Data(*target));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    pinned.sort_unstable();
    pinned
}

pub fn pin_locals(module: &mut Module, pinned: &[usize]) {
    for &idx in pinned {
        if idx < module.funcs.len() {
            module.funcs[FuncId::new(idx)].linkage = Linkage::Export;
        }
    }
}

pub fn restore_pinned_locals(module: &mut Module, pinned: &[usize]) {
    for &idx in pinned {
        if idx < module.funcs.len() {
            module.funcs[FuncId::new(idx)].linkage = Linkage::Local;
        }
    }
}

fn preopt_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("NANORUST_PREOPT").map_or(true, |v| v != "0"))
}

fn find_ref_index(refs: &[SymbolRef], target: SymbolRef) -> Option<u32> {
    refs.iter().position(|&item| item == target).map(|idx| idx as u32)
}

fn intern_ref(unique_refs: &mut Vec<SymbolRef>, sym: SymbolRef) -> u32 {
    if let Some(pos) = unique_refs.iter().position(|&item| item == sym) {
        return pos as u32;
    }
    let idx = unique_refs.len() as u32;
    unique_refs.push(sym);
    idx
}

fn linkage_tag(linkage: Linkage) -> u8 {
    match linkage {
        Linkage::Import => 0,
        Linkage::Local => 1,
        Linkage::Export => 2,
        Linkage::Weak => 3,
    }
}

fn visibility_tag(visibility: Visibility) -> u8 {
    match visibility {
        Visibility::Default => 0,
        Visibility::Hidden => 1,
        Visibility::Protected => 2,
    }
}

fn inline_tag(hint: InlineHint) -> u8 {
    match hint {
        InlineHint::None => 0,
        InlineHint::Hint => 1,
        InlineHint::Always => 2,
        InlineHint::Never => 3,
    }
}

fn hash_preopt_symbol_ref(
    module: &Module,
    digest: &mut StreamDigest,
    unique_refs: &mut Vec<SymbolRef>,
    seen_funcs: &mut Vec<FuncId>,
    seen_datas: &mut Vec<DataId>,
    sym: SymbolRef,
    hash_sig: bool,
) -> bool {
    let ridx = intern_ref(unique_refs, sym);
    digest.u32(ridx);
    match sym {
        SymbolRef::Func(g) => {
            let gfn = &module.funcs[g];
            digest.u8(1);
            digest.u8(linkage_tag(gfn.linkage));
            digest.u8(visibility_tag(gfn.visibility));
            digest.u8(u8::from(gfn.cold));
            digest.u8(inline_tag(gfn.inline));
            digest.u8(u8::from(gfn.body.is_some()));
            digest.u8(nanorust_opt::preopt_name_flags(&gfn.name));
            if hash_sig {
                gfn.sig.hash(digest);
            }
            if gfn.body.is_some() && !seen_funcs.contains(&g) {
                if seen_funcs.len() > PREOPT_CALLEES_MAX {
                    return false;
                }
                seen_funcs.push(g);
            }
        }
        SymbolRef::Data(d) => {
            let data = &module.datas[d];
            digest.u8(2);
            digest.u8(linkage_tag(data.linkage));
            digest.u8(visibility_tag(data.visibility));
            digest.u8(u8::from(data.mutable));
            digest.u8(u8::from(data.tls));
            digest.u32(data.align);
            digest.u8(u8::from(data.section.is_some()));
            if !seen_datas.contains(&d) {
                if seen_datas.len() >= PREOPT_DATA_MAX {
                    return false;
                }
                seen_datas.push(d);
            }
        }
    }
    true
}

pub fn preopt_prepare(
    store: &DirStore,
    salt: [u8; SALT_BYTES],
    target: Target,
    opt: OptLevel,
    module: &mut Module,
    pre_pinned: &[usize],
    threads: usize,
) -> PreoptPlan {
    if !opt.is_optimized() || !preopt_enabled() || store.null || module.funcs.is_empty() {
        return PreoptPlan {
            hits: Vec::new(),
            pending: Vec::new(),
            pinned_locals: Vec::new(),
            candidates: 0,
            eligible: 0,
        };
    }
    let count = module.funcs.len();
    let data_count = module.datas.len();
    let mut pre_pinned_flag = vec![false; count];
    for &idx in pre_pinned {
        if idx < count {
            pre_pinned_flag[idx] = true;
        }
    }
    let mut direct_callers = vec![0u32; count];
    let mut address_taken = vec![false; count];
    let mut data_referenced = vec![false; count];
    let mut data_hashes: Vec<Option<Key>> = vec![None; data_count];
    let mut data_loc_offsets: Vec<Option<(usize, usize)>> = vec![None; data_count];
    let mut resume_present = false;
    for (di, data) in module.datas.iter().enumerate() {
        if let Some(DataInit::Bytes { bytes, relocs }) = &data.init {
            if !data.mutable
                && !data.tls
                && bytes.len() <= PREOPT_DATA_BYTES_MAX
                && let Some((hash, loc_offsets)) = Key::hash_data_normalized(module, DataId::new(di))
            {
                data_hashes[di] = Some(hash);
                data_loc_offsets[di] = loc_offsets;
            }
            for r in relocs {
                if let SymbolRef::Func(f) = r.target {
                    let fi = f.index();
                    if fi < count {
                        address_taken[fi] = true;
                        data_referenced[fi] = true;
                    }
                }
            }
        }
    }
    for function in &module.funcs {
        if function.name == "_Unwind_Resume" {
            resume_present = true;
        }
        let Some(body) = &function.body else {
            continue;
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                match body.insts[inst] {
                    InstData::Call {
                        callee: Callee::Direct(callee),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(callee),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(callee),
                        ..
                    } => {
                        direct_callers[callee.index()] = direct_callers[callee.index()].saturating_add(1);
                    }
                    InstData::FuncAddr { func } => {
                        address_taken[func.index()] = true;
                    }
                    _ => {}
                }
            }
        }
    }
    let mut candidates: Vec<usize> = Vec::with_capacity(count);
    for (index, function) in module.funcs.iter().enumerate() {
        let Some(body) = &function.body else {
            continue;
        };
        if body.blocks.is_empty() || function.linkage == Linkage::Import {
            continue;
        }
        if pre_pinned_flag[index] || (function.linkage == Linkage::Local && !(data_referenced[index] && direct_callers[index] == 0)) {
            continue;
        }
        candidates.push(index);
    }
    if candidates.is_empty() {
        return PreoptPlan {
            hits: Vec::new(),
            pending: Vec::new(),
            pinned_locals: Vec::new(),
            candidates: 0,
            eligible: 0,
        };
    }
    let context = KeyContext { target, opt, salt };
    let mut key_work: Vec<(usize, u32)> = Vec::new();
    for (idx, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            key_work.push((idx, (body.insts.len() + body.blocks.len()).max(1) as u32));
        }
    }
    key_work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let key_heavy_end = key_work.partition_point(|&(_, w)| w >= 64);
    let key_workers = threads.clamp(1, 256).min(key_work.len().max(1));
    let mut func_keys: Vec<Option<(Key, Vec<SymbolRef>)>> = (0..count).map(|_| None).collect();
    {
        let shared_module: &Module = module;
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(key_heavy_end);
        let key_work_ref = key_work.as_slice();
        let mut parts: Vec<Vec<(usize, Key, Vec<SymbolRef>)>> = Vec::with_capacity(key_workers);
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..key_workers)
                .map(|_| {
                    scope.spawn(|| {
                        let mut keyer = Keyer::new();
                        let mut out: Vec<(usize, Key, Vec<SymbolRef>)> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < key_heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= key_work_ref.len() {
                                        break;
                                    }
                                    let rem = key_work_ref.len() - cur;
                                    let step = (rem / (key_workers * 2)).clamp(1, CHUNK_FUNCTIONS);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= key_work_ref.len() {
                                        break;
                                    }
                                    (s, (s + step).min(key_work_ref.len()))
                                }
                            };
                            for &(idx, _) in &key_work_ref[start..stop] {
                                let k = keyer.key(shared_module, FuncId::new(idx), &context);
                                out.push((idx, k, keyer.refs().to_vec()));
                            }
                        }
                        out
                    })
                })
                .collect();
            for w in workers {
                parts.push(w.join().expect("preopt keyer worker panicked"));
            }
        });
        for part in parts {
            for (idx, k, refs) in part {
                func_keys[idx] = Some((k, refs));
            }
        }
    }
    let mut cand_work: Vec<(usize, u32)> = candidates
        .iter()
        .map(|&idx| {
            let weight = module.funcs[FuncId::new(idx)]
                .body
                .as_ref()
                .map_or(1, |body| (body.insts.len() + body.blocks.len()).max(1) as u32);
            (idx, weight)
        })
        .collect();
    cand_work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let cand_heavy_end = cand_work.partition_point(|&(_, w)| w >= 64);
    let worker_count = threads.clamp(1, 256).min(cand_work.len());
    let next_heavy = AtomicUsize::new(0);
    let next_light = AtomicUsize::new(cand_heavy_end);
    let shared_module: &Module = module;
    let func_keys_ref: &[Option<(Key, Vec<SymbolRef>)>] = &func_keys;
    let data_hashes_ref: &[Option<Key>] = &data_hashes;
    let data_loc_offsets_ref: &[Option<(usize, usize)>] = &data_loc_offsets;
    let direct_callers_ref: &[u32] = &direct_callers;
    let address_taken_ref: &[bool] = &address_taken;
    let cand_work_ref = cand_work.as_slice();
    let mut hit_parts: Vec<Vec<crate::monoprelower::MonoHit>> = Vec::with_capacity(worker_count);
    let mut pending_parts: Vec<Vec<PreoptPending>> = Vec::with_capacity(worker_count);
    let mut eligible_total = 0usize;
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..worker_count)
            .map(|_| {
                scope.spawn(|| {
                    let mut local_hits: Vec<crate::monoprelower::MonoHit> = Vec::new();
                    let mut local_pending: Vec<PreoptPending> = Vec::new();
                    let mut local_eligible = 0usize;
                    let mut scratch: Vec<u8> = Vec::new();
                    let mut seen_funcs: Vec<FuncId> = Vec::with_capacity(PREOPT_CALLEES_MAX + 1);
                    let mut seen_datas: Vec<DataId> = Vec::with_capacity(PREOPT_DATA_MAX);
                    let mut unique_refs: Vec<SymbolRef> = Vec::with_capacity(32);
                    loop {
                        let (start, stop) = {
                            let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                            if h < cand_heavy_end {
                                (h, h + 1)
                            } else {
                                let cur = next_light.load(Ordering::Relaxed);
                                if cur >= cand_work_ref.len() {
                                    break;
                                }
                                let rem = cand_work_ref.len() - cur;
                                let step = (rem / (worker_count * 2)).clamp(1, CHUNK_FUNCTIONS);
                                let s = next_light.fetch_add(step, Ordering::Relaxed);
                                if s >= cand_work_ref.len() {
                                    break;
                                }
                                (s, (s + step).min(cand_work_ref.len()))
                            }
                        };
                        for &(index, _) in &cand_work_ref[start..stop] {
                            let root = FuncId::new(index);
                            let function = &shared_module.funcs[FuncId::new(index)];
                            let mut digest = StreamDigest::new();
                            for &b in PREOPT_KEY_DOMAIN {
                                digest.u8(b);
                            }
                            for &b in &salt {
                                digest.u8(b);
                            }
                            digest.u8(match target {
                                Target::X86_64Linux => 1,
                                Target::Aarch64Darwin => 2,
                                Target::Aarch64Linux => 3,
                            });
                            digest.u8(opt.tag_byte());
                            digest.u8(u8::from(resume_present));
                            seen_funcs.clear();
                            seen_datas.clear();
                            unique_refs.clear();
                            seen_funcs.push(root);
                            let mut func_cursor = 0usize;
                            let mut data_cursor = 0usize;
                            let mut ok = true;
                            while ok && (func_cursor < seen_funcs.len() || data_cursor < seen_datas.len()) {
                                while ok && func_cursor < seen_funcs.len() {
                                    let f = seen_funcs[func_cursor];
                                    func_cursor += 1;
                                    let fi = f.index();
                                    let ffn = &shared_module.funcs[FuncId::new(fi)];
                                    let Some((fkey, frefs)) = &func_keys_ref[fi] else {
                                        ok = false;
                                        break;
                                    };
                                    digest.u8(1);
                                    digest.u64(fkey.0[0]);
                                    digest.u64(fkey.0[1]);
                                    digest.u8(inline_tag(ffn.inline));
                                    digest.u8(u8::from(ffn.cold));
                                    digest.u8(linkage_tag(ffn.linkage));
                                    digest.u8(visibility_tag(ffn.visibility));
                                    let single_local =
                                        f != root && ffn.linkage == Linkage::Local && direct_callers_ref[fi] == 1 && !address_taken_ref[fi];
                                    digest.u8(u8::from(single_local));
                                    digest.u8(nanorust_opt::preopt_name_flags(&ffn.name));
                                    digest.u32(frefs.len() as u32);
                                    for &sym in frefs {
                                        if !hash_preopt_symbol_ref(
                                            shared_module,
                                            &mut digest,
                                            &mut unique_refs,
                                            &mut seen_funcs,
                                            &mut seen_datas,
                                            sym,
                                            false,
                                        ) {
                                            ok = false;
                                            break;
                                        }
                                    }
                                }
                                while ok && data_cursor < seen_datas.len() {
                                    let d = seen_datas[data_cursor];
                                    data_cursor += 1;
                                    let di = d.index();
                                    let data = shared_module.data(d);
                                    digest.u8(2);
                                    digest.u8(u8::from(data.mutable));
                                    digest.u8(u8::from(data.tls));
                                    digest.u32(data.align);
                                    digest.u8(u8::from(data.section.is_some()));
                                    digest.u8(linkage_tag(data.linkage));
                                    digest.u8(visibility_tag(data.visibility));
                                    let init_len = match &data.init {
                                        None | Some(DataInit::Alias(_)) => 0u64,
                                        Some(DataInit::Zeros(n)) => *n,
                                        Some(DataInit::Bytes { bytes, .. }) => bytes.len() as u64,
                                    };
                                    digest.u64(init_len);
                                    if !data.mutable && !data.tls {
                                        match &data.init {
                                            None => digest.u8(0),
                                            Some(DataInit::Zeros(n)) => {
                                                digest.u8(1);
                                                digest.u64(*n);
                                            }
                                            Some(DataInit::Alias(target)) => {
                                                digest.u8(3);
                                                if !hash_preopt_symbol_ref(
                                                    shared_module,
                                                    &mut digest,
                                                    &mut unique_refs,
                                                    &mut seen_funcs,
                                                    &mut seen_datas,
                                                    SymbolRef::Data(*target),
                                                    true,
                                                ) {
                                                    ok = false;
                                                    break;
                                                }
                                            }
                                            Some(DataInit::Bytes { bytes, relocs }) => {
                                                let Some(bh) = data_hashes_ref[di] else {
                                                    ok = false;
                                                    break;
                                                };
                                                digest.u8(2);
                                                digest.u64(bytes.len() as u64);
                                                match data_loc_offsets_ref[di] {
                                                    Some((line_off, col_off)) => {
                                                        digest.u8(1);
                                                        digest.u8(line_off as u8);
                                                        digest.u8(col_off as u8);
                                                    }
                                                    None => {
                                                        digest.u8(0);
                                                    }
                                                }
                                                digest.u64(bh.0[0]);
                                                digest.u64(bh.0[1]);
                                                digest.u32(relocs.len() as u32);
                                                for reloc in relocs {
                                                    digest.u32(reloc.offset);
                                                    digest.u64(reloc.addend as u64);
                                                    if !hash_preopt_symbol_ref(
                                                        shared_module,
                                                        &mut digest,
                                                        &mut unique_refs,
                                                        &mut seen_funcs,
                                                        &mut seen_datas,
                                                        reloc.target,
                                                        true,
                                                    ) {
                                                        ok = false;
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if !ok {
                                continue;
                            }
                            local_eligible += 1;
                            let preopt_key = digest.finish_key();
                            if let Some(Ok(code)) = store.get_with(preopt_key, |bytes| decode(preopt_key, bytes, &unique_refs))
                                && check_code(&function.name, &code).is_ok()
                            {
                                let lkey = link_id(shared_module, preopt_key, &unique_refs, &mut scratch);
                                local_hits.push(crate::monoprelower::MonoHit {
                                    func: root,
                                    code_key: preopt_key,
                                    link_key: lkey,
                                    code,
                                });
                            } else {
                                let never_inlinable = function.inline == InlineHint::Never
                                    || function.cold
                                    || function.body.as_ref().is_some_and(|b| b.insts.len() > 760);
                                local_pending.push(PreoptPending {
                                    func: index,
                                    key: preopt_key,
                                    refs: unique_refs.clone(),
                                    mono_eligible: seen_funcs.len() == 1 && never_inlinable,
                                });
                            }
                        }
                    }
                    (local_hits, local_pending, local_eligible)
                })
            })
            .collect();
        for w in workers {
            let (h, p, e) = w.join().expect("preopt worker panicked");
            hit_parts.push(h);
            pending_parts.push(p);
            eligible_total += e;
        }
    });
    let mut pending: Vec<PreoptPending> = pending_parts.into_iter().flatten().collect();
    pending.sort_unstable_by_key(|p| p.func);
    let mut raw_hits: Vec<Option<crate::monoprelower::MonoHit>> = (0..count).map(|_| None).collect();
    let mut raw_hit_count = 0usize;
    for part in hit_parts {
        for hit in part {
            let idx = hit.func.index();
            raw_hits[idx] = Some(hit);
            raw_hit_count += 1;
        }
    }
    if raw_hit_count == 0 {
        return PreoptPlan {
            hits: Vec::new(),
            pending,
            pinned_locals: Vec::new(),
            candidates: candidates.len(),
            eligible: eligible_total,
        };
    }
    let mut needs_body = vec![false; count];
    let mut needs_queue: VecDeque<usize> = VecDeque::new();
    let mut visited_needs_data = vec![false; data_count];
    let mut needs_data_queue: VecDeque<usize> = VecDeque::new();
    for (idx, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() || function.linkage == Linkage::Import {
            continue;
        }
        let is_live_root = pre_pinned_flag[idx]
            || if function.linkage == Linkage::Local {
                data_referenced[idx] && raw_hits[idx].is_none()
            } else {
                raw_hits[idx].is_none()
            };
        if is_live_root {
            needs_body[idx] = true;
            needs_queue.push_back(idx);
        }
    }
    let mut hit_traced = vec![false; count];
    let mut visited_hit_data = vec![false; data_count];
    let mut hit_sym_queue: VecDeque<SymbolRef> = VecDeque::new();
    loop {
        while !needs_queue.is_empty() || !needs_data_queue.is_empty() {
            while let Some(u) = needs_queue.pop_front() {
                if let Some((_, frefs)) = &func_keys[u] {
                    for &sym in frefs {
                        match sym {
                            SymbolRef::Func(v) => {
                                let vi = v.index();
                                if vi < count && module.funcs[FuncId::new(vi)].body.is_some() && !needs_body[vi] {
                                    needs_body[vi] = true;
                                    needs_queue.push_back(vi);
                                }
                            }
                            SymbolRef::Data(d) => {
                                let di = d.index();
                                if di < data_count && !visited_needs_data[di] {
                                    visited_needs_data[di] = true;
                                    needs_data_queue.push_back(di);
                                }
                            }
                        }
                    }
                }
            }
            while let Some(di) = needs_data_queue.pop_front() {
                match &module.datas[DataId::new(di)].init {
                    Some(DataInit::Bytes { relocs, .. }) => {
                        for reloc in relocs {
                            match reloc.target {
                                SymbolRef::Func(v) => {
                                    let vi = v.index();
                                    if vi < count && module.funcs[FuncId::new(vi)].body.is_some() && !needs_body[vi] {
                                        needs_body[vi] = true;
                                        needs_queue.push_back(vi);
                                    }
                                }
                                SymbolRef::Data(d) => {
                                    let ndi = d.index();
                                    if ndi < data_count && !visited_needs_data[ndi] {
                                        visited_needs_data[ndi] = true;
                                        needs_data_queue.push_back(ndi);
                                    }
                                }
                            }
                        }
                    }
                    Some(DataInit::Alias(d)) => {
                        let ndi = d.index();
                        if ndi < data_count && !visited_needs_data[ndi] {
                            visited_needs_data[ndi] = true;
                            needs_data_queue.push_back(ndi);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut grew = false;
        for idx in 0..count {
            if raw_hits[idx].is_some() && !needs_body[idx] && !hit_traced[idx] {
                hit_traced[idx] = true;
                if let Some(hit) = &raw_hits[idx] {
                    if let Some(CodeTarget::Symbol(sym)) = hit.code.personality {
                        hit_sym_queue.push_back(sym);
                    }
                    for reloc in &hit.code.relocs {
                        if let CodeTarget::Symbol(sym) = reloc.target {
                            hit_sym_queue.push_back(sym);
                        }
                    }
                }
            }
        }
        while let Some(sym) = hit_sym_queue.pop_front() {
            match sym {
                SymbolRef::Func(g) => {
                    let gi = g.index();
                    if gi < count
                        && module.funcs[FuncId::new(gi)].linkage == Linkage::Local
                        && module.funcs[FuncId::new(gi)].body.is_some()
                        && !needs_body[gi]
                    {
                        needs_body[gi] = true;
                        needs_queue.push_back(gi);
                        grew = true;
                    }
                }
                SymbolRef::Data(d) => {
                    let di = d.index();
                    if di < data_count && !visited_hit_data[di] {
                        visited_hit_data[di] = true;
                        match &module.datas[DataId::new(di)].init {
                            Some(DataInit::Bytes { relocs, .. }) => {
                                for reloc in relocs {
                                    hit_sym_queue.push_back(reloc.target);
                                }
                            }
                            Some(DataInit::Alias(target)) => {
                                hit_sym_queue.push_back(SymbolRef::Data(*target));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    let mut stripped = vec![false; count];
    for idx in 0..count {
        if raw_hits[idx].is_some() && !needs_body[idx] {
            stripped[idx] = true;
        }
    }
    let mut pinned_locals: Vec<usize> = Vec::new();
    let mut pinned_flag = pre_pinned_flag;
    let mut visited_data = vec![false; data_count];
    let mut pin_queue: VecDeque<SymbolRef> = VecDeque::new();
    for idx in 0..count {
        if !stripped[idx] {
            continue;
        }
        if let Some(hit) = &raw_hits[idx] {
            if let Some(CodeTarget::Symbol(sym)) = hit.code.personality {
                pin_queue.push_back(sym);
            }
            for reloc in &hit.code.relocs {
                if let CodeTarget::Symbol(sym) = reloc.target {
                    pin_queue.push_back(sym);
                }
            }
        }
    }
    while let Some(sym) = pin_queue.pop_front() {
        match sym {
            SymbolRef::Func(g) => {
                let gi = g.index();
                if gi < count
                    && !pinned_flag[gi]
                    && module.funcs[FuncId::new(gi)].linkage == Linkage::Local
                    && module.funcs[FuncId::new(gi)].body.is_some()
                {
                    pinned_flag[gi] = true;
                    pinned_locals.push(gi);
                    module.funcs[FuncId::new(gi)].linkage = Linkage::Export;
                }
            }
            SymbolRef::Data(d) => {
                let di = d.index();
                if di < data_count && !visited_data[di] {
                    visited_data[di] = true;
                    match &module.datas[DataId::new(di)].init {
                        Some(DataInit::Bytes { relocs, .. }) => {
                            for reloc in relocs {
                                pin_queue.push_back(reloc.target);
                            }
                        }
                        Some(DataInit::Alias(target)) => {
                            pin_queue.push_back(SymbolRef::Data(*target));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    for (idx, is_stripped) in stripped.iter().enumerate() {
        if !*is_stripped {
            continue;
        }
        if let Some((_, frefs)) = &func_keys[idx] {
            for &sym in frefs {
                if let SymbolRef::Func(g) = sym {
                    let gi = g.index();
                    if gi < count
                        && needs_body[gi]
                        && direct_callers[gi] >= 2
                        && !pinned_flag[gi]
                        && module.funcs[FuncId::new(gi)].linkage == Linkage::Local
                        && module.funcs[FuncId::new(gi)].body.is_some()
                    {
                        pinned_flag[gi] = true;
                        pinned_locals.push(gi);
                        module.funcs[FuncId::new(gi)].linkage = Linkage::Export;
                    }
                }
            }
        }
    }
    pinned_locals.sort_unstable();
    let mut hits: Vec<crate::monoprelower::MonoHit> = Vec::with_capacity(raw_hit_count);
    for idx in 0..count {
        if stripped[idx] {
            module.funcs[FuncId::new(idx)].body = None;
            if let Some(hit) = raw_hits[idx].take() {
                hits.push(hit);
            }
        }
    }
    PreoptPlan {
        hits,
        pending,
        pinned_locals,
        candidates: candidates.len(),
        eligible: eligible_total,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn generate_with_preopt(
    name: &str,
    module: &Module,
    precompiled: &BTreeMap<String, Precompiled>,
    local_crate_suffix: Option<&str>,
    target: Target,
    opt: OptLevel,
    threads: usize,
    preopt_hits: Vec<crate::monoprelower::MonoHit>,
    preopt_pending_in: Vec<PreoptPending>,
    mono_misses: Vec<(FuncId, Key)>,
) -> Result<Vec<Option<nanorust_backend::CompiledFunction>>, BackendError> {
    let Some((store, salt)) = open() else {
        if preopt_hits.is_empty() {
            return nanorust_backend::generate_functions_threads(module, target, opt, threads);
        }
        let mut compiled = nanorust_backend::generate_functions_threads(module, target, opt, threads)?;
        for hit in preopt_hits {
            if hit.func.index() < compiled.len() {
                compiled[hit.func.index()] = Some(hit.code);
            }
        }
        return Ok(compiled);
    };
    let timing_on = store.stats_enabled;
    let clock = timing_on.then(Instant::now);
    let cpu = if timing_on { thread_cpu_nanos() } else { 0 };
    let context = KeyContext { target, opt, salt };
    let verify = crate::lower::verify_ir_enabled();
    let mut stats = Stats::default();
    let count = module.funcs.len();

    let mut pre_hit: Vec<Option<crate::monoprelower::MonoHit>> = if preopt_hits.is_empty() {
        Vec::new()
    } else {
        let mut map: Vec<Option<crate::monoprelower::MonoHit>> = (0..count).map(|_| None).collect();
        for hit in preopt_hits {
            let idx = hit.func.index();
            if idx < count {
                map[idx] = Some(hit);
            }
        }
        map
    };
    let preopt_pending: Vec<Option<(Key, Vec<SymbolRef>, bool)>> = if preopt_pending_in.is_empty() || store.null {
        Vec::new()
    } else {
        let mut map: Vec<Option<(Key, Vec<SymbolRef>, bool)>> = (0..count).map(|_| None).collect();
        for item in preopt_pending_in {
            if item.func < count {
                map[item.func] = Some((item.key, item.refs, item.mono_eligible));
            }
        }
        map
    };
    let miss_keys: Vec<Option<Key>> = if mono_misses.is_empty() || store.null {
        Vec::new()
    } else {
        let mut map = vec![None; count];
        for (id, key) in mono_misses {
            if id.index() < count {
                map[id.index()] = Some(key);
            }
        }
        map
    };
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::new();
    let result: Result<Vec<Option<CompiledFunction>>, BackendError> = if threads <= 1 || count <= CHUNK_FUNCTIONS {
        compiled.reserve(count);
        let mut generator = nanorust_backend::code_generator(target);
        let mut keyer = Keyer::new();
        let mut record = Vec::new();
        let mut mono_scratch = crate::monoprelower::MonoEncodeScratch::default();
        let mut local_puts: Vec<(usize, Key, Arc<[u8]>)> = Vec::new();
        let mut recorded_mono = false;
        let mut failure: Option<BackendError> = None;
        for (index, function) in module.funcs.iter().enumerate() {
            if let Some(hit) = pre_hit.get_mut(index).and_then(Option::take) {
                stats.functions += 1;
                stats.hits += 1;
                compiled.push(Some(hit.code));
                continue;
            }
            if function.body.is_none() {
                compiled.push(None);
                continue;
            }
            stats.functions += 1;
            let func = FuncId::new(index);
            let key = keyer.key(module, func, &context);
            let pentry = preopt_pending.get(index).and_then(Option::as_ref);
            let mkey = if pentry.is_some_and(|(_, _, eligible)| *eligible) {
                miss_keys.get(index).copied().flatten()
            } else {
                None
            };
            if let Some(decoded) = store.get_with(key, |bytes| decode(key, bytes, keyer.refs())) {
                match decoded {
                    Ok(code) => {
                        if let Err(err) = check_code(&function.name, &code) {
                            failure = Some(err);
                            break;
                        }
                        if let Some((pkey, prefs, _)) = pentry
                            && !store.null
                            && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                            && let Some(entry) = store.record_compiled(*pkey, &record)
                        {
                            local_puts.push(entry);
                        }
                        if let Some(mkey) = mkey
                            && !store.null
                            && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                module,
                                precompiled,
                                local_crate_suffix,
                                func,
                                mkey,
                                key,
                                crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                &code,
                                &mut mono_scratch,
                            )
                            && let Some(entry) = store.record_compiled(mkey, &bytes)
                        {
                            recorded_mono = true;
                            local_puts.push(entry);
                        }
                        stats.hits += 1;
                        compiled.push(Some(code));
                        continue;
                    }
                    Err(_) => {
                        stats.rejected += 1;
                    }
                }
            }
            stats.misses += 1;
            store.missed(key, &function.name);
            if verify
                && !opt.is_optimized()
                && let Err(err) = nanorust_ir::verify_function(module, func)
            {
                failure = Some(BackendError::Verify(err));
                break;
            }
            match generator.compile_function(module, func, opt) {
                Ok(code) => {
                    if let Err(err) = check_code(&function.name, &code) {
                        failure = Some(err);
                        break;
                    }
                    if !store.null {
                        if encode(key, &code, |target| keyer.ref_index(target), &mut record) {
                            if let Some(entry) = store.record_compiled(key, &record) {
                                local_puts.push(entry);
                            }
                        } else {
                            stats.unencodable += 1;
                        }
                        if let Some((pkey, prefs, _)) = pentry
                            && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                            && let Some(entry) = store.record_compiled(*pkey, &record)
                        {
                            local_puts.push(entry);
                        }
                        if let Some(mkey) = mkey
                            && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                module,
                                precompiled,
                                local_crate_suffix,
                                func,
                                mkey,
                                key,
                                crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                &code,
                                &mut mono_scratch,
                            )
                            && let Some(entry) = store.record_compiled(mkey, &bytes)
                        {
                            recorded_mono = true;
                            local_puts.push(entry);
                        }
                    }
                    compiled.push(Some(code));
                }
                Err(err) => {
                    failure = Some(err);
                    break;
                }
            }
        }
        if recorded_mono {
            crate::monoprelower::mark_store_populated();
        }
        if !local_puts.is_empty() {
            if let Some(writer) = &store.writer {
                writer.enqueue_batch(local_puts);
            } else {
                let mut by_bucket: BTreeMap<usize, BucketItems> = BTreeMap::new();
                for (bucket, key, bytes) in local_puts {
                    by_bucket.entry(bucket).or_default().push((key, bytes));
                }
                for (bucket, items) in by_bucket {
                    append_bucket(&store.root, &store.disk_present, bucket, &items);
                }
            }
        }
        match failure {
            Some(err) => Err(err),
            None => Ok(compiled),
        }
    } else {
        let mut work: Vec<(usize, u32)> = Vec::with_capacity(count);
        for (index, function) in module.funcs.iter().enumerate() {
            if pre_hit.get(index).is_some_and(Option::is_some) {
                continue;
            }
            if let Some(body) = &function.body {
                work.push((index, (body.insts.len() + body.blocks.len()).max(1) as u32));
            }
        }
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let heavy_end = work.partition_point(|&(_, w)| w >= 64);
        let worker_count = threads.min(work.len().max(1));
        let next_heavy = AtomicUsize::new(0);
        let next_light = AtomicUsize::new(heavy_end);
        let work_slice = work.as_slice();
        let mut parts: Vec<GeneratedPart> = Vec::new();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut generator = nanorust_backend::code_generator(target);
                        let mut keyer = Keyer::new();
                        let mut record = Vec::new();
                        let mut mono_scratch = crate::monoprelower::MonoEncodeScratch::default();
                        let mut local_stats = Stats::default();
                        let mut local_raw: Vec<(Key, Arc<[u8]>)> = Vec::new();
                        let mut recorded_mono = false;
                        let mut done: Vec<(usize, Result<CompiledFunction, BackendError>)> = Vec::new();
                        loop {
                            let (start, stop) = {
                                let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                                if h < heavy_end {
                                    (h, h + 1)
                                } else {
                                    let cur = next_light.load(Ordering::Relaxed);
                                    if cur >= work_slice.len() {
                                        break;
                                    }
                                    let rem = work_slice.len() - cur;
                                    let step = (rem / (worker_count * 2)).clamp(1, CHUNK_FUNCTIONS);
                                    let s = next_light.fetch_add(step, Ordering::Relaxed);
                                    if s >= work_slice.len() {
                                        break;
                                    }
                                    (s, (s + step).min(work_slice.len()))
                                }
                            };
                            for &(index, _) in &work_slice[start..stop] {
                                let function = &module.funcs[FuncId::new(index)];
                                local_stats.functions += 1;
                                let func = FuncId::new(index);
                                let key = keyer.key(module, func, &context);
                                let pentry = preopt_pending.get(index).and_then(Option::as_ref);
                                let mkey = if pentry.is_some_and(|(_, _, eligible)| *eligible) {
                                    miss_keys.get(index).copied().flatten()
                                } else {
                                    None
                                };
                                if let Some(decoded) = store.get_with(key, |bytes| decode(key, bytes, keyer.refs())) {
                                    match decoded {
                                        Ok(code) => {
                                            if let Err(err) = check_code(&function.name, &code) {
                                                done.push((index, Err(err)));
                                                continue;
                                            }
                                            if let Some((pkey, prefs, _)) = pentry
                                                && !store.null
                                                && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                                            {
                                                local_raw.push((*pkey, Arc::from(record.as_slice())));
                                            }
                                            if let Some(mkey) = mkey
                                                && !store.null
                                                && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                                    module,
                                                    precompiled,
                                                    local_crate_suffix,
                                                    func,
                                                    mkey,
                                                    key,
                                                    crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                                    &code,
                                                    &mut mono_scratch,
                                                )
                                            {
                                                recorded_mono = true;
                                                local_raw.push((mkey, Arc::from(bytes.as_slice())));
                                            }
                                            local_stats.hits += 1;
                                            done.push((index, Ok(code)));
                                            continue;
                                        }
                                        Err(_) => {
                                            local_stats.rejected += 1;
                                        }
                                    }
                                }
                                local_stats.misses += 1;
                                store.missed(key, &function.name);
                                if verify
                                    && !opt.is_optimized()
                                    && let Err(err) = nanorust_ir::verify_function(module, func)
                                {
                                    done.push((index, Err(BackendError::Verify(err))));
                                    continue;
                                }
                                match generator.compile_function(module, func, opt) {
                                    Ok(code) => {
                                        if let Err(err) = check_code(&function.name, &code) {
                                            done.push((index, Err(err)));
                                            continue;
                                        }
                                        if !store.null {
                                            if encode(key, &code, |target| keyer.ref_index(target), &mut record) {
                                                local_raw.push((key, Arc::from(record.as_slice())));
                                            } else {
                                                local_stats.unencodable += 1;
                                            }
                                            if let Some((pkey, prefs, _)) = pentry
                                                && encode(*pkey, &code, |target| find_ref_index(prefs, target), &mut record)
                                            {
                                                local_raw.push((*pkey, Arc::from(record.as_slice())));
                                            }
                                            if let Some(mkey) = mkey
                                                && let Some(bytes) = crate::monoprelower::encode_record_with_scratch(
                                                    module,
                                                    precompiled,
                                                    local_crate_suffix,
                                                    func,
                                                    mkey,
                                                    key,
                                                    crate::monoprelower::MONO_FLAG_NEVER_INLINABLE,
                                                    &code,
                                                    &mut mono_scratch,
                                                )
                                            {
                                                recorded_mono = true;
                                                local_raw.push((mkey, Arc::from(bytes.as_slice())));
                                            }
                                        }
                                        done.push((index, Ok(code)));
                                    }
                                    Err(err) => done.push((index, Err(err))),
                                }
                            }
                        }
                        if recorded_mono {
                            crate::monoprelower::mark_store_populated();
                        }
                        let local_puts = store.record_compiled_batch(local_raw);
                        if !local_puts.is_empty() {
                            if let Some(writer) = &store.writer {
                                writer.enqueue_batch(local_puts);
                            } else {
                                let mut by_bucket: BTreeMap<usize, BucketItems> = BTreeMap::new();
                                for (bucket, key, bytes) in local_puts {
                                    by_bucket.entry(bucket).or_default().push((key, bytes));
                                }
                                for (bucket, items) in by_bucket {
                                    append_bucket(&store.root, &store.disk_present, bucket, &items);
                                }
                            }
                        }
                        (done, local_stats)
                    })
                })
                .collect();
            for worker in workers {
                parts.push(worker.join().expect("fncache codegen worker panicked"));
            }
        });
        compiled.resize_with(count, || None);
        let mut first_error: Option<(usize, BackendError)> = None;
        for (index, slot) in pre_hit.into_iter().enumerate() {
            if let Some(hit) = slot {
                stats.functions += 1;
                stats.hits += 1;
                compiled[index] = Some(hit.code);
            }
        }
        for (done, local_stats) in parts {
            stats.functions += local_stats.functions;
            stats.hits += local_stats.hits;
            stats.misses += local_stats.misses;
            stats.rejected += local_stats.rejected;
            stats.unencodable += local_stats.unencodable;
            for (index, item) in done {
                match item {
                    Ok(code) => compiled[index] = Some(code),
                    Err(err) => {
                        if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                            first_error = Some((index, err));
                        }
                    }
                }
            }
        }
        match first_error {
            Some((_, err)) => Err(err),
            None => Ok(compiled),
        }
    };
    if let Some(clock) = clock
        && let Some(Some(config)) = CONFIG.get()
        && let Some(path) = &config.stats_path
    {
        note(
            path,
            name,
            stats,
            &store,
            clock.elapsed().as_nanos(),
            thread_cpu_nanos().saturating_sub(cpu),
        );
    }
    result
}
