use nanorust_backend::{BackendError, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_fncache::{
    CHUNK_FUNCTIONS, FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, SALT_BYTES, Stats, decode, encode, encode_fnids, link_id,
};
use nanorust_ir::{FuncId, Module};
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::io::{Read, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::Instant;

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
const WRITER_THREADS: usize = 4;
const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

static TEMPORARY: AtomicU64 = AtomicU64::new(0);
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
    (key.0[0] >> 56) as usize
}

fn format_hex_into(key: Key, buf: &mut [u8; 32]) {
    let mut v = key.0[0];
    for i in (0..16).rev() {
        buf[i] = HEX_DIGITS[(v & 0xf) as usize];
        v >>= 4;
    }
    let mut v = key.0[1];
    for i in (16..32).rev() {
        buf[i] = HEX_DIGITS[(v & 0xf) as usize];
        v >>= 4;
    }
}

fn key_path(root: &Path, hex: &[u8; 32]) -> PathBuf {
    let bucket = std::str::from_utf8(&hex[..2]).expect("ascii hex");
    let rest = std::str::from_utf8(&hex[2..]).expect("ascii hex");
    let mut path = PathBuf::with_capacity(root.as_os_str().len() + 36);
    path.push(root);
    path.push(bucket);
    path.push(rest);
    path
}

fn write_record(root: &Path, buckets: &[AtomicBool; 256], created: &[AtomicBool; 256], key: Key, bytes: &[u8]) {
    let mut hex = [0u8; 32];
    format_hex_into(key, &mut hex);
    let bucket = bucket_of(key);
    let bucket_str = std::str::from_utf8(&hex[..2]).expect("ascii hex");
    let rest = std::str::from_utf8(&hex[2..]).expect("ascii hex");
    let mut parent = PathBuf::with_capacity(root.as_os_str().len() + 4);
    parent.push(root);
    parent.push(bucket_str);
    if !created[bucket].load(Ordering::Acquire) {
        let _ = fs::create_dir_all(&parent);
        created[bucket].store(true, Ordering::Release);
    }
    let path = parent.join(rest);
    let temporary = parent.join(format!(
        ".{rest}.{}.{}.tmp",
        std::process::id(),
        TEMPORARY.fetch_add(1, Ordering::Relaxed)
    ));
    let file = fs::File::create(&temporary).or_else(|error| {
        if error.kind() != std::io::ErrorKind::NotFound {
            return Err(error);
        }
        fs::create_dir_all(&parent)?;
        fs::File::create(&temporary)
    });
    let written = file.and_then(|mut file| file.write_all(bytes));
    if written.is_ok() && fs::rename(&temporary, &path).is_ok() {
        buckets[bucket].store(true, Ordering::Release);
    } else {
        let _ = fs::remove_file(&temporary);
    }
}

struct WriterState {
    queue: VecDeque<Vec<(Key, Vec<u8>)>>,
    active: usize,
}

struct AsyncWriter {
    state: Mutex<WriterState>,
    has_work: Condvar,
    drained: Condvar,
}

impl AsyncWriter {
    fn start(root: PathBuf, buckets: Arc<[AtomicBool; 256]>, created: Arc<[AtomicBool; 256]>) -> Arc<Self> {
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
            let b = Arc::clone(&buckets);
            let c = Arc::clone(&created);
            let _ = std::thread::Builder::new().name("nanorust-fncache".to_string()).spawn(move || {
                loop {
                    let item = {
                        let mut guard = w.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                        while guard.queue.is_empty() {
                            guard = w.has_work.wait(guard).unwrap_or_else(std::sync::PoisonError::into_inner);
                        }
                        guard.active += 1;
                        guard.queue.pop_front().expect("non-empty queue")
                    };
                    for (key, bytes) in item {
                        write_record(&r, &b, &c, key, &bytes);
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

    fn enqueue_batch(&self, batch: Vec<(Key, Vec<u8>)>) {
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
    buckets: Arc<[AtomicBool; 256]>,
    created: Arc<[AtomicBool; 256]>,
    writer: Option<Arc<AsyncWriter>>,
    get_nanos: AtomicU64,
    put_nanos: AtomicU64,
}

impl RecordStore for DirStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        out.clear();
        if self.null || !self.buckets[bucket_of(key)].load(Ordering::Acquire) {
            return false;
        }
        let clock = self.stats_enabled.then(Instant::now);
        let mut hex = [0u8; 32];
        format_hex_into(key, &mut hex);
        let found = fs::File::open(key_path(&self.root, &hex))
            .and_then(|mut file| file.read_to_end(out))
            .is_ok();
        if let Some(clock) = clock {
            self.get_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
        found
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        if self.null {
            return;
        }
        let clock = self.stats_enabled.then(Instant::now);
        if let Some(writer) = &self.writer {
            writer.enqueue_batch(vec![(key, bytes.to_vec())]);
        } else {
            write_record(&self.root, &self.buckets, &self.created, key, bytes);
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
    let backend = std::env::args().find_map(|arg| arg.strip_prefix(BACKEND_FLAG).map(str::to_string))?;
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
    buckets: Arc<[AtomicBool; 256]>,
    created: Arc<[AtomicBool; 256]>,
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
    let buckets = Arc::new(std::array::from_fn(|_| AtomicBool::new(false)));
    let created = Arc::new(std::array::from_fn(|_| AtomicBool::new(false)));
    let writer = if !null {
        let prefix: String = salt[..SALT_DIRECTORY_BYTES].iter().map(|byte| format!("{byte:02x}")).collect();
        directory.push(prefix);
        fs::create_dir_all(&directory).ok()?;
        fs::File::create(directory.join(USED_STAMP)).ok()?;
        if let Ok(entries) = fs::read_dir(&directory) {
            for entry in entries.flatten() {
                if let Some(name) = entry.file_name().to_str()
                    && name.len() == 2
                    && let Ok(bucket) = u8::from_str_radix(name, 16)
                {
                    buckets[bucket as usize].store(true, Ordering::Relaxed);
                    created[bucket as usize].store(true, Ordering::Relaxed);
                }
            }
        }
        Some(AsyncWriter::start(directory.clone(), Arc::clone(&buckets), Arc::clone(&created)))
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
        buckets,
        created,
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

pub fn open() -> Option<(DirStore, [u8; SALT_BYTES])> {
    let _ = sync_tier();
    let config = CONFIG.get_or_init(configure).as_ref()?;
    let store = DirStore {
        root: config.root.clone(),
        null: config.null,
        stats_enabled: config.stats_path.is_some(),
        misses: config.misses_path.clone(),
        buckets: Arc::clone(&config.buckets),
        created: Arc::clone(&config.created),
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

pub fn compile_owned(
    store: &DirStore,
    salt: [u8; SALT_BYTES],
    name: &str,
    module: &mut Module,
    precompiled: &BTreeMap<String, Precompiled>,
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
    if opt == OptLevel::Speed {
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
        nanorust_backend::optimize_module_unchecked(module, opt, threads, &mut || {});
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
    } else if verify {
        nanorust_ir::verify_decls(module).map_err(BackendError::Verify)?;
    }
    let with_ids = identities();
    let count = module.funcs.len();
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(count);
    let mut ids: Vec<FnId> = Vec::new();
    if threads <= 1 {
        let mut generator = nanorust_backend::code_generator(target);
        let mut keyer = Keyer::new();
        let mut record = Vec::new();
        let mut scratch = Vec::new();
        let mut pending_puts: Vec<(Key, Vec<u8>)> = Vec::new();
        for (index, function) in module.funcs.iter().enumerate() {
            if function.body.is_none() {
                compiled.push(None);
                continue;
            }
            stats.functions += 1;
            let func = FuncId::new(index);
            let key = keyer.key(module, func, &context);
            if with_ids {
                ids.push(FnId {
                    func: index,
                    code: key,
                    link: link_id(module, key, keyer.refs(), &mut scratch),
                });
            }
            if store.get(key, &mut record) {
                match decode(key, &record, keyer.refs()) {
                    Ok(code) => {
                        check_code(&function.name, &code)?;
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
            if verify && opt != OptLevel::Speed {
                nanorust_ir::verify_function(module, func).map_err(BackendError::Verify)?;
            }
            let code = generator.compile_function(module, func, opt)?;
            check_code(&function.name, &code)?;
            if !store.null {
                if encode(key, &code, |target| keyer.ref_index(target), &mut record) {
                    pending_puts.push((key, record.clone()));
                } else {
                    stats.unencodable += 1;
                }
            }
            compiled.push(Some(code));
        }
        if let Some(writer) = &store.writer {
            writer.enqueue_batch(pending_puts);
        }
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut parts = Vec::new();
        let shared_module: &Module = module;
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(count.max(1)))
                .map(|_| {
                    scope.spawn(|| {
                        let mut generator = nanorust_backend::code_generator(target);
                        let mut keyer = Keyer::new();
                        let mut record = Vec::new();
                        let mut scratch = Vec::new();
                        let mut local_stats = Stats::default();
                        let mut local_puts: Vec<(Key, Vec<u8>)> = Vec::new();
                        let mut done: Vec<(usize, Result<CompiledFunction, BackendError>, Option<FnId>)> = Vec::new();
                        loop {
                            let start = next.fetch_add(CHUNK_FUNCTIONS, Ordering::Relaxed);
                            if start >= count {
                                break;
                            }
                            for index in start..(start + CHUNK_FUNCTIONS).min(count) {
                                let function = &shared_module.funcs[index];
                                if function.body.is_none() {
                                    continue;
                                }
                                local_stats.functions += 1;
                                let func = FuncId::new(index);
                                let key = keyer.key(shared_module, func, &context);
                                let fnid = with_ids.then(|| FnId {
                                    func: index,
                                    code: key,
                                    link: link_id(shared_module, key, keyer.refs(), &mut scratch),
                                });
                                if store.get(key, &mut record) {
                                    match decode(key, &record, keyer.refs()) {
                                        Ok(code) => {
                                            if let Err(err) = check_code(&function.name, &code) {
                                                done.push((index, Err(err), fnid));
                                                continue;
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
                                    && opt != OptLevel::Speed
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
                                                local_puts.push((key, record.clone()));
                                            } else {
                                                local_stats.unencodable += 1;
                                            }
                                        }
                                        done.push((index, Ok(code), fnid));
                                    }
                                    Err(err) => done.push((index, Err(err), fnid)),
                                }
                            }
                        }
                        if let Some(writer) = &store.writer {
                            writer.enqueue_batch(local_puts);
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
    let result = if with_ids && !ids.is_empty() {
        let mut fnid_bytes = Vec::new();
        encode_fnids(module, &mut ids, &mut fnid_bytes);
        nanorust_backend::write_object_owned_extra(module, target, compiled, precompiled, false, &[(FNID_SECTION, &fnid_bytes)])
    } else {
        nanorust_backend::write_object_owned_with(module, target, compiled, precompiled)
    };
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

pub fn generate(
    name: &str,
    module: &Module,
    target: Target,
    opt: OptLevel,
    threads: usize,
) -> Result<Vec<Option<nanorust_backend::CompiledFunction>>, BackendError> {
    let Some((store, salt)) = open() else {
        return nanorust_backend::generate_functions_threads(module, target, opt, threads);
    };
    let timing_on = store.stats_enabled;
    let clock = timing_on.then(Instant::now);
    let cpu = if timing_on { thread_cpu_nanos() } else { 0 };
    let context = KeyContext { target, opt, salt };
    let mut stats = Stats::default();
    let result = nanorust_fncache::generate_functions_threads(module, &context, &store, threads, &mut stats);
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
