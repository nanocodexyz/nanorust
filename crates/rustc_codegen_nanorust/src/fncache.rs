use nanorust_backend::{BackendError, OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, RecordStore, SALT_BYTES, Stats};
use nanorust_ir::Module;
use std::collections::BTreeMap;
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::io::{Read, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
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

pub struct DirStore {
    root: PathBuf,
    null: bool,
    get_nanos: AtomicU64,
    put_nanos: AtomicU64,
}

impl DirStore {
    fn path(&self, key: Key) -> PathBuf {
        let hex = key.hex();
        self.root.join(&hex[..2]).join(&hex[2..])
    }
}

impl RecordStore for DirStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        out.clear();
        if self.null {
            return false;
        }
        let clock = Instant::now();
        let found = fs::File::open(self.path(key)).and_then(|mut file| file.read_to_end(out)).is_ok();
        self.get_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
        found
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        if self.null {
            return;
        }
        let clock = Instant::now();
        self.write(key, bytes);
        self.put_nanos.fetch_add(clock.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }

    fn missed(&self, key: Key, symbol: &str) {
        let Some(path) = std::env::var_os(ENV_MISSES).filter(|value| !value.is_empty()) else {
            return;
        };
        if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(path) {
            let _ = file.write_all(format!("{} {symbol}\n", key.hex()).as_bytes());
        }
    }
}

impl DirStore {
    fn write(&self, key: Key, bytes: &[u8]) {
        let path = self.path(key);
        if path.exists() {
            return;
        }
        let parent = path.parent().expect("record paths have a parent");
        let temporary = parent.join(format!(
            ".{}.{}.{}.tmp",
            &key.hex()[2..],
            std::process::id(),
            TEMPORARY.fetch_add(1, Ordering::Relaxed)
        ));
        let file = fs::File::create(&temporary).or_else(|error| {
            if error.kind() != std::io::ErrorKind::NotFound {
                return Err(error);
            }
            fs::create_dir_all(parent)?;
            fs::File::create(&temporary)
        });
        let written = file.and_then(|mut file| file.write_all(bytes));
        if written.is_err() || fs::rename(&temporary, &path).is_err() {
            let _ = fs::remove_file(&temporary);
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
    if !null {
        let prefix: String = salt[..SALT_DIRECTORY_BYTES].iter().map(|byte| format!("{byte:02x}")).collect();
        directory.push(prefix);
        fs::create_dir_all(&directory).ok()?;
        fs::File::create(directory.join(USED_STAMP)).ok()?;
    }
    Some(Config {
        root: directory,
        null,
        salt,
        identities: std::env::var(ENV_FNIDS).is_ok_and(|value| value == "1"),
    })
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

pub fn compile(
    store: &DirStore,
    salt: [u8; SALT_BYTES],
    name: &str,
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    let clock = Instant::now();
    let cpu = thread_cpu_nanos();
    let context = KeyContext { target, opt, salt };
    let mut stats = Stats::default();
    let result = nanorust_fncache::compile_module(module, &context, precompiled, store, identities(), &mut stats);
    if let Some(path) = std::env::var_os(ENV_STATS).filter(|value| !value.is_empty()) {
        note(
            Path::new(&path),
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
    let clock = Instant::now();
    let cpu = thread_cpu_nanos();
    let context = KeyContext { target, opt, salt };
    let mut stats = Stats::default();
    let result = nanorust_fncache::generate_functions_threads(module, &context, &store, threads, &mut stats);
    if let Some(path) = std::env::var_os(ENV_STATS).filter(|value| !value.is_empty()) {
        note(
            Path::new(&path),
            name,
            stats,
            &store,
            clock.elapsed().as_nanos(),
            thread_cpu_nanos().saturating_sub(cpu),
        );
    }
    result
}
