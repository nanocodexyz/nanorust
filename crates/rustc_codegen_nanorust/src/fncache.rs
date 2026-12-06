use nanorust_backend::{BackendError, OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, RecordStore, SALT_BYTES, Stats};
use nanorust_ir::Module;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::io::{Read, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

pub const ENV_ROOT: &str = "NANORUST_FNCACHE";
pub const ENV_SALT: &str = "NANORUST_FNCACHE_SALT";
pub const ENV_STATS: &str = "NANORUST_FNCACHE_STATS";
pub const BACKEND_FLAG: &str = "-Zcodegen-backend=";
pub const BACKEND_NAME_PREFIX: &str = "nanorust_";
pub const NULL_ROOT: &str = "null";

static TEMPORARY: AtomicU64 = AtomicU64::new(0);

pub struct DirStore {
    root: PathBuf,
    null: bool,
    get_nanos: Cell<u64>,
    put_nanos: Cell<u64>,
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
        self.get_nanos.set(self.get_nanos.get() + clock.elapsed().as_nanos() as u64);
        found
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        if self.null {
            return;
        }
        let clock = Instant::now();
        self.write(key, bytes);
        self.put_nanos.set(self.put_nanos.get() + clock.elapsed().as_nanos() as u64);
    }
}

impl DirStore {
    fn write(&self, key: Key, bytes: &[u8]) {
        let path = self.path(key);
        if path.exists() {
            return;
        }
        let parent = path.parent().expect("record paths have a parent");
        let _ = fs::create_dir_all(parent);
        let temporary = parent.join(format!(
            ".{}.{}.{}.tmp",
            &key.hex()[2..],
            std::process::id(),
            TEMPORARY.fetch_add(1, Ordering::Relaxed)
        ));
        let written = fs::File::create(&temporary).and_then(|mut file| file.write_all(bytes));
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

pub fn open() -> Option<(DirStore, [u8; SALT_BYTES])> {
    let root = std::env::var_os(ENV_ROOT).filter(|value| !value.is_empty())?;
    let salt = match std::env::var(ENV_SALT) {
        Ok(hex) => salt_from_hex(&hex)?,
        Err(_) => salt_from_backend()?,
    };
    let null = root == NULL_ROOT;
    let store = DirStore {
        root: PathBuf::from(root),
        null,
        get_nanos: Cell::new(0),
        put_nanos: Cell::new(0),
    };
    Some((store, salt))
}

fn note(path: &Path, name: &str, stats: Stats, store: &DirStore, nanos: u128) {
    let line = format!(
        "fncache cgu={name} functions={} hits={} misses={} rejected={} unencodable={} ns={nanos} get_ns={} put_ns={}\n",
        stats.functions,
        stats.hits,
        stats.misses,
        stats.rejected,
        stats.unencodable,
        store.get_nanos.get(),
        store.put_nanos.get()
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
    let context = KeyContext { target, opt, salt };
    let mut stats = Stats::default();
    let result = nanorust_fncache::compile_module(module, &context, precompiled, store, &mut stats);
    if let Some(path) = std::env::var_os(ENV_STATS).filter(|value| !value.is_empty()) {
        note(Path::new(&path), name, stats, store, clock.elapsed().as_nanos());
    }
    result
}
