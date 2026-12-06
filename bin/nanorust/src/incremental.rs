use crate::store::{Store, StoreError, io_at, temporary_name, write_atomic};
use nanorust::sha256::{Digest, Sha256};
use std::fs;
use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

pub const SCHEMA: &str = "nanorust-incremental-v1";
pub const SNAPSHOT_MILLIS_MIN: u128 = 1000;
pub const SESSION_FILES_MAX: usize = 65536;
pub const RECORD_BYTES_MAX: u64 = 16 * 1024 * 1024;

pub fn ws_remap(ws: &str, cwd: &str, remapped: &str) -> String {
    if Path::new(ws) == Path::new(cwd) {
        format!("-Zremap-cwd-prefix={remapped}")
    } else {
        format!("--remap-path-prefix={ws}={remapped}")
    }
}

pub fn enabled() -> bool {
    std::env::var("NANORUST_INCREMENTAL_STORE").is_ok_and(|value| value == "1")
}

pub struct Lineage {
    key: Digest,
    directory: PathBuf,
    prefix: String,
    before: Vec<Session>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Session {
    crate_directory: String,
    name: String,
}

struct Record {
    crate_directory: String,
    session: String,
    lock: String,
    files: Vec<(String, Digest, u64)>,
}

pub struct Identity<'a> {
    pub toolchain: &'a str,
    pub backend: &'a Digest,
    pub frontend: &'a [String],
    pub args: &'a [String],
}

#[allow(clippy::too_many_arguments)]
pub fn begin(
    store: &Store,
    nanorust: bool,
    toolchain: &str,
    backend: Option<&Path>,
    frontend: &[String],
    args: &[String],
    crate_name: &str,
    incremental: Option<&str>,
    cwd: &str,
) -> Option<Lineage> {
    if !nanorust || !enabled() {
        return None;
    }
    let incremental = incremental?;
    let backend = store.file_digest(backend?).ok()?;
    let identity = Identity {
        toolchain,
        backend: &backend,
        frontend,
        args,
    };
    let lineage = lineage(&identity, crate_name, incremental, cwd);
    let clock = std::time::Instant::now();
    match seed(store, &lineage) {
        Ok(true) => eprintln!(
            "nanorust: {crate_name}: incremental state seeded from the store in {}ms",
            clock.elapsed().as_millis()
        ),
        Ok(false) => {}
        Err(error) => eprintln!("nanorust: {crate_name}: incremental seed skipped: {error}"),
    }
    Some(lineage)
}

pub fn finish(store: &Store, lineage: &Lineage, elapsed_millis: u128) {
    if elapsed_millis < SNAPSHOT_MILLIS_MIN {
        return;
    }
    let clock = std::time::Instant::now();
    match snapshot(store, lineage) {
        Ok(files) if files > 0 && std::env::var_os("NANORUST_DEBUG").is_some() => eprintln!(
            "nanorust: debug: incremental snapshot of {} ({files} files) in {}ms",
            lineage.prefix.trim_end_matches('-'),
            clock.elapsed().as_millis()
        ),
        Ok(_) => {}
        Err(error) => eprintln!("nanorust: incremental snapshot skipped: {error}"),
    }
}

pub fn lineage(identity: &Identity<'_>, crate_name: &str, incremental: &str, cwd: &str) -> Lineage {
    assert!(!crate_name.is_empty());
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("toolchain", identity.toolchain.as_bytes());
    hasher.field("backend", &identity.backend.0);
    hasher.field("frontend", &(identity.frontend.len() as u64).to_le_bytes());
    for flag in identity.frontend {
        hasher.field("flag", flag.as_bytes());
    }
    hasher.field("args", &(identity.args.len() as u64).to_le_bytes());
    for arg in identity.args {
        hasher.field("arg", arg.as_bytes());
    }
    let directory = if Path::new(incremental).is_absolute() {
        PathBuf::from(incremental)
    } else {
        Path::new(cwd).join(incremental)
    };
    let prefix = format!("{crate_name}-");
    let before = sessions(&directory, &prefix);
    Lineage {
        key: hasher.finish(),
        directory,
        prefix,
        before,
    }
}

fn record_path(store: &Store, key: &Digest) -> PathBuf {
    let hex = key.hex();
    store.layout.root.join("incremental").join(&hex[..2]).join(hex)
}

fn finalized(name: &str) -> bool {
    name.starts_with("s-") && !name.ends_with("-working") && !name.ends_with(".lock")
}

fn sessions(directory: &Path, prefix: &str) -> Vec<Session> {
    let mut found = Vec::new();
    let Ok(entries) = fs::read_dir(directory) else {
        return found;
    };
    for entry in entries.flatten() {
        let crate_directory = entry.file_name().to_string_lossy().into_owned();
        if !crate_directory.starts_with(prefix) {
            continue;
        }
        let Ok(inner) = fs::read_dir(entry.path()) else {
            continue;
        };
        let mut newest: Option<(SystemTime, String)> = None;
        for session in inner.flatten() {
            let name = session.file_name().to_string_lossy().into_owned();
            if !finalized(&name) || !session.path().is_dir() {
                continue;
            }
            let modified = session
                .metadata()
                .and_then(|metadata| metadata.modified())
                .unwrap_or(SystemTime::UNIX_EPOCH);
            if newest.as_ref().is_none_or(|(time, seen)| (modified, &name) > (*time, seen)) {
                newest = Some((modified, name));
            }
        }
        if let Some((_, name)) = newest {
            found.push(Session { crate_directory, name });
        }
    }
    found.sort_by(|left, right| left.crate_directory.cmp(&right.crate_directory));
    found
}

fn lock_name(session: &str) -> Option<String> {
    let mut parts = session.splitn(4, '-');
    let (first, time, random) = (parts.next()?, parts.next()?, parts.next()?);
    (first == "s").then(|| format!("s-{time}-{random}.lock"))
}

fn encode(record: &Record) -> String {
    let mut text = format!("{SCHEMA}\n{}\n{}\n{}\n", record.crate_directory, record.session, record.lock);
    for (name, digest, bytes) in &record.files {
        text.push_str(&format!("{} {bytes} {name}\n", digest.hex()));
    }
    text
}

fn plain_name(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && !name.contains('/') && !name.contains('\n')
}

fn decode(text: &str) -> Option<Record> {
    let mut lines = text.lines();
    if lines.next()? != SCHEMA {
        return None;
    }
    let crate_directory = lines.next()?.to_string();
    let session = lines.next()?.to_string();
    let lock = lines.next()?.to_string();
    if !plain_name(&crate_directory) || !finalized(&session) || !plain_name(&session) || !plain_name(&lock) {
        return None;
    }
    let mut files = Vec::new();
    for line in lines {
        let (digest, rest) = line.split_once(' ')?;
        let (bytes, name) = rest.split_once(' ')?;
        if !plain_name(name) || files.len() >= SESSION_FILES_MAX {
            return None;
        }
        files.push((name.to_string(), Digest::from_hex(digest)?, bytes.parse().ok()?));
    }
    Some(Record {
        crate_directory,
        session,
        lock,
        files,
    })
}

pub fn seed(store: &Store, lineage: &Lineage) -> Result<bool, StoreError> {
    let path = record_path(store, &lineage.key);
    let text = match fs::metadata(&path) {
        Ok(metadata) if metadata.len() <= RECORD_BYTES_MAX => fs::read_to_string(&path).map_err(io_at(&path))?,
        Ok(_) => return Err(StoreError::Corrupt(path, "incremental record too large".to_string())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(StoreError::Io(path, error)),
    };
    let Some(record) = decode(&text) else {
        return Err(StoreError::Corrupt(path, "malformed incremental record".to_string()));
    };
    if !record.crate_directory.starts_with(&lineage.prefix) {
        return Ok(false);
    }
    let crate_directory = lineage.directory.join(&record.crate_directory);
    if crate_directory.exists() || !record.files.iter().all(|(_, digest, _)| store.has_blob(digest)) {
        return Ok(false);
    }
    fs::create_dir_all(&lineage.directory).map_err(io_at(&lineage.directory))?;
    let staging = lineage.directory.join(temporary_name("seed"));
    let session = staging.join(&record.session);
    let result = (|| -> Result<(), StoreError> {
        fs::create_dir_all(&session).map_err(io_at(&session))?;
        for (name, digest, bytes) in &record.files {
            let destination = session.join(name);
            let blob = store.layout.blob(digest);
            fs::copy(&blob, &destination).map_err(io_at(&destination))?;
            fs::set_permissions(&destination, fs::Permissions::from_mode(0o644)).map_err(io_at(&destination))?;
            let length = fs::metadata(&destination).map_err(io_at(&destination))?.len();
            if length != *bytes {
                return Err(StoreError::Corrupt(blob, format!("{length} bytes, record says {bytes}")));
            }
        }
        let lock = staging.join(&record.lock);
        fs::write(&lock, b"").map_err(io_at(&lock))?;
        fs::rename(&staging, &crate_directory).map_err(io_at(&crate_directory))
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(&staging);
    }
    result.map(|()| true)
}

pub fn snapshot(store: &Store, lineage: &Lineage) -> Result<usize, StoreError> {
    let after = sessions(&lineage.directory, &lineage.prefix);
    let changed: Vec<&Session> = after.iter().filter(|session| !lineage.before.contains(session)).collect();
    let [session] = changed.as_slice() else {
        return Ok(0);
    };
    let Some(lock) = lock_name(&session.name) else {
        return Ok(0);
    };
    let directory = lineage.directory.join(&session.crate_directory).join(&session.name);
    let mut names: Vec<String> = Vec::new();
    for entry in fs::read_dir(&directory).map_err(io_at(&directory))?.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if !plain_name(&name) || !entry.path().is_file() || names.len() >= SESSION_FILES_MAX {
            return Ok(0);
        }
        names.push(name);
    }
    names.sort();
    let mut files = Vec::with_capacity(names.len());
    for name in names {
        let path = directory.join(&name);
        let digest = store.file_digest(&path)?;
        let bytes = fs::metadata(&path).map_err(io_at(&path))?.len();
        let blob = store.layout.blob(&digest);
        if !blob.is_file() {
            let parent = blob.parent().expect("blob has a parent");
            fs::create_dir_all(parent).map_err(io_at(parent))?;
            let temporary = store.layout.tmp().join(temporary_name("incremental"));
            fs::copy(&path, &temporary).map_err(io_at(&path))?;
            fs::set_permissions(&temporary, fs::Permissions::from_mode(0o444)).map_err(io_at(&temporary))?;
            fs::rename(&temporary, &blob).map_err(io_at(&blob))?;
        }
        files.push((name, digest, bytes));
    }
    let count = files.len();
    let record = Record {
        crate_directory: session.crate_directory.clone(),
        session: session.name.clone(),
        lock,
        files,
    };
    write_atomic(&record_path(store, &lineage.key), encode(&record).as_bytes(), 0o644)?;
    Ok(count)
}
