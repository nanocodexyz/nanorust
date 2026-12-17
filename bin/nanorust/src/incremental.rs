use crate::store::{Store, StoreError, io_at, materialize_blob_file, temporary_name, write_atomic};
use nanorust::sha256::{Digest, Sha256};
use std::fs;
use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime};

pub const SCHEMA: &str = "nanorust-incremental-v1";
pub const SNAPSHOT_MILLIS_MIN: u128 = 1000;
pub const SESSION_FILES_MAX: usize = 65536;
pub const RECORD_BYTES_MAX: u64 = 16 * 1024 * 1024;
pub const SEED_THREADS_MAX: usize = 256;
pub const STAGING_HINT: &str = "nanorust-snapshot";
pub const STAGING_AGE_MAX: Duration = Duration::from_secs(3600);
pub const GC_INTERVAL: Duration = Duration::from_secs(15 * 60);

pub fn ws_remap(ws: &str, cwd: &str, remapped: &str) -> String {
    if Path::new(ws) == Path::new(cwd) {
        format!("-Zremap-cwd-prefix={remapped}")
    } else {
        format!("--remap-path-prefix={ws}={remapped}")
    }
}

pub fn enabled() -> bool {
    std::env::var("NANORUST_INCREMENTAL_STORE").map_or(true, |value| value != "0")
}

fn snapshot_enabled() -> bool {
    match std::env::var("NANORUST_INCREMENTAL_STORE").as_deref() {
        Ok("1") => true,
        Ok("0") => false,
        _ => crate::mirror::from_env(&crate::config::nanorust_home()).is_some(),
    }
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

pub struct Record {
    crate_directory: String,
    session: String,
    lock: String,
    files: Vec<(String, Digest, u64)>,
}

struct Pinned {
    staging: PathBuf,
    crate_directory: String,
    session: String,
    lock: String,
    files: usize,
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
    let clock = Instant::now();
    if !record_path(store, &lineage.key).is_file()
        && lineage.before.is_empty()
        && let Some(mirror) = crate::mirror::from_env(&crate::config::nanorust_home())
    {
        match mirror.pull_incremental(store, &lineage.key) {
            Ok(true) => eprintln!(
                "nanorust: {crate_name}: incremental state fetched from the remote in {}ms",
                clock.elapsed().as_millis()
            ),
            Ok(false) => {}
            Err(error) => eprintln!("nanorust: {crate_name}: incremental fetch skipped: {error}"),
        }
    }
    match seed(store, &lineage) {
        Ok(true) => eprintln!(
            "nanorust: {crate_name}: incremental state seeded from the store in {}ms",
            clock.elapsed().as_millis()
        ),
        Ok(false) => {}
        Err(error) => eprintln!("nanorust: {crate_name}: incremental seed skipped: {error}"),
    }
    prune_matching_crate_dirs(&lineage.directory, &lineage.prefix, None);
    Some(lineage)
}

pub fn finish(lineage: &Lineage, elapsed_millis: u128) {
    if !snapshot_enabled() || elapsed_millis < SNAPSHOT_MILLIS_MIN {
        prune_matching_crate_dirs(&lineage.directory, &lineage.prefix, None);
        return;
    }
    let clock = Instant::now();
    let pinned = match pin(lineage) {
        Ok(Some(pinned)) => pinned,
        Ok(None) => {
            prune_matching_crate_dirs(&lineage.directory, &lineage.prefix, None);
            return;
        }
        Err(error) => {
            prune_matching_crate_dirs(&lineage.directory, &lineage.prefix, None);
            eprintln!("nanorust: incremental snapshot skipped: {error}");
            return;
        }
    };
    prune_superseded_sessions(&lineage.directory.join(&pinned.crate_directory), Some(&pinned.session));
    if !spawn_snapshot(&lineage.key, &pinned) {
        let _ = fs::remove_dir_all(&pinned.staging);
        eprintln!("nanorust: incremental snapshot skipped: cannot start the snapshot process");
        return;
    }
    if std::env::var_os("NANORUST_DEBUG").is_some() {
        eprintln!(
            "nanorust: debug: incremental snapshot of {} ({} files) pinned in {}ms",
            lineage.prefix.trim_end_matches('-'),
            pinned.files,
            clock.elapsed().as_millis()
        );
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

pub fn records_dir(store: &Store) -> PathBuf {
    store.layout.root.join("incremental")
}

pub fn record_path(store: &Store, key: &Digest) -> PathBuf {
    let hex = key.hex();
    records_dir(store).join(&hex[..2]).join(hex)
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

pub fn prune_superseded_sessions(crate_dir: &Path, keep_session: Option<&str>) -> usize {
    let Ok(entries) = fs::read_dir(crate_dir) else {
        return 0;
    };
    let mut finalized_sessions: Vec<(SystemTime, String)> = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with("s-") && name.ends_with("-working") {
            return 0;
        }
        if !finalized(&name) || !entry.path().is_dir() {
            continue;
        }
        let modified = entry
            .metadata()
            .and_then(|metadata| metadata.modified())
            .unwrap_or(SystemTime::UNIX_EPOCH);
        finalized_sessions.push((modified, name));
    }
    if finalized_sessions.len() <= 1 {
        return 0;
    }
    finalized_sessions.sort_by(|left, right| right.0.cmp(&left.0).then(right.1.cmp(&left.1)));
    let keep = keep_session
        .filter(|target| finalized_sessions.iter().any(|(_, name)| name == target))
        .unwrap_or_else(|| finalized_sessions[0].1.as_str())
        .to_string();
    let keep_lock = lock_name(&keep);
    let mut removed = 0usize;
    for (_, name) in finalized_sessions {
        if name == keep {
            continue;
        }
        if fs::remove_dir_all(crate_dir.join(&name)).is_ok() {
            removed += 1;
            if let Some(stale_lock) = lock_name(&name)
                && keep_lock.as_deref() != Some(stale_lock.as_str())
            {
                let _ = fs::remove_file(crate_dir.join(stale_lock));
            }
        }
    }
    removed
}

fn prune_matching_crate_dirs(directory: &Path, prefix: &str, keep_session: Option<&str>) {
    let Ok(entries) = fs::read_dir(directory) else {
        return;
    };
    let mut crate_dirs: Vec<PathBuf> = entries
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with(prefix) && entry.path().is_dir())
        .map(|entry| entry.path())
        .collect();
    crate_dirs.sort();
    for crate_dir in crate_dirs {
        let _ = prune_superseded_sessions(&crate_dir, keep_session);
    }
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

pub fn read_record(path: &Path) -> Option<Record> {
    let metadata = fs::metadata(path).ok()?;
    if metadata.len() > RECORD_BYTES_MAX {
        return None;
    }
    decode(&fs::read_to_string(path).ok()?)
}

pub fn blobs_of(record: &Record) -> Vec<Digest> {
    record.files.iter().map(|(_, digest, _)| *digest).collect()
}

fn copy_parallel(jobs: &[(PathBuf, PathBuf, u64)]) -> Result<(), StoreError> {
    let mut order: Vec<usize> = (0..jobs.len()).collect();
    order.sort_by(|left, right| jobs[*right].2.cmp(&jobs[*left].2).then(left.cmp(right)));
    let threads = crate::noop::max_workers().min(SEED_THREADS_MAX).min(jobs.len().max(1)).max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let failed = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                let (order, next, failed) = (&order, &next, &failed);
                scope.spawn(move || -> Result<(), StoreError> {
                    loop {
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {
                            return Ok(());
                        }
                        let slot = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(&index) = order.get(slot) else {
                            return Ok(());
                        };
                        let (source, destination, bytes) = &jobs[index];
                        if let Err(err) = materialize_blob_file(source, destination).map_err(io_at(destination)) {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            return Err(err);
                        }
                        if let Err(err) = fs::set_permissions(destination, fs::Permissions::from_mode(0o644)).map_err(io_at(destination)) {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            return Err(err);
                        }
                        let length = match fs::metadata(destination).map_err(io_at(destination)) {
                            Ok(meta) => meta.len(),
                            Err(err) => {
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return Err(err);
                            }
                        };
                        if length != *bytes {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            return Err(StoreError::Corrupt(source.clone(), format!("{length} bytes, record says {bytes}")));
                        }
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .map(|worker| worker.join().expect("seed copy worker does not panic"))
            .collect::<Result<Vec<()>, StoreError>>()
            .map(drop)
    })
}

pub fn write_seed_key_if_present(store: &Store, identity: &Identity<'_>, crate_name: &str, incremental: &str, cwd: &str) {
    let lin = lineage(identity, crate_name, incremental, cwd);
    if record_path(store, &lin.key).is_file() {
        let _ = fs::create_dir_all(&lin.directory);
        let key_file = lin.directory.join(format!("{crate_name}.seed-key"));
        let _ = fs::write(&key_file, lin.key.hex().as_bytes());
    }
}

pub fn seed_by_key(store: &Store, key: &Digest, directory: &Path, crate_name: &str) -> Result<bool, StoreError> {
    let lineage = Lineage {
        key: *key,
        directory: directory.to_path_buf(),
        prefix: format!("{crate_name}-"),
        before: Vec::new(),
    };
    seed(store, &lineage)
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
        let jobs: Vec<(PathBuf, PathBuf, u64)> = record
            .files
            .iter()
            .map(|(name, digest, bytes)| (store.layout.blob(digest), session.join(name), *bytes))
            .collect();
        copy_parallel(&jobs)?;
        let lock = staging.join(&record.lock);
        fs::write(&lock, b"").map_err(io_at(&lock))?;
        match fs::rename(&staging, &crate_directory) {
            Ok(()) => Ok(()),
            Err(error)
                if crate_directory.exists() && matches!(error.kind(), io::ErrorKind::AlreadyExists | io::ErrorKind::DirectoryNotEmpty) =>
            {
                let _ = fs::remove_dir_all(&staging);
                Ok(())
            }
            Err(error) => Err(io_at(&crate_directory)(error)),
        }
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(&staging);
    }
    if result.is_ok() {
        let _ = prune_superseded_sessions(&crate_directory, Some(&record.session));
        if let Ok(file) = fs::File::open(&path) {
            let _ = file.set_modified(SystemTime::now());
        }
    }
    result.map(|()| true)
}

fn staging_name(name: &str) -> bool {
    name.starts_with(&format!(".{STAGING_HINT}.")) && name.ends_with(".tmp") && plain_name(name)
}

fn older_than(path: &Path, age: Duration) -> bool {
    fs::symlink_metadata(path)
        .and_then(|metadata| metadata.modified())
        .ok()
        .and_then(|modified| SystemTime::now().duration_since(modified).ok())
        .is_some_and(|elapsed| elapsed >= age)
}

fn sweep_staging(directory: &Path) {
    let Ok(entries) = fs::read_dir(directory) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if staging_name(&name) && older_than(&entry.path(), STAGING_AGE_MAX) {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

fn pin(lineage: &Lineage) -> Result<Option<Pinned>, StoreError> {
    let after = sessions(&lineage.directory, &lineage.prefix);
    let changed: Vec<&Session> = after.iter().filter(|session| !lineage.before.contains(session)).collect();
    let [session] = changed.as_slice() else {
        return Ok(None);
    };
    let Some(lock) = lock_name(&session.name) else {
        return Ok(None);
    };
    sweep_staging(&lineage.directory);
    let directory = lineage.directory.join(&session.crate_directory).join(&session.name);
    let staging = lineage.directory.join(temporary_name(STAGING_HINT));
    fs::create_dir(&staging).map_err(io_at(&staging))?;
    let linked = (|| -> Result<usize, StoreError> {
        let mut files = 0usize;
        for entry in fs::read_dir(&directory).map_err(io_at(&directory))?.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if !plain_name(&name) || !entry.path().is_file() || files >= SESSION_FILES_MAX {
                return Ok(0);
            }
            let destination = staging.join(&name);
            if fs::hard_link(entry.path(), &destination).is_err() {
                fs::copy(entry.path(), &destination).map_err(io_at(&destination))?;
            }
            files += 1;
        }
        Ok(files)
    })();
    match linked {
        Ok(files) if files > 0 => Ok(Some(Pinned {
            staging,
            crate_directory: session.crate_directory.clone(),
            session: session.name.clone(),
            lock,
            files,
        })),
        Ok(_) => {
            let _ = fs::remove_dir_all(&staging);
            Ok(None)
        }
        Err(error) => {
            let _ = fs::remove_dir_all(&staging);
            Err(error)
        }
    }
}

fn spawn_snapshot(key: &Digest, pinned: &Pinned) -> bool {
    let Ok(exe) = std::env::current_exe() else { return false };
    let Some(staging) = pinned.staging.to_str() else { return false };
    use std::os::unix::process::CommandExt;
    std::process::Command::new(exe)
        .args([
            "__incremental-snapshot",
            &key.hex(),
            staging,
            &pinned.crate_directory,
            &pinned.session,
            &pinned.lock,
        ])
        .env_remove("NANORUST_WRAPPER")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .process_group(0)
        .spawn()
        .is_ok()
}

pub fn run_snapshot(args: &[String]) -> i32 {
    let [key, staging, crate_directory, session, lock] = args else {
        return 2;
    };
    let staging = PathBuf::from(staging);
    let staged = staging.file_name().and_then(|name| name.to_str()).is_some_and(staging_name);
    let Some(key) = Digest::from_hex(key).filter(|_| staged) else {
        return 2;
    };
    if !plain_name(crate_directory) || !finalized(session) || !plain_name(session) || !plain_name(lock) {
        let _ = fs::remove_dir_all(&staging);
        return 2;
    }
    let config = crate::config::Config::from_env();
    let store = config.store.as_deref().map(Store::open);
    let code = match &store {
        Some(Ok(store)) => match store_session(store, &key, &staging, crate_directory, session, lock) {
            Ok(_) => {
                push_remote(store, &key);
                0
            }
            Err(_) => 1,
        },
        _ => 1,
    };
    let _ = fs::remove_dir_all(&staging);
    if let Some(Ok(store)) = &store {
        collect_garbage(store);
    }
    code
}

fn store_session(
    store: &Store,
    key: &Digest,
    directory: &Path,
    crate_directory: &str,
    session: &str,
    lock: &str,
) -> Result<usize, StoreError> {
    let mut names: Vec<String> = Vec::new();
    for entry in fs::read_dir(directory).map_err(io_at(directory))?.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if !plain_name(&name) || !entry.path().is_file() || names.len() >= SESSION_FILES_MAX {
            return Ok(0);
        }
        names.push(name);
    }
    names.sort();
    let ingest_one = |name: &str| -> Result<(String, Digest, u64), StoreError> {
        let path = directory.join(name);
        let meta = fs::metadata(&path).map_err(io_at(&path))?;
        let digest = store.file_digest_with_meta(&path, &meta)?;
        let bytes = meta.len();
        store.store_file_as_blob(&path, &digest, bytes, false)?;
        Ok((name.to_string(), digest, bytes))
    };
    let files: Vec<(String, Digest, u64)> = if names.len() <= 8 {
        let mut out = Vec::with_capacity(names.len());
        for name in &names {
            out.push(ingest_one(name)?);
        }
        out
    } else {
        let workers = crate::noop::max_workers().min(2).min(names.len());
        let next = std::sync::atomic::AtomicUsize::new(0);
        let failed = std::sync::atomic::AtomicBool::new(false);
        let first_err: std::sync::Mutex<Option<StoreError>> = std::sync::Mutex::new(None);
        let parts: Vec<Vec<(String, Digest, u64)>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for _ in 0..workers {
                let (names, next, failed, first_err, ingest_one) = (&names, &next, &failed, &first_err, &ingest_one);
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {
                            return local;
                        }
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(name) = names.get(idx) else {
                            return local;
                        };
                        match ingest_one(name) {
                            Ok(entry) => local.push(entry),
                            Err(err) => {
                                if let Ok(mut slot) = first_err.lock()
                                    && slot.is_none()
                                {
                                    *slot = Some(err);
                                }
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return local;
                            }
                        }
                    }
                }));
            }
            let mut all = Vec::with_capacity(workers);
            for h in handles {
                if let Ok(part) = h.join() {
                    all.push(part);
                }
            }
            all
        });
        if failed.load(std::sync::atomic::Ordering::Relaxed)
            && let Some(err) = first_err.into_inner().ok().flatten()
        {
            return Err(err);
        }
        let mut out = Vec::with_capacity(names.len());
        for part in parts {
            out.extend(part);
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    };
    let count = files.len();
    let record = Record {
        crate_directory: crate_directory.to_string(),
        session: session.to_string(),
        lock: lock.to_string(),
        files,
    };
    write_atomic(&record_path(store, key), encode(&record).as_bytes(), 0o644)?;
    Ok(count)
}

pub const PUSH_INTERVAL: Duration = Duration::from_secs(30 * 60);

fn push_remote(store: &Store, key: &Digest) {
    if std::env::var("NANORUST_REMOTE_PUSH").is_ok_and(|value| value == "0") {
        return;
    }
    let Some(mirror) = crate::mirror::from_env(&crate::config::nanorust_home()) else {
        return;
    };
    let stamp = record_path(store, key).with_extension("pushed");
    if fs::metadata(&stamp).is_ok() && !older_than(&stamp, PUSH_INTERVAL) {
        return;
    }
    if mirror.push_incremental(store, key).is_ok() {
        let _ = write_atomic(&stamp, b"", 0o644);
    }
}

fn collect_garbage(store: &Store) {
    let directory = records_dir(store);
    let stamp = directory.join("gc-stamp");
    if fs::metadata(&stamp).is_ok() && !older_than(&stamp, GC_INTERVAL) {
        return;
    }
    let limit = crate::storecmd::store_budget_bytes();
    if crate::storecmd::spawn_bg_gc(&store.layout.root, limit) {
        let _ = write_atomic(&stamp, b"", 0o644);
    }
}
