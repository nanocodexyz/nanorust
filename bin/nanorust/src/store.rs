use nanorust::key::{Action, Manifest};
use nanorust::layout::{LAYOUT_VERSION, Layout};
use nanorust::sha256::{Digest, Sha256};
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const HASH_CHUNK_BYTES: usize = 1024 * 1024;
pub const STAT_SETTLED: Duration = Duration::from_secs(2);
pub const MANIFESTS_PER_KEY_MAX: usize = 64;

#[derive(Debug)]
pub enum StoreError {
    Io(PathBuf, io::Error),
    Corrupt(PathBuf, String),
    Version(PathBuf, String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreError::Io(path, error) => write!(formatter, "{}: {error}", path.display()),
            StoreError::Corrupt(path, what) => write!(formatter, "{}: corrupt: {what}", path.display()),
            StoreError::Version(path, found) => write!(formatter, "{}: store layout {found:?}, expected {LAYOUT_VERSION}", path.display()),
        }
    }
}

pub fn io_at(path: &Path) -> impl FnOnce(io::Error) -> StoreError + '_ {
    move |error| StoreError::Io(path.to_path_buf(), error)
}

static TEMPORARY_COUNTER: AtomicU64 = AtomicU64::new(0);

pub fn temporary_name(hint: &str) -> String {
    let count = TEMPORARY_COUNTER.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.subsec_nanos());
    format!(".{hint}.{}.{count}.{nanos}.tmp", std::process::id())
}

pub fn write_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
    let parent = path.parent().expect("atomic write target has a parent");
    fs::create_dir_all(parent).map_err(io_at(parent))?;
    let temporary = parent.join(temporary_name("write"));
    let result = (|| {
        let mut file = fs::File::create(&temporary)?;
        file.write_all(bytes)?;
        file.set_permissions(fs::Permissions::from_mode(mode))?;
        drop(file);
        fs::rename(&temporary, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result.map_err(io_at(path))
}

pub fn hash_reader(mut reader: impl Read) -> io::Result<(Digest, u64)> {
    let mut hasher = Sha256::new();
    let mut buffer = vec![0u8; HASH_CHUNK_BYTES];
    let mut total = 0u64;
    loop {
        let read = reader.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        total += read as u64;
        hasher.update(&buffer[..read]);
    }
    Ok((hasher.finish(), total))
}

pub fn mtime_nanos(metadata: &fs::Metadata) -> i128 {
    i128::from(metadata.mtime()) * 1_000_000_000 + i128::from(metadata.mtime_nsec())
}

pub struct Store {
    pub layout: Layout,
}

impl Store {
    pub fn open(root: &Path) -> Result<Store, StoreError> {
        let layout = Layout::new(root);
        let version = layout.version_file();
        match fs::read_to_string(&version) {
            Ok(text) if text.trim() == LAYOUT_VERSION => {}
            Ok(text) => return Err(StoreError::Version(version, text.trim().to_string())),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                fs::create_dir_all(root).map_err(io_at(root))?;
                write_atomic(&version, format!("{LAYOUT_VERSION}\n").as_bytes(), 0o644)?;
            }
            Err(error) => return Err(StoreError::Io(version, error)),
        }
        let tmp = layout.tmp();
        fs::create_dir_all(&tmp).map_err(io_at(&tmp))?;
        Ok(Store { layout })
    }

    pub fn file_digest(&self, path: &Path) -> Result<Digest, StoreError> {
        let metadata = fs::metadata(path).map_err(io_at(path))?;
        let record = self.layout.stat(metadata.dev(), metadata.ino());
        let stamp = format!("{} {}", metadata.size(), mtime_nanos(&metadata));
        if let Ok(text) = fs::read_to_string(&record)
            && let Some((seen, digest)) = text.trim_end().rsplit_once(' ')
            && seen == stamp
            && let Some(digest) = Digest::from_hex(digest)
        {
            return Ok(digest);
        }
        let file = fs::File::open(path).map_err(io_at(path))?;
        let (digest, bytes) = hash_reader(file).map_err(io_at(path))?;
        let after = fs::metadata(path).map_err(io_at(path))?;
        let settled = metadata
            .modified()
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age >= STAT_SETTLED);
        if bytes == metadata.size() && after.size() == metadata.size() && mtime_nanos(&after) == mtime_nanos(&metadata) && settled {
            let _ = write_atomic(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
        }
        Ok(digest)
    }

    pub fn note_written(&self, path: &Path, digest: &Digest) {
        if let Ok(metadata) = fs::metadata(path) {
            let record = self.layout.stat(metadata.dev(), metadata.ino());
            let stamp = format!("{} {}", metadata.size(), mtime_nanos(&metadata));
            let _ = write_atomic(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
        }
    }

    pub fn has_blob(&self, digest: &Digest) -> bool {
        self.layout.blob(digest).is_file()
    }

    pub fn put_blob(&self, bytes: &[u8]) -> Result<Digest, StoreError> {
        let digest = nanorust::sha256::digest(bytes);
        let path = self.layout.blob(&digest);
        if !path.is_file() {
            write_atomic(&path, bytes, 0o444)?;
        }
        Ok(digest)
    }

    pub fn ingest(&self, path: &Path, roots: &nanorust::roots::Roots, held: &mut [bool; 4]) -> Result<(Digest, u64), StoreError> {
        let temporary = self.layout.tmp().join(temporary_name("ingest"));
        let result = (|| -> Result<(Digest, u64), StoreError> {
            fs::copy(path, &temporary).map_err(io_at(path))?;
            let mut file = fs::File::open(&temporary).map_err(io_at(&temporary))?;
            let mut hasher = Sha256::new();
            let overlap = nanorust::roots::ROOT_BYTES_MAX;
            let mut window: Vec<u8> = Vec::with_capacity(HASH_CHUNK_BYTES + overlap);
            let mut buffer = vec![0u8; HASH_CHUNK_BYTES];
            let mut total = 0u64;
            loop {
                let read = file.read(&mut buffer).map_err(io_at(&temporary))?;
                if read == 0 {
                    break;
                }
                total += read as u64;
                hasher.update(&buffer[..read]);
                window.extend_from_slice(&buffer[..read]);
                roots.held_in(&window, held);
                let keep = window.len().min(overlap);
                window.drain(..window.len() - keep);
            }
            let digest = hasher.finish();
            let blob = self.layout.blob(&digest);
            if blob.is_file() {
                let _ = fs::remove_file(&temporary);
            } else {
                fs::set_permissions(&temporary, fs::Permissions::from_mode(0o444)).map_err(io_at(&temporary))?;
                let parent = blob.parent().expect("blob has a parent");
                fs::create_dir_all(parent).map_err(io_at(parent))?;
                fs::rename(&temporary, &blob).map_err(io_at(&blob))?;
            }
            Ok((digest, total))
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        let (digest, total) = result?;
        self.note_written(path, &digest);
        Ok((digest, total))
    }

    pub fn read_blob(&self, digest: &Digest) -> Result<Vec<u8>, StoreError> {
        let path = self.layout.blob(digest);
        fs::read(&path).map_err(io_at(&path))
    }

    pub fn restore_blob(&self, digest: &Digest, bytes: u64, destination: &Path, executable: bool) -> Result<(), StoreError> {
        let source = self.layout.blob(digest);
        let parent = destination.parent().expect("restore target has a parent");
        let temporary = parent.join(temporary_name("restore"));
        let result = (|| {
            let copied = fs::copy(&source, &temporary)?;
            if copied != bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("blob has {copied} bytes, record says {bytes}"),
                ));
            }
            fs::set_permissions(&temporary, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 }))?;
            fs::rename(&temporary, destination)
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        result.map_err(io_at(&source))?;
        self.note_written(destination, digest);
        Ok(())
    }

    pub fn read_action(&self, key: &Digest) -> Result<Option<Action>, StoreError> {
        let path = self.layout.action(key);
        match fs::read(&path) {
            Ok(bytes) => Action::decode(&bytes)
                .map(Some)
                .map_err(|error| StoreError::Corrupt(path, error.to_string())),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(StoreError::Io(path, error)),
        }
    }

    pub fn touch_action(&self, key: &Digest) {
        let path = self.layout.action(key);
        if let Ok(file) = fs::File::options().append(true).open(&path) {
            let _ = file.set_modified(SystemTime::now());
        }
    }

    pub fn write_action(&self, key: &Digest, action: &Action) -> Result<(), StoreError> {
        write_atomic(&self.layout.action(key), &action.encode(), 0o444)
    }

    pub fn manifests(&self, pre_key: &Digest) -> Vec<(Digest, PathBuf)> {
        let directory = self.layout.manifest_dir(pre_key);
        let mut found: Vec<(SystemTime, Digest, PathBuf)> = match fs::read_dir(&directory) {
            Ok(entries) => entries
                .filter_map(Result::ok)
                .filter_map(|entry| {
                    let digest = Digest::from_hex(entry.file_name().to_str()?)?;
                    let modified = entry.metadata().ok()?.modified().ok()?;
                    Some((modified, digest, entry.path()))
                })
                .collect(),
            Err(_) => Vec::new(),
        };
        found.sort_by(|left, right| right.0.cmp(&left.0).then(left.1.cmp(&right.1)));
        found
            .into_iter()
            .take(MANIFESTS_PER_KEY_MAX)
            .map(|(_, digest, path)| (digest, path))
            .collect()
    }

    pub fn read_manifest(&self, path: &Path) -> Result<Manifest, StoreError> {
        let text = fs::read_to_string(path).map_err(io_at(path))?;
        Manifest::decode(&text).map_err(|error| StoreError::Corrupt(path.to_path_buf(), error.to_string()))
    }

    pub fn write_manifest(&self, pre_key: &Digest, manifest: &Manifest) -> Result<Digest, StoreError> {
        let text = manifest.encode();
        let digest = nanorust::sha256::digest(text.as_bytes());
        let path = self.layout.manifest(pre_key, &digest);
        if path.is_file() {
            let file = fs::File::options().append(true).open(&path).map_err(io_at(&path))?;
            let _ = file.set_modified(SystemTime::now());
        } else {
            write_atomic(&path, text.as_bytes(), 0o444)?;
        }
        Ok(digest)
    }

    pub fn append_event(&self, line: &str) {
        append_line(&self.layout.events(), line);
    }
}

pub fn append_line(path: &Path, line: &str) {
    assert!(!line.contains('\n'));
    if let Ok(mut file) = fs::File::options().create(true).append(true).open(path) {
        let _ = file.write_all(format!("{line}\n").as_bytes());
    }
}
