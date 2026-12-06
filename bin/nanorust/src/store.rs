use nanorust::key::{Action, Manifest};
use nanorust::layout::{LAYOUT_VERSION, Layout};
use nanorust::sha256::{Digest, Sha256};
use std::fmt;
use std::fs;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const HASH_CHUNK_BYTES: usize = 1024 * 1024;
pub const STAT_SETTLED: Duration = Duration::from_secs(2);
pub const MANIFESTS_PER_KEY_MAX: usize = 64;
pub const WS_ALIAS_HEX: usize = 32;
pub const WS_SENTINEL_TAG: &str = "________________________________";

pub fn bmh_table(needle: &[u8]) -> [usize; 256] {
    let len = needle.len();
    assert!(len > 0);
    let mut table = [len; 256];
    let last = len - 1;
    let mut index = 0usize;
    while index < last {
        table[usize::from(needle[index])] = last - index;
        index += 1;
    }
    table
}

pub fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    let len = needle.len();
    let last = len - 1;
    let last_byte = needle[last];
    let table = bmh_table(needle);
    let mut pos = 0usize;
    let limit = haystack.len() - len;
    while pos <= limit {
        let byte = haystack[pos + last];
        if byte == last_byte && &haystack[pos..pos + len] == needle {
            return true;
        }
        pos += table[usize::from(byte)];
    }
    false
}

pub fn replace_fixed_offsets(haystack: &mut [u8], from: &[u8], to: &[u8], base: u64, offsets: &mut Vec<u64>) -> usize {
    assert_eq!(from.len(), to.len());
    if from.is_empty() || haystack.len() < from.len() {
        return 0;
    }
    let len = from.len();
    let last = len - 1;
    let last_byte = from[last];
    let table = bmh_table(from);
    let mut pos = 0usize;
    let limit = haystack.len() - len;
    let mut count = 0usize;
    while pos <= limit {
        let byte = haystack[pos + last];
        if byte == last_byte && &haystack[pos..pos + len] == from {
            haystack[pos..pos + len].copy_from_slice(to);
            offsets.push(base + pos as u64);
            count += 1;
            pos += len;
        } else {
            pos += table[usize::from(byte)];
        }
    }
    count
}

pub fn replace_bytes(haystack: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    if from.is_empty() || haystack.len() < from.len() || !contains_bytes(haystack, from) {
        return haystack.to_vec();
    }
    let len = from.len();
    let last = len - 1;
    let last_byte = from[last];
    let table = bmh_table(from);
    let mut out = Vec::with_capacity(haystack.len());
    let mut pos = 0usize;
    let mut copied = 0usize;
    let limit = haystack.len() - len;
    while pos <= limit {
        let byte = haystack[pos + last];
        if byte == last_byte && &haystack[pos..pos + len] == from {
            out.extend_from_slice(&haystack[copied..pos]);
            out.extend_from_slice(to);
            pos += len;
            copied = pos;
        } else {
            pos += table[usize::from(byte)];
        }
    }
    out.extend_from_slice(&haystack[copied..]);
    out
}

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

    pub fn ws_alias_allowed(&self, ws: &str, target: Option<&str>) -> bool {
        let root = nanorust::roots::plain(&self.layout.root.to_string_lossy());
        if !root.starts_with('/') || nanorust::derive::under(&root, ws) {
            return false;
        }
        if let Some(target) = target
            && nanorust::derive::under(&root, target)
        {
            return false;
        }
        true
    }

    pub fn ws_alias_path(&self, ws: &str) -> String {
        let root = nanorust::roots::plain(&self.layout.root.to_string_lossy());
        let plain_ws = nanorust::roots::plain(ws);
        let hex = nanorust::sha256::digest(plain_ws.as_bytes()).hex();
        format!("{root}/links/{}", &hex[..WS_ALIAS_HEX])
    }

    pub fn ws_sentinel(&self) -> String {
        let root = nanorust::roots::plain(&self.layout.root.to_string_lossy());
        format!("{root}/links/{WS_SENTINEL_TAG}")
    }

    pub fn ensure_ws_alias(&self, ws: &str) -> Result<String, StoreError> {
        let plain_ws = nanorust::roots::plain(ws);
        let alias = self.ws_alias_path(&plain_ws);
        let link = Path::new(&alias);
        if fs::read_link(link).ok().as_deref() == Some(Path::new(&plain_ws)) {
            return Ok(alias);
        }
        let links = self.layout.links();
        fs::create_dir_all(&links).map_err(io_at(&links))?;
        let temporary = links.join(temporary_name("link"));
        if let Err(error) = std::os::unix::fs::symlink(&plain_ws, &temporary) {
            let _ = fs::remove_file(&temporary);
            if fs::read_link(link).ok().as_deref() == Some(Path::new(&plain_ws)) {
                return Ok(alias);
            }
            return Err(io_at(link)(error));
        }
        if let Err(error) = fs::rename(&temporary, link) {
            let _ = fs::remove_file(&temporary);
            if fs::read_link(link).ok().as_deref() == Some(Path::new(&plain_ws)) {
                return Ok(alias);
            }
            return Err(io_at(link)(error));
        }
        Ok(alias)
    }

    pub fn write_offsets(&self, digest: &Digest, offsets: &[u64]) -> Result<(), StoreError> {
        assert!(!offsets.is_empty());
        assert!(offsets.windows(2).all(|pair| pair[0] < pair[1]));
        let path = self.layout.offsets(digest);
        if path.is_file() {
            return Ok(());
        }
        let mut bytes = Vec::with_capacity(offsets.len() * 8);
        for &offset in offsets {
            bytes.extend_from_slice(&offset.to_le_bytes());
        }
        write_atomic(&path, &bytes, 0o444)
    }

    pub fn read_offsets(&self, digest: &Digest) -> Option<Vec<u64>> {
        let bytes = fs::read(self.layout.offsets(digest)).ok()?;
        if bytes.is_empty() || bytes.len() % 8 != 0 {
            return None;
        }
        let mut offsets = Vec::with_capacity(bytes.len() / 8);
        for chunk in bytes.as_chunks::<8>().0 {
            offsets.push(u64::from_le_bytes(*chunk));
        }
        Some(offsets)
    }

    pub fn note_written_relocated(&self, path: &Path, digest: &Digest, alias: &str) {
        if let Ok(metadata) = fs::metadata(path) {
            let record = self.layout.stat_relocated(metadata.dev(), metadata.ino());
            let tag = nanorust::sha256::digest(alias.as_bytes()).hex();
            let stamp = format!("{} {} {}", metadata.size(), mtime_nanos(&metadata), &tag[..16]);
            let _ = write_atomic(
                &record,
                format!(
                    "{stamp} {}
",
                    digest.hex()
                )
                .as_bytes(),
                0o644,
            );
        }
    }

    pub fn file_digest_relocating(&self, path: &Path, alias: &str) -> Result<Digest, StoreError> {
        let metadata = fs::metadata(path).map_err(io_at(path))?;
        let record = self.layout.stat_relocated(metadata.dev(), metadata.ino());
        let tag = nanorust::sha256::digest(alias.as_bytes()).hex();
        let stamp = format!("{} {} {}", metadata.size(), mtime_nanos(&metadata), &tag[..16]);
        if let Ok(text) = fs::read_to_string(&record)
            && let Some((seen, digest)) = text.trim_end().rsplit_once(' ')
            && seen == stamp
            && let Some(digest) = Digest::from_hex(digest)
        {
            return Ok(digest);
        }
        let sentinel = self.ws_sentinel();
        let from = alias.as_bytes();
        let to = sentinel.as_bytes();
        assert_eq!(from.len(), to.len());
        let mut file = fs::File::open(path).map_err(io_at(path))?;
        let mut hasher = Sha256::new();
        let keep_max = from.len().saturating_sub(1);
        let mut window: Vec<u8> = Vec::with_capacity(HASH_CHUNK_BYTES + keep_max);
        let mut buffer = vec![0u8; HASH_CHUNK_BYTES];
        let mut emitted = 0u64;
        let mut scratch = Vec::new();
        loop {
            let read = file.read(&mut buffer).map_err(io_at(path))?;
            if read == 0 {
                break;
            }
            window.extend_from_slice(&buffer[..read]);
            scratch.clear();
            replace_fixed_offsets(&mut window, from, to, emitted, &mut scratch);
            if window.len() > keep_max {
                let flush = window.len() - keep_max;
                hasher.update(&window[..flush]);
                emitted += flush as u64;
                window.drain(..flush);
            }
        }
        if !window.is_empty() {
            hasher.update(&window);
            emitted += window.len() as u64;
        }
        let digest = hasher.finish();
        let after = fs::metadata(path).map_err(io_at(path))?;
        let settled = metadata
            .modified()
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age >= STAT_SETTLED);
        if emitted == metadata.size() && after.size() == metadata.size() && mtime_nanos(&after) == mtime_nanos(&metadata) && settled {
            let _ = write_atomic(
                &record,
                format!(
                    "{stamp} {}
",
                    digest.hex()
                )
                .as_bytes(),
                0o644,
            );
        }
        Ok(digest)
    }

    pub fn ingest_relocating(
        &self,
        path: &Path,
        roots: &nanorust::roots::Roots,
        held: &mut [bool; 4],
        alias: Option<&str>,
    ) -> Result<(Digest, u64), StoreError> {
        let temporary = self.layout.tmp().join(temporary_name("ingest"));
        let sentinel = self.ws_sentinel();
        let result = (|| -> Result<(Digest, u64, Vec<u64>), StoreError> {
            let mut input = fs::File::open(path).map_err(io_at(path))?;
            let mut output = fs::File::create(&temporary).map_err(io_at(&temporary))?;
            let mut hasher = Sha256::new();
            let alias_bytes = alias.map(str::as_bytes);
            let sentinel_bytes = sentinel.as_bytes();
            if let Some(from) = alias_bytes {
                assert_eq!(from.len(), sentinel_bytes.len());
            }
            let overlap = nanorust::roots::ROOT_BYTES_MAX.max(alias_bytes.map_or(0, <[u8]>::len));
            let keep_max = overlap.saturating_sub(1);
            let mut window: Vec<u8> = Vec::with_capacity(HASH_CHUNK_BYTES + overlap);
            let mut buffer = vec![0u8; HASH_CHUNK_BYTES];
            let mut emitted = 0u64;
            let mut offsets: Vec<u64> = Vec::new();
            loop {
                let read = input.read(&mut buffer).map_err(io_at(path))?;
                if read == 0 {
                    break;
                }
                window.extend_from_slice(&buffer[..read]);
                if let Some(from) = alias_bytes {
                    replace_fixed_offsets(&mut window, from, sentinel_bytes, emitted, &mut offsets);
                }
                roots.held_in(&window, held);
                if window.len() > keep_max {
                    let flush = window.len() - keep_max;
                    hasher.update(&window[..flush]);
                    output.write_all(&window[..flush]).map_err(io_at(&temporary))?;
                    emitted += flush as u64;
                    window.drain(..flush);
                }
            }
            if !window.is_empty() {
                hasher.update(&window);
                output.write_all(&window).map_err(io_at(&temporary))?;
                emitted += window.len() as u64;
            }
            drop(output);
            let digest = hasher.finish();
            if !offsets.is_empty() {
                self.write_offsets(&digest, &offsets)?;
            }
            let blob = self.layout.blob(&digest);
            if blob.is_file() {
                let _ = fs::remove_file(&temporary);
            } else {
                fs::set_permissions(&temporary, fs::Permissions::from_mode(0o444)).map_err(io_at(&temporary))?;
                let parent = blob.parent().expect("blob has a parent");
                fs::create_dir_all(parent).map_err(io_at(parent))?;
                fs::rename(&temporary, &blob).map_err(io_at(&blob))?;
            }
            Ok((digest, emitted, offsets))
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        let (digest, total, offsets) = result?;
        if let Some(alias) = alias {
            self.note_written_relocated(path, &digest, alias);
        }
        if offsets.is_empty() {
            self.note_written(path, &digest);
        }
        Ok((digest, total))
    }

    pub fn ingest_worktree_output(
        &self,
        path: &Path,
        ws_needle: &[u8],
        target_needle: &[u8],
        alias: Option<&str>,
    ) -> Result<(Digest, bool), String> {
        let temporary = self.layout.tmp().join(temporary_name("wt-ingest"));
        let sentinel = self.ws_sentinel();
        let result = (|| -> Result<(Digest, bool), String> {
            let mut input = fs::File::open(path).map_err(|error| format!("{}: {error}", path.display()))?;
            let mut output = fs::File::create(&temporary).map_err(|error| format!("{}: {error}", temporary.display()))?;
            let mut hasher = Sha256::new();
            let alias_bytes = alias.map(str::as_bytes);
            let sentinel_bytes = sentinel.as_bytes();
            if let Some(from) = alias_bytes {
                assert_eq!(from.len(), sentinel_bytes.len());
            }
            let overlap = ws_needle.len().max(target_needle.len()).max(alias_bytes.map_or(0, <[u8]>::len));
            let keep_max = overlap.saturating_sub(1);
            let mut window: Vec<u8> = Vec::with_capacity(HASH_CHUNK_BYTES + overlap);
            let mut buffer = vec![0u8; HASH_CHUNK_BYTES];
            let mut emitted = 0u64;
            let mut offsets: Vec<u64> = Vec::new();
            loop {
                let read = input.read(&mut buffer).map_err(|error| error.to_string())?;
                if read == 0 {
                    break;
                }
                window.extend_from_slice(&buffer[..read]);
                if let Some(from) = alias_bytes {
                    replace_fixed_offsets(&mut window, from, sentinel_bytes, emitted, &mut offsets);
                }
                if contains_bytes(&window, ws_needle) || contains_bytes(&window, target_needle) {
                    return Err(format!("{} holds the workspace or target path", path.display()));
                }
                if window.len() > keep_max {
                    let flush = window.len() - keep_max;
                    hasher.update(&window[..flush]);
                    output.write_all(&window[..flush]).map_err(|error| error.to_string())?;
                    emitted += flush as u64;
                    window.drain(..flush);
                }
            }
            if !window.is_empty() {
                hasher.update(&window);
                output.write_all(&window).map_err(|error| error.to_string())?;
            }
            drop(output);
            let digest = hasher.finish();
            let relocated = !offsets.is_empty();
            if relocated {
                self.write_offsets(&digest, &offsets).map_err(|error| error.to_string())?;
            }
            let blob = self.layout.blob(&digest);
            if blob.is_file() {
                let _ = fs::remove_file(&temporary);
            } else {
                fs::set_permissions(&temporary, fs::Permissions::from_mode(0o444)).map_err(|error| error.to_string())?;
                let parent = blob.parent().expect("blob has a parent");
                fs::create_dir_all(parent).map_err(|error| error.to_string())?;
                fs::rename(&temporary, &blob).map_err(|error| error.to_string())?;
            }
            Ok((digest, relocated))
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        result
    }

    pub fn restore_blob_for_ws(
        &self,
        digest: &Digest,
        bytes: u64,
        destination: &Path,
        executable: bool,
        ws: Option<&str>,
    ) -> Result<(), StoreError> {
        let Some(offsets) = self.read_offsets(digest) else {
            self.restore_blob(digest, bytes, destination, executable)?;
            if let Some(ws) = ws
                && self.ws_alias_allowed(ws, None)
            {
                let alias = self.ws_alias_path(ws);
                self.note_written_relocated(destination, digest, &alias);
            }
            return Ok(());
        };
        let Some(ws) = ws.filter(|ws| self.ws_alias_allowed(ws, None)) else {
            return Err(StoreError::Corrupt(
                self.layout.blob(digest),
                "relocated blob requires a workspace root".to_string(),
            ));
        };
        let alias = self.ensure_ws_alias(ws)?;
        let sentinel = self.ws_sentinel();
        if alias.len() != sentinel.len() {
            return Err(StoreError::Corrupt(
                self.layout.blob(digest),
                "workspace alias length mismatch".to_string(),
            ));
        }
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
            fs::set_permissions(&temporary, fs::Permissions::from_mode(0o644))?;
            let mut file = fs::OpenOptions::new().read(true).write(true).open(&temporary)?;
            let mut probe = vec![0u8; sentinel.len()];
            for offset in offsets {
                file.seek(SeekFrom::Start(offset))?;
                file.read_exact(&mut probe)?;
                if probe.as_slice() != sentinel.as_bytes() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("relocation offset {offset} does not hold sentinel"),
                    ));
                }
                file.seek(SeekFrom::Start(offset))?;
                file.write_all(alias.as_bytes())?;
            }
            drop(file);
            fs::set_permissions(&temporary, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 }))?;
            fs::rename(&temporary, destination)
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        result.map_err(io_at(&source))?;
        self.note_written_relocated(destination, digest, &alias);
        Ok(())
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
        if let Ok(file) = fs::File::open(&path) {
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
            if let Ok(file) = fs::File::open(&path) {
                let _ = file.set_modified(SystemTime::now());
            }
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
