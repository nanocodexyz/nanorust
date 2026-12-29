use nanorust::layout::{LAYOUT_VERSION, Layout};
use nanorust::sha256::{Digest, Sha256};
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub const HASH_STACK_BYTES: usize = 64 * 1024;
#[cfg(target_os = "linux")]
const FICLONE: u64 = 0x4004_9409;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn ioctl(fd: i32, request: u64, ...) -> i32;
}

#[derive(Debug)]
pub enum StoreError {
    Io(PathBuf, io::Error),
    Version(PathBuf, String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreError::Io(path, error) => write!(formatter, "{}: {error}", path.display()),
            StoreError::Version(path, found) => write!(formatter, "{}: store layout {found:?}, expected {LAYOUT_VERSION}", path.display()),
        }
    }
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> StoreError + '_ {
    move |error| StoreError::Io(path.to_path_buf(), error)
}

static TEMPORARY_COUNTER: AtomicU64 = AtomicU64::new(0);
static PROCESS_NONCE: OnceLock<u64> = OnceLock::new();

fn process_nonce() -> u64 {
    *PROCESS_NONCE.get_or_init(|| {
        let mut raw = [0u8; 8];
        if let Ok(mut file) = fs::File::open("/dev/urandom")
            && file.read_exact(&mut raw).is_ok()
        {
            return u64::from_le_bytes(raw);
        }
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0u128, |elapsed| elapsed.as_nanos());
        let addr = (&raw as *const [u8; 8] as usize) as u64;
        let mut x = (nanos as u64) ^ ((nanos >> 64) as u64) ^ addr ^ (u64::from(std::process::id()) << 32);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    })
}

pub fn temporary_name(hint: &str) -> String {
    let count = TEMPORARY_COUNTER.fetch_add(1, Ordering::Relaxed);
    format!(".{hint}.{}.{:016x}.{count}.tmp", std::process::id(), process_nonce())
}

fn create_temp_file(parent: &Path, hint: &str, mode: u32) -> io::Result<(PathBuf, fs::File)> {
    let mut mkdir_attempts = 0u32;
    for _ in 0..16 {
        let temporary = parent.join(temporary_name(hint));
        match fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(&temporary) {
            Ok(file) => return Ok((temporary, file)),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) if error.kind() == io::ErrorKind::NotFound && mkdir_attempts < 3 => {
                mkdir_attempts += 1;
                let _ = fs::create_dir_all(parent);
            }
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::from(io::ErrorKind::AlreadyExists))
}

fn hard_link_unsupported(error: &io::Error) -> bool {
    matches!(error.kind(), io::ErrorKind::PermissionDenied | io::ErrorKind::Unsupported) || error.raw_os_error() == Some(18)
}

fn commit_immutable(temporary: &Path, target: &Path) -> io::Result<()> {
    let mut mkdir_attempts = 0u32;
    loop {
        match fs::hard_link(temporary, target) {
            Ok(()) => {
                let _ = fs::remove_file(temporary);
                return Ok(());
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let _ = fs::remove_file(temporary);
                return Ok(());
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound && mkdir_attempts < 3 => {
                if let Some(parent) = target.parent() {
                    let _ = fs::create_dir_all(parent);
                    mkdir_attempts += 1;
                    continue;
                }
                let _ = fs::remove_file(temporary);
                return Err(error);
            }
            Err(error) if hard_link_unsupported(&error) => match fs::rename(temporary, target) {
                Ok(()) => return Ok(()),
                Err(rename_err) if rename_err.kind() == io::ErrorKind::NotFound && mkdir_attempts < 3 => {
                    if let Some(parent) = target.parent() {
                        let _ = fs::create_dir_all(parent);
                    }
                    match fs::rename(temporary, target) {
                        Ok(()) => return Ok(()),
                        Err(_) => {
                            let _ = fs::remove_file(temporary);
                            return Err(rename_err);
                        }
                    }
                }
                Err(err) => {
                    let _ = fs::remove_file(temporary);
                    return Err(err);
                }
            },
            Err(error) => {
                let _ = fs::remove_file(temporary);
                return Err(error);
            }
        }
    }
}

pub fn write_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
    let parent = path.parent().expect("atomic write target has a parent");
    let (temporary, mut file) = create_temp_file(parent, "write", mode).map_err(io_at(path))?;
    let result = (|| {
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

fn write_immutable_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
    let parent = path.parent().expect("atomic write target has a parent");
    let (temporary, mut file) = create_temp_file(parent, "write", mode).map_err(io_at(path))?;
    let write_res = (|| {
        file.write_all(bytes)?;
        file.set_permissions(fs::Permissions::from_mode(mode))?;
        Ok(())
    })();
    drop(file);
    if let Err(error) = write_res {
        let _ = fs::remove_file(&temporary);
        return Err(io_at(path)(error));
    }
    commit_immutable(&temporary, path).map_err(io_at(path))
}

fn hash_reader(mut reader: impl Read) -> io::Result<(Digest, u64)> {
    let mut hasher = Sha256::new();
    let mut buffer = [0u8; HASH_STACK_BYTES];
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

fn file_starts_with_lz4(file: &mut fs::File) -> io::Result<bool> {
    use std::io::Seek as _;
    let mut magic = [0u8; 4];
    let n = file.read(&mut magic)?;
    file.seek(io::SeekFrom::Start(0))?;
    Ok(n == 4 && magic == nanorust::lz4::FRAME_MAGIC)
}

pub fn peek_blob_uncompressed_len(path: &Path) -> io::Result<u64> {
    let mut file = fs::File::open(path)?;
    let meta_len = file.metadata()?.len();
    if meta_len < nanorust::lz4::FRAME_MAGIC.len() as u64 {
        return Ok(meta_len);
    }
    let mut head = [0u8; nanorust::lz4::FRAME_HEADER_BYTES];
    let n = file.read(&mut head)?;
    if n >= 4 && head[..4] == nanorust::lz4::FRAME_MAGIC {
        if n < nanorust::lz4::FRAME_HEADER_BYTES {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "truncated lz4 blob header"));
        }
        nanorust::lz4::peek_uncompressed_len(&head).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))
    } else {
        Ok(meta_len)
    }
}

pub fn hash_blob_file(path: &Path) -> io::Result<(Digest, u64)> {
    let mut file = fs::File::open(path)?;
    if file_starts_with_lz4(&mut file)? {
        let mut frame = Vec::new();
        file.read_to_end(&mut frame)?;
        let decoded = nanorust::lz4::decompress_frame(&frame).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
        Ok((nanorust::sha256::digest(&decoded), decoded.len() as u64))
    } else {
        hash_reader(file)
    }
}

#[cfg(target_os = "linux")]
fn try_reflink(source: &fs::File, src_dev: u64, destination: &fs::File) -> bool {
    use std::cell::{Cell, LazyCell};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::MetadataExt;

    thread_local! {
        static UNSUPPORTED: Cell<Option<(u64, u64)>> = const { Cell::new(None) };
    }
    let dst_dev = LazyCell::new(|| destination.metadata().ok().map(|meta| meta.dev()));
    if let Some((src, dst)) = UNSUPPORTED.get()
        && src == src_dev
        && *dst_dev == Some(dst)
    {
        return false;
    }
    if unsafe { ioctl(destination.as_raw_fd(), FICLONE, source.as_raw_fd()) } == 0 {
        return true;
    }
    if matches!(io::Error::last_os_error().raw_os_error(), Some(95 | 18 | 22))
        && let Some(dst) = *dst_dev
    {
        UNSUPPORTED.set(Some((src_dev, dst)));
    }
    false
}

#[cfg(target_os = "linux")]
fn copy_blob_atomic(source: &mut fs::File, destination: &Path) -> io::Result<u64> {
    use std::os::unix::fs::MetadataExt;

    let meta = source.metadata()?;
    let parent = destination.parent().expect("restore target has a parent");
    let (temporary, mut dst_file) = create_temp_file(parent, "restore", 0o644)?;
    let result = (|| {
        let len = if try_reflink(source, meta.dev(), &dst_file) {
            meta.len()
        } else {
            io::copy(source, &mut dst_file)?
        };
        dst_file.set_permissions(fs::Permissions::from_mode(0o644))?;
        drop(dst_file);
        fs::rename(&temporary, destination)?;
        Ok(len)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

#[cfg(not(target_os = "linux"))]
fn copy_blob_atomic(source: &mut fs::File, destination: &Path) -> io::Result<u64> {
    let parent = destination.parent().expect("restore target has a parent");
    let (temporary, mut dst_file) = create_temp_file(parent, "restore", 0o644)?;
    let result = (|| {
        let len = io::copy(source, &mut dst_file)?;
        dst_file.set_permissions(fs::Permissions::from_mode(0o644))?;
        drop(dst_file);
        fs::rename(&temporary, destination)?;
        Ok(len)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    result
}

fn materialize_blob_file(source: &Path, destination: &Path) -> io::Result<u64> {
    let mut file = fs::File::open(source)?;
    if file_starts_with_lz4(&mut file)? {
        let mut frame = Vec::new();
        file.read_to_end(&mut frame)?;
        let decoded = nanorust::lz4::decompress_frame(&frame).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
        write_atomic(destination, &decoded, 0o644).map_err(|err| io::Error::other(err.to_string()))?;
        Ok(decoded.len() as u64)
    } else {
        copy_blob_atomic(&mut file, destination)
    }
}

pub struct Store {
    pub layout: Layout,
    stored_delta_bytes: AtomicU64,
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
        Ok(Store {
            layout,
            stored_delta_bytes: AtomicU64::new(0),
        })
    }

    pub fn has_blob(&self, digest: &Digest) -> bool {
        self.layout.blob(digest).is_file()
    }

    pub fn open_blob_fast(&self, digest: &Digest) -> io::Result<fs::File> {
        fs::File::open(self.layout.blob(digest))
    }

    pub fn open_action_fast(&self, key: &Digest) -> io::Result<fs::File> {
        fs::File::open(self.layout.action(key))
    }

    pub fn touch_action(&self, key: &Digest) {
        let path = self.layout.action(key);
        if let Ok(file) = fs::File::open(&path) {
            let _ = file.set_modified(SystemTime::now());
        }
    }

    fn note_stored_bytes(&self, added: u64) {
        if added == 0 {
            return;
        }
        let total = self.stored_delta_bytes.fetch_add(added, Ordering::Relaxed).saturating_add(added);
        let budget = crate::storecmd::store_budget_bytes();
        let threshold = (budget / 20).clamp(64 * 1024 * 1024, 512 * 1024 * 1024);
        if total < threshold {
            return;
        }
        if self.stored_delta_bytes.swap(0, Ordering::Relaxed) >= threshold {
            let _ = crate::storecmd::spawn_bg_gc(&self.layout.root, budget);
        }
    }

    pub fn native_entry_path(&self, key: &str) -> PathBuf {
        let prefix = if key.len() >= 2 { &key[..2] } else { "00" };
        self.layout.root.join("native").join(prefix).join(key)
    }

    pub fn restore_native_entry(&self, key: &str, obj_dst: &Path, nrx_dst: Option<&Path>, rlib_dst: Option<&Path>) -> bool {
        let entry_path = self.native_entry_path(key);
        let Ok(text) = fs::read_to_string(&entry_path) else {
            return false;
        };
        let mut obj_digest = None;
        let mut nrx_digest = None;
        let mut rlib_digest = None;
        for line in text.lines() {
            if let Some(hex) = line.strip_prefix("obj ") {
                obj_digest = Digest::from_hex(hex.trim());
            } else if let Some(hex) = line.strip_prefix("nrx ") {
                nrx_digest = Digest::from_hex(hex.trim());
            } else if let Some(hex) = line.strip_prefix("rlib ") {
                rlib_digest = Digest::from_hex(hex.trim());
            }
        }
        let Some(od) = obj_digest else {
            return false;
        };
        let ob = self.layout.blob(&od);
        if !ob.is_file() || materialize_blob_file(&ob, obj_dst).is_err() {
            return false;
        }
        if let Some(ndst) = nrx_dst {
            let Some(nd) = nrx_digest else {
                return false;
            };
            let nb = self.layout.blob(&nd);
            if !nb.is_file() || materialize_blob_file(&nb, ndst).is_err() {
                return false;
            }
        }
        if let Some(rdst) = rlib_dst {
            let Some(rd) = rlib_digest else {
                return false;
            };
            let rb = self.layout.blob(&rd);
            if !rb.is_file() || materialize_blob_file(&rb, rdst).is_err() {
                return false;
            }
        }
        if let Ok(file) = fs::File::open(&entry_path) {
            let _ = file.set_modified(SystemTime::now());
        }
        true
    }

    pub fn record_native_entry(&self, key: &str, obj_bytes: &[u8], nrx_bytes: Option<&[u8]>, rlib_bytes: Option<&[u8]>) {
        let Ok(od) = self.put_blob_bytes(obj_bytes) else {
            return;
        };
        let mut body = format!("obj {}\n", od.hex());
        if let Some(nrx) = nrx_bytes {
            let Ok(nd) = self.put_blob_bytes(nrx) else {
                return;
            };
            body.push_str(&format!("nrx {}\n", nd.hex()));
        }
        if let Some(rlib) = rlib_bytes {
            let Ok(rd) = self.put_blob_bytes(rlib) else {
                return;
            };
            body.push_str(&format!("rlib {}\n", rd.hex()));
        }
        let entry_path = self.native_entry_path(key);
        let _ = write_atomic(&entry_path, body.as_bytes(), 0o644);
    }

    pub fn put_blob_bytes(&self, bytes: &[u8]) -> Result<Digest, StoreError> {
        let digest = nanorust::sha256::digest(bytes);
        let destination = self.layout.blob(&digest);
        if destination.is_file() {
            return Ok(digest);
        }
        let encoded = nanorust::lz4::maybe_compress(bytes);
        write_immutable_atomic(&destination, &encoded, 0o444)?;
        self.note_stored_bytes(encoded.len() as u64);
        Ok(digest)
    }
}

pub fn read_native_entry_blobs(path: &Path) -> Vec<Digest> {
    let Ok(text) = fs::read_to_string(path) else {
        return Vec::new();
    };
    let mut blobs = Vec::new();
    for line in text.lines() {
        if let Some((_, hex)) = line.split_once(' ')
            && let Some(digest) = Digest::from_hex(hex.trim())
        {
            blobs.push(digest);
        }
    }
    blobs
}
