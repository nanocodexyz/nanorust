use nanorust::key::{Action, Manifest};
use nanorust::layout::{LAYOUT_VERSION, Layout};
use nanorust::sha256::{Digest, Sha256};
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const HASH_CHUNK_BYTES: usize = 1024 * 1024;
pub const HASH_STACK_BYTES: usize = 64 * 1024;
#[cfg(target_os = "linux")]
pub const PARALLEL_COPY_MIN_BYTES: u64 = 4 * 1024 * 1024;
#[cfg(target_os = "linux")]
pub const PARALLEL_COPY_SLICE_BYTES: usize = 8 * 1024 * 1024;
pub const PARALLEL_COPY_THREADS_MAX: usize = 256;
pub const STAT_SETTLED: Duration = Duration::from_secs(2);
pub const MANIFESTS_PER_KEY_MAX: usize = 64;
pub const WS_ALIAS_HEX: usize = 32;
pub const WS_SENTINEL_TAG: &str = "________________________________";
pub const BLOB_COMPRESS_IN_MEM_MAX_BYTES: u64 = 64 * 1024 * 1024;
#[cfg(target_os = "linux")]
const RLIB_RMETA_STAT_AUX: u64 = 0x524d_4554_415f_0001;

#[cfg(target_os = "linux")]
const PROT_READ: i32 = 1;
#[cfg(target_os = "linux")]
const PROT_WRITE: i32 = 2;
#[cfg(target_os = "linux")]
const MAP_SHARED: i32 = 1;
#[cfg(target_os = "linux")]
const MAP_PRIVATE: i32 = 2;
#[cfg(target_os = "linux")]
const STAT_TABLE_SLOTS: usize = 32_768;
#[cfg(target_os = "linux")]
const STAT_TABLE_SLOT_WORDS: usize = 16;
#[cfg(target_os = "linux")]
const STAT_TABLE_BYTES: usize = STAT_TABLE_SLOTS * STAT_TABLE_SLOT_WORDS * 8;
#[cfg(target_os = "linux")]
static REFLINK_UNSUPPORTED_DEV: AtomicU64 = AtomicU64::new(u64::MAX);
#[cfg(target_os = "linux")]
const FICLONE: u64 = 0x4004_9409;
#[cfg(target_os = "linux")]
const SEEK_DATA: i32 = 3;
#[cfg(target_os = "linux")]
const SEEK_HOLE: i32 = 4;
#[cfg(target_os = "linux")]
const FALLOC_FL_KEEP_SIZE: i32 = 0x01;
#[cfg(target_os = "linux")]
const FALLOC_FL_PUNCH_HOLE: i32 = 0x02;
#[cfg(target_os = "linux")]
const SPARSE_PUNCH_MIN_FILE_BYTES: u64 = 1024 * 1024;
#[cfg(target_os = "linux")]
const SPARSE_PUNCH_BLOCK_BYTES: usize = 64 * 1024;

#[cfg(target_os = "linux")]
const AT_FDCWD: i32 = -100;
#[cfg(target_os = "linux")]
const O_RDONLY: i32 = 0;
#[cfg(target_os = "linux")]
const O_WRONLY: i32 = 1;
#[cfg(target_os = "linux")]
const O_CREAT: i32 = 0o100;
#[cfg(target_os = "linux")]
const O_EXCL: i32 = 0o200;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_DIRECTORY: i32 = 0o40000;
#[cfg(all(target_os = "linux", not(target_arch = "aarch64")))]
const O_DIRECTORY: i32 = 0o200000;
#[cfg(target_os = "linux")]
const O_CLOEXEC: i32 = 0o2000000;
#[cfg(target_os = "linux")]
const STATX_BASIC_STATS: u32 = 0x0000_07ff;
#[cfg(target_os = "linux")]
pub const EEXIST: i32 = 17;
#[cfg(target_os = "linux")]
const S_IFMT: u16 = 0o170000;
#[cfg(target_os = "linux")]
const S_IFREG: u16 = 0o100000;
#[cfg(target_os = "linux")]
const S_IFDIR: u16 = 0o040000;
#[cfg(target_os = "linux")]
const PARENT_FD_CAP: usize = 64;

#[cfg(target_os = "linux")]
#[repr(C)]
#[derive(Clone, Copy)]
struct StatxTimestamp {
    tv_sec: i64,
    tv_nsec: u32,
    reserved: i32,
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct Statx {
    stx_mask: u32,
    stx_blksize: u32,
    stx_attributes: u64,
    stx_nlink: u32,
    stx_uid: u32,
    stx_gid: u32,
    stx_mode: u16,
    spare0: [u16; 1],
    stx_ino: u64,
    stx_size: u64,
    stx_blocks: u64,
    stx_attributes_mask: u64,
    stx_atime: StatxTimestamp,
    stx_btime: StatxTimestamp,
    stx_ctime: StatxTimestamp,
    stx_mtime: StatxTimestamp,
    stx_rdev_major: u32,
    stx_rdev_minor: u32,
    stx_dev_major: u32,
    stx_dev_minor: u32,
    stx_mnt_id: u64,
    stx_dio_mem_align: u32,
    stx_dio_offset_align: u32,
    spare3: [u64; 12],
}

#[cfg(target_os = "linux")]
const _: () = assert!(std::mem::size_of::<Statx>() == 256);

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
pub struct StatxLite {
    pub mode: u16,
    pub dev: u64,
    pub ino: u64,
    pub size: u64,
    pub mtime_ns: i64,
    pub ctime_ns: i64,
}

#[cfg(target_os = "linux")]
impl StatxLite {
    pub fn is_file(&self) -> bool {
        (self.mode & S_IFMT) == S_IFREG
    }

    pub fn is_dir(&self) -> bool {
        (self.mode & S_IFMT) == S_IFDIR
    }
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn mmap(addr: *mut std::ffi::c_void, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut std::ffi::c_void;
    fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
    fn ioctl(fd: i32, request: u64, ...) -> i32;
    fn copy_file_range(fd_in: i32, off_in: *mut i64, fd_out: i32, off_out: *mut i64, len: usize, flags: u32) -> isize;
    fn pread(fd: i32, buf: *mut std::ffi::c_void, count: usize, offset: i64) -> isize;
    fn pwrite(fd: i32, buf: *const std::ffi::c_void, count: usize, offset: i64) -> isize;
    fn fallocate(fd: i32, mode: i32, offset: i64, len: i64) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
    fn openat(dirfd: i32, pathname: *const std::ffi::c_char, flags: i32, ...) -> i32;
    fn faccessat(dirfd: i32, pathname: *const std::ffi::c_char, mode: i32, flags: i32) -> i32;
    fn linkat(olddirfd: i32, oldpath: *const std::ffi::c_char, newdirfd: i32, newpath: *const std::ffi::c_char, flags: i32) -> i32;
    fn unlinkat(dirfd: i32, pathname: *const std::ffi::c_char, flags: i32) -> i32;
    fn fchmodat(dirfd: i32, pathname: *const std::ffi::c_char, mode: u32, flags: i32) -> i32;
    fn statx(dirfd: i32, pathname: *const std::ffi::c_char, flags: i32, mask: u32, statxbuf: *mut Statx) -> i32;
    fn close(fd: i32) -> i32;
    fn getdents64(fd: i32, dirp: *mut u8, count: usize) -> isize;
}

#[cfg(target_os = "linux")]
pub fn write_blob_rel_cstr(digest: &Digest, out: &mut [u8; 68]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out[0] = HEX[usize::from(digest.0[0] >> 4)];
    out[1] = HEX[usize::from(digest.0[0] & 0x0f)];
    out[2] = b'/';
    let mut idx = 0usize;
    while idx < 32 {
        let b = digest.0[idx];
        out[3 + idx * 2] = HEX[usize::from(b >> 4)];
        out[4 + idx * 2] = HEX[usize::from(b & 0x0f)];
        idx += 1;
    }
    out[67] = 0;
}

#[cfg(target_os = "linux")]
pub struct DirFd(i32);

#[cfg(target_os = "linux")]
impl DirFd {
    pub fn open(path: &Path) -> Option<Self> {
        use std::os::unix::ffi::OsStrExt;
        let bytes = path.as_os_str().as_bytes();
        if bytes.is_empty() || bytes.contains(&0) {
            return None;
        }
        let mut cbuf = Vec::with_capacity(bytes.len() + 1);
        cbuf.extend_from_slice(bytes);
        cbuf.push(0);
        let fd = unsafe {
            openat(
                AT_FDCWD,
                cbuf.as_ptr().cast::<std::ffi::c_char>(),
                O_RDONLY | O_DIRECTORY | O_CLOEXEC,
            )
        };
        (fd >= 0).then_some(Self(fd))
    }

    pub fn prep_cstr(rel: &[u8], cbuf: &mut Vec<u8>) -> bool {
        if rel.is_empty() || rel.contains(&0) {
            return false;
        }
        cbuf.clear();
        cbuf.extend_from_slice(rel);
        cbuf.push(0);
        true
    }

    pub fn open_subdir(&self, rel: &[u8], cbuf: &mut Vec<u8>) -> Option<Self> {
        if !Self::prep_cstr(rel, cbuf) {
            return None;
        }
        let fd = unsafe { openat(self.0, cbuf.as_ptr().cast::<std::ffi::c_char>(), O_RDONLY | O_DIRECTORY | O_CLOEXEC) };
        (fd >= 0).then_some(Self(fd))
    }

    pub fn open_file(&self, rel: &[u8], cbuf: &mut Vec<u8>) -> Option<fs::File> {
        if !Self::prep_cstr(rel, cbuf) {
            return None;
        }
        let fd = unsafe { openat(self.0, cbuf.as_ptr().cast::<std::ffi::c_char>(), O_RDONLY | O_CLOEXEC) };
        if fd < 0 {
            return None;
        }
        Some(unsafe { <fs::File as std::os::unix::io::FromRawFd>::from_raw_fd(fd) })
    }

    pub fn exists(&self, rel: &[u8], cbuf: &mut Vec<u8>) -> bool {
        if !Self::prep_cstr(rel, cbuf) {
            return false;
        }
        unsafe { faccessat(self.0, cbuf.as_ptr().cast::<std::ffi::c_char>(), 0, 0) == 0 }
    }

    pub fn stat_cstr(&self, cstr: &[u8]) -> Option<StatxLite> {
        let mut stx = std::mem::MaybeUninit::<Statx>::zeroed();
        let rc = unsafe {
            statx(
                self.0,
                cstr.as_ptr().cast::<std::ffi::c_char>(),
                0,
                STATX_BASIC_STATS,
                stx.as_mut_ptr(),
            )
        };
        if rc != 0 {
            return None;
        }
        let stx = unsafe { stx.assume_init() };
        let major = u64::from(stx.stx_dev_major);
        let minor = u64::from(stx.stx_dev_minor);
        let dev = ((major & 0xffff_f000) << 32) | ((major & 0x0000_0fff) << 8) | ((minor & 0xffff_ff00) << 12) | (minor & 0x0000_00ff);
        Some(StatxLite {
            mode: stx.stx_mode,
            dev,
            ino: stx.stx_ino,
            size: stx.stx_size,
            mtime_ns: stx
                .stx_mtime
                .tv_sec
                .wrapping_mul(1_000_000_000)
                .wrapping_add(i64::from(stx.stx_mtime.tv_nsec)),
            ctime_ns: stx
                .stx_ctime
                .tv_sec
                .wrapping_mul(1_000_000_000)
                .wrapping_add(i64::from(stx.stx_ctime.tv_nsec)),
        })
    }

    pub fn stat(&self, rel: &[u8], cbuf: &mut Vec<u8>) -> Option<StatxLite> {
        if !Self::prep_cstr(rel, cbuf) {
            return None;
        }
        self.stat_cstr(cbuf)
    }

    pub fn link_from_cstr(&self, src_dir: &DirFd, src_cstr: &[u8], dst_cstr: &[u8]) -> Result<(), i32> {
        let src_fd = unsafe { openat(src_dir.0, src_cstr.as_ptr().cast::<std::ffi::c_char>(), O_RDONLY | O_CLOEXEC) };
        if src_fd >= 0 {
            let mut src_file = unsafe { <fs::File as std::os::unix::io::FromRawFd>::from_raw_fd(src_fd) };
            let mut magic = [0u8; 4];
            let got = src_file.read(&mut magic).unwrap_or(0);
            if got == 4 && magic == nanorust::lz4::FRAME_MAGIC {
                let mut frame = Vec::new();
                frame.extend_from_slice(&magic);
                if src_file.read_to_end(&mut frame).is_err() {
                    return Err(5);
                }
                let Ok(decoded) = nanorust::lz4::decompress_frame(&frame) else {
                    return Err(22);
                };
                let dst_fd = unsafe {
                    openat(
                        self.0,
                        dst_cstr.as_ptr().cast::<std::ffi::c_char>(),
                        O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC,
                        0o644u32,
                    )
                };
                if dst_fd < 0 {
                    return Err(io::Error::last_os_error().raw_os_error().unwrap_or(0));
                }
                let mut dst_file = unsafe { <fs::File as std::os::unix::io::FromRawFd>::from_raw_fd(dst_fd) };
                if dst_file.write_all(&decoded).is_err() {
                    drop(dst_file);
                    let _ = self.unlink_cstr(dst_cstr);
                    return Err(5);
                }
                return Ok(());
            }
        }
        let rc = unsafe {
            linkat(
                src_dir.0,
                src_cstr.as_ptr().cast::<std::ffi::c_char>(),
                self.0,
                dst_cstr.as_ptr().cast::<std::ffi::c_char>(),
                0,
            )
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error().raw_os_error().unwrap_or(0))
        }
    }

    pub fn unlink_cstr(&self, cstr: &[u8]) -> bool {
        unsafe { unlinkat(self.0, cstr.as_ptr().cast::<std::ffi::c_char>(), 0) == 0 }
    }

    pub fn chmod_cstr(&self, cstr: &[u8], mode: u32) -> bool {
        unsafe { fchmodat(self.0, cstr.as_ptr().cast::<std::ffi::c_char>(), mode, 0) == 0 }
    }

    pub fn listing_sha256(&self, rel: &[u8], cbuf: &mut Vec<u8>, raw_buf: &mut Vec<u8>, spans: &mut Vec<(usize, usize)>) -> Option<Digest> {
        let dir = self.open_subdir(if rel.is_empty() { b"." } else { rel }, cbuf)?;
        if raw_buf.len() < 32 * 1024 {
            raw_buf.resize(32 * 1024, 0);
        }
        spans.clear();
        let mut used = 0usize;
        loop {
            if raw_buf.len() - used < 4096 {
                raw_buf.resize(raw_buf.len().saturating_mul(2), 0);
            }
            let avail = raw_buf.len() - used;
            let n = unsafe { getdents64(dir.0, raw_buf.as_mut_ptr().add(used), avail) };
            if n < 0 {
                if io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return None;
            }
            if n == 0 {
                break;
            }
            let end = used + n as usize;
            let mut pos = used;
            while pos + 19 <= end {
                let reclen = u16::from_ne_bytes([raw_buf[pos + 16], raw_buf[pos + 17]]) as usize;
                if reclen < 20 || pos + reclen > end {
                    break;
                }
                let name_start = pos + 19;
                let max_end = pos + reclen;
                let mut name_end = name_start;
                while name_end < max_end && raw_buf[name_end] != 0 {
                    name_end += 1;
                }
                let name = &raw_buf[name_start..name_end];
                if name != b"." && name != b".." && name != b"target" {
                    spans.push((name_start, name_end));
                }
                pos += reclen;
            }
            used = end;
        }
        let buf = raw_buf.as_slice();
        spans.sort_unstable_by(|a, b| buf[a.0..a.1].cmp(&buf[b.0..b.1]));
        let mut hasher = Sha256::new();
        for &(start, end) in spans.iter() {
            hasher.field("name", &buf[start..end]);
        }
        Some(hasher.finish())
    }
}

#[cfg(target_os = "linux")]
impl Drop for DirFd {
    fn drop(&mut self) {
        unsafe {
            close(self.0);
        }
    }
}

#[cfg(target_os = "linux")]
pub struct ParentFdCache<'a> {
    root: &'a DirFd,
    cached_parent: Vec<u8>,
    cached_fd: Option<DirFd>,
    valid: bool,
}

#[cfg(target_os = "linux")]
impl<'a> ParentFdCache<'a> {
    pub fn new(root: &'a DirFd) -> Self {
        Self {
            root,
            cached_parent: Vec::with_capacity(128),
            cached_fd: None,
            valid: false,
        }
    }

    #[inline]
    fn resolve<'b>(&'b mut self, rel: &'b [u8], cbuf: &mut Vec<u8>) -> (&'b DirFd, &'b [u8]) {
        let Some(pos) = rel.iter().rposition(|&b| b == b'/') else {
            return (self.root, rel);
        };
        let parent = &rel[..pos];
        let base = &rel[pos + 1..];
        if parent.is_empty() || base.is_empty() {
            return (self.root, rel);
        }
        if !self.valid || self.cached_parent.as_slice() != parent {
            self.cached_parent.clear();
            self.cached_parent.extend_from_slice(parent);
            self.cached_fd = self.root.open_subdir(parent, cbuf);
            self.valid = true;
        }
        match self.cached_fd.as_ref() {
            Some(fd) => (fd, base),
            None => (self.root, rel),
        }
    }

    pub fn stat(&mut self, rel: &[u8], cbuf: &mut Vec<u8>) -> Option<StatxLite> {
        let (dir, base) = self.resolve(rel, cbuf);
        dir.stat(base, cbuf)
    }

    pub fn open_file(&mut self, rel: &[u8], cbuf: &mut Vec<u8>) -> Option<fs::File> {
        let (dir, base) = self.resolve(rel, cbuf);
        dir.open_file(base, cbuf)
    }

    pub fn exists(&mut self, rel: &[u8], cbuf: &mut Vec<u8>) -> bool {
        let (dir, base) = self.resolve(rel, cbuf);
        dir.exists(base, cbuf)
    }

    pub fn listing_sha256(
        &mut self,
        rel: &[u8],
        cbuf: &mut Vec<u8>,
        raw_buf: &mut Vec<u8>,
        spans: &mut Vec<(usize, usize)>,
    ) -> Option<Digest> {
        if rel.is_empty() {
            return self.root.listing_sha256(b".", cbuf, raw_buf, spans);
        }
        let (dir, base) = self.resolve(rel, cbuf);
        dir.listing_sha256(base, cbuf, raw_buf, spans)
    }
}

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

fn contains_bytes_with(haystack: &[u8], needle: &[u8], table: &[usize; 256]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    let len = needle.len();
    let last = len - 1;
    let last_byte = needle[last];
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

pub fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    let table = bmh_table(needle);
    contains_bytes_with(haystack, needle, &table)
}

fn replace_fixed_offsets_with(
    haystack: &mut [u8],
    from: &[u8],
    to: &[u8],
    table: &[usize; 256],
    base: u64,
    offsets: &mut Vec<u64>,
) -> usize {
    assert_eq!(from.len(), to.len());
    if from.is_empty() || haystack.len() < from.len() {
        return 0;
    }
    let len = from.len();
    let last = len - 1;
    let last_byte = from[last];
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

fn ensure_executable_blob(target: &Path) {
    if let Ok(meta) = fs::metadata(target)
        && meta.permissions().mode() & 0o111 == 0
    {
        let _ = fs::set_permissions(target, fs::Permissions::from_mode(0o555));
    }
}

fn hard_link_unsupported(error: &io::Error) -> bool {
    matches!(error.kind(), io::ErrorKind::PermissionDenied | io::ErrorKind::Unsupported) || error.raw_os_error() == Some(18)
}

pub fn commit_immutable(temporary: &Path, target: &Path, executable: bool) -> io::Result<()> {
    let mut mkdir_attempts = 0u32;
    loop {
        match fs::hard_link(temporary, target) {
            Ok(()) => {
                let _ = fs::remove_file(temporary);
                return Ok(());
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let _ = fs::remove_file(temporary);
                if executable {
                    ensure_executable_blob(target);
                }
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

pub fn write_immutable_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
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
    commit_immutable(&temporary, path, mode & 0o111 != 0).map_err(io_at(path))
}

pub fn hash_reader(mut reader: impl Read) -> io::Result<(Digest, u64)> {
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

pub fn file_starts_with_lz4(file: &mut fs::File) -> io::Result<bool> {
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

pub fn materialize_blob_file(source: &Path, destination: &Path) -> io::Result<u64> {
    let mut file = fs::File::open(source)?;
    if file_starts_with_lz4(&mut file)? {
        let mut frame = Vec::new();
        file.read_to_end(&mut frame)?;
        let decoded = nanorust::lz4::decompress_frame(&frame).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
        fs::write(destination, &decoded)?;
        Ok(decoded.len() as u64)
    } else {
        drop(file);
        copy_file_fast(source, destination)
    }
}

fn patch_in_memory(buf: &mut [u8], offsets: &[u64], expected: &[u8], replacement: &[u8]) -> io::Result<()> {
    assert_eq!(expected.len(), replacement.len());
    for &offset in offsets {
        let start = usize::try_from(offset).map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "relocation offset overflow"))?;
        let end = start
            .checked_add(expected.len())
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "relocation slice overflow"))?;
        let slot = buf
            .get_mut(start..end)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "relocation offset out of range"))?;
        if slot != expected {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "relocation sentinel mismatch"));
        }
        slot.copy_from_slice(replacement);
    }
    Ok(())
}

pub fn mtime_nanos(metadata: &fs::Metadata) -> i128 {
    i128::from(metadata.mtime()) * 1_000_000_000 + i128::from(metadata.mtime_nsec())
}

fn patch_file_offsets(file: &mut fs::File, offsets: &[u64], expected: &[u8], replacement: &[u8]) -> io::Result<()> {
    assert_eq!(expected.len(), replacement.len());
    if offsets.is_empty() {
        return Ok(());
    }
    const COALESCE_WINDOW: u64 = 8 * 1024;
    let needle_len = expected.len() as u64;
    let mut buf: Vec<u8> = Vec::new();
    let mut idx = 0usize;
    while idx < offsets.len() {
        let win_start = offsets[idx];
        let mut win_end = win_start + needle_len;
        let mut next = idx + 1;
        while next < offsets.len() {
            let candidate_end = offsets[next] + needle_len;
            if offsets[next] >= win_start && candidate_end - win_start <= COALESCE_WINDOW {
                if candidate_end > win_end {
                    win_end = candidate_end;
                }
                next += 1;
            } else {
                break;
            }
        }
        let span = (win_end - win_start) as usize;
        if buf.len() < span {
            buf.resize(span, 0);
        }
        let slice = &mut buf[..span];
        file.read_exact_at(slice, win_start)?;
        for &offset in &offsets[idx..next] {
            let rel = (offset - win_start) as usize;
            let end = rel + expected.len();
            if &slice[rel..end] != expected {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("relocation offset {offset} does not hold sentinel"),
                ));
            }
            slice[rel..end].copy_from_slice(replacement);
        }
        file.write_all_at(slice, win_start)?;
        idx = next;
    }
    Ok(())
}

#[cfg(target_os = "linux")]
fn copy_range_fallback(
    src_fd: i32,
    dst_fd: i32,
    mut pos: i64,
    end: i64,
    abort: Option<&AtomicBool>,
    stopped: &AtomicBool,
    failed: &AtomicBool,
) {
    let mut buf = vec![0u8; 512 * 1024];
    while pos < end {
        if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
            stopped.store(true, Ordering::Relaxed);
            return;
        }
        if failed.load(Ordering::Relaxed) {
            return;
        }
        let want = ((end - pos) as usize).min(buf.len());
        let mut filled = 0usize;
        while filled < want {
            let read = unsafe { pread(src_fd, buf[filled..].as_mut_ptr().cast(), want - filled, pos + filled as i64) };
            if read > 0 {
                filled += read as usize;
            } else if read < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                continue;
            } else {
                failed.store(true, Ordering::Relaxed);
                return;
            }
        }
        let mut written = 0usize;
        while written < filled {
            let wrote = unsafe { pwrite(dst_fd, buf[written..].as_ptr().cast(), filled - written, pos + written as i64) };
            if wrote > 0 {
                written += wrote as usize;
            } else if wrote < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                continue;
            } else {
                failed.store(true, Ordering::Relaxed);
                return;
            }
        }
        pos += filled as i64;
    }
}

#[cfg(target_os = "linux")]
fn sparse_extents(fd: i32, total: i64) -> Option<Vec<(i64, i64)>> {
    let first_hole = unsafe { lseek(fd, 0, SEEK_HOLE) };
    if first_hole < 0 || first_hole >= total {
        return None;
    }
    let mut extents: Vec<(i64, i64)> = Vec::new();
    let mut pos = 0i64;
    while pos < total {
        let data = unsafe { lseek(fd, pos, SEEK_DATA) };
        if data < 0 || data >= total {
            break;
        }
        let hole = unsafe { lseek(fd, data, SEEK_HOLE) };
        if hole <= data {
            return None;
        }
        let end = hole.min(total);
        extents.push((data, end));
        pos = end;
    }
    Some(extents)
}

#[cfg(target_os = "linux")]
fn copy_extent_linux(
    src_fd: i32,
    dst_fd: i32,
    start: i64,
    end: i64,
    abort: Option<&AtomicBool>,
    stopped: &AtomicBool,
    failed: &AtomicBool,
) {
    let mut off_in = start;
    let mut off_out = start;
    while off_in < end {
        if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
            stopped.store(true, Ordering::Relaxed);
            return;
        }
        if failed.load(Ordering::Relaxed) {
            return;
        }
        let step = ((end - off_in) as usize).min(PARALLEL_COPY_SLICE_BYTES);
        let copied = unsafe { copy_file_range(src_fd, &mut off_in, dst_fd, &mut off_out, step, 0) };
        if copied > 0 {
            continue;
        }
        if copied < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
            continue;
        }
        copy_range_fallback(src_fd, dst_fd, off_in, end, abort, stopped, failed);
        return;
    }
}

#[cfg(target_os = "linux")]
fn punch_zero_holes(path: &Path) {
    use std::os::unix::io::AsRawFd;
    let Ok(file) = fs::OpenOptions::new().read(true).write(true).open(path) else {
        return;
    };
    let Ok(meta) = file.metadata() else {
        return;
    };
    let size = meta.len();
    if size < SPARSE_PUNCH_MIN_FILE_BYTES {
        return;
    }
    let Ok(total) = i64::try_from(size) else {
        return;
    };
    let fd = file.as_raw_fd();
    let extents = sparse_extents(fd, total).unwrap_or_else(|| vec![(0, total)]);
    let mut buf = vec![0u8; SPARSE_PUNCH_BLOCK_BYTES];
    for (ext_start, ext_end) in extents {
        let aligned_start = (ext_start + SPARSE_PUNCH_BLOCK_BYTES as i64 - 1) & !(SPARSE_PUNCH_BLOCK_BYTES as i64 - 1);
        let aligned_end = ext_end & !(SPARSE_PUNCH_BLOCK_BYTES as i64 - 1);
        if aligned_end <= aligned_start {
            continue;
        }
        let mut pos = aligned_start;
        let mut run_start: Option<i64> = None;
        while pos < aligned_end {
            let mut filled = 0usize;
            let mut read_ok = true;
            while filled < SPARSE_PUNCH_BLOCK_BYTES {
                let n = unsafe {
                    pread(
                        fd,
                        buf[filled..].as_mut_ptr().cast(),
                        SPARSE_PUNCH_BLOCK_BYTES - filled,
                        pos + filled as i64,
                    )
                };
                if n > 0 {
                    filled += n as usize;
                } else if n < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                    continue;
                } else {
                    read_ok = false;
                    break;
                }
            }
            if !read_ok {
                break;
            }
            let all_zero = buf.iter().all(|&b| b == 0);
            if all_zero {
                run_start.get_or_insert(pos);
            } else if let Some(start) = run_start.take() {
                let _ = unsafe { fallocate(fd, FALLOC_FL_KEEP_SIZE | FALLOC_FL_PUNCH_HOLE, start, pos - start) };
            }
            pos += SPARSE_PUNCH_BLOCK_BYTES as i64;
        }
        if let Some(start) = run_start.take() {
            let _ = unsafe { fallocate(fd, FALLOC_FL_KEEP_SIZE | FALLOC_FL_PUNCH_HOLE, start, pos - start) };
        }
    }
}

#[cfg(not(target_os = "linux"))]
fn punch_zero_holes(_path: &Path) {}

#[cfg(target_os = "linux")]
fn try_copy_and_patch_linux(
    source: &Path,
    destination: &Path,
    expected_bytes: Option<u64>,
    patch: Option<(&[u64], &[u8], &[u8])>,
    abort: Option<&AtomicBool>,
    max_threads: usize,
    preserve_permissions: bool,
) -> Option<io::Result<u64>> {
    use std::os::unix::io::AsRawFd;
    let src_file = match fs::File::open(source) {
        Ok(file) => file,
        Err(error) => return Some(Err(error)),
    };
    let src_meta = match src_file.metadata() {
        Ok(meta) => meta,
        Err(error) => return Some(Err(error)),
    };
    let size = src_meta.len();
    if let Some(expected) = expected_bytes
        && size != expected
    {
        return Some(Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("blob has {size} bytes, record says {expected}"),
        )));
    }
    if size == 0 {
        return None;
    }
    let mut dst_file = match fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(destination)
    {
        Ok(file) => file,
        Err(error) => return Some(Err(error)),
    };
    let src_dev = src_meta.dev();
    let cloned = if REFLINK_UNSUPPORTED_DEV.load(Ordering::Relaxed) == src_dev {
        false
    } else if unsafe { ioctl(dst_file.as_raw_fd(), FICLONE, src_file.as_raw_fd()) } == 0 {
        true
    } else {
        if matches!(io::Error::last_os_error().raw_os_error(), Some(95 | 18 | 22)) {
            REFLINK_UNSUPPORTED_DEV.store(src_dev, Ordering::Relaxed);
        }
        false
    };
    if cloned {
        if let Some((offsets, expected, replacement)) = patch
            && let Err(error) = patch_file_offsets(&mut dst_file, offsets, expected, replacement)
        {
            return Some(Err(error));
        }
        if preserve_permissions && let Err(error) = dst_file.set_permissions(src_meta.permissions()) {
            return Some(Err(error));
        }
        return Some(Ok(size));
    }
    let Ok(total) = i64::try_from(size) else {
        drop(dst_file);
        let _ = fs::remove_file(destination);
        return None;
    };
    let src_fd = src_file.as_raw_fd();
    let dst_fd = dst_file.as_raw_fd();
    let extents = sparse_extents(src_fd, total);
    if let Some(extents) = extents {
        if let Err(error) = dst_file.set_len(size) {
            drop(dst_file);
            let _ = fs::remove_file(destination);
            return Some(Err(error));
        }
        for &(start, end) in &extents {
            if end > start {
                let _ = unsafe { fallocate(dst_fd, FALLOC_FL_KEEP_SIZE, start, end - start) };
            }
        }
        let data_bytes: i64 = extents.iter().map(|(s, e)| e - s).sum();
        let stopped = AtomicBool::new(false);
        let failed = AtomicBool::new(false);
        if data_bytes < PARALLEL_COPY_MIN_BYTES as i64 || max_threads <= 1 {
            for (start, end) in extents {
                copy_extent_linux(src_fd, dst_fd, start, end, abort, &stopped, &failed);
                if stopped.load(Ordering::Relaxed) || failed.load(Ordering::Relaxed) {
                    break;
                }
            }
        } else {
            let mut slices: Vec<(i64, i64)> = Vec::new();
            for (mut s, e) in extents {
                while s < e {
                    let end = (s + PARALLEL_COPY_SLICE_BYTES as i64).min(e);
                    slices.push((s, end));
                    s = end;
                }
            }
            let threads = crate::noop::max_workers()
                .clamp(1, max_threads.clamp(1, PARALLEL_COPY_THREADS_MAX))
                .min(slices.len().max(1));
            let next = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|scope| {
                for _ in 0..threads {
                    let (slices, next, stopped, failed) = (&slices, &next, &stopped, &failed);
                    scope.spawn(move || {
                        loop {
                            if stopped.load(Ordering::Relaxed) || failed.load(Ordering::Relaxed) {
                                return;
                            }
                            let idx = next.fetch_add(1, Ordering::Relaxed);
                            let Some(&(start, end)) = slices.get(idx) else {
                                return;
                            };
                            copy_extent_linux(src_fd, dst_fd, start, end, abort, stopped, failed);
                        }
                    });
                }
            });
        }
        let outcome: io::Result<u64> = if stopped.load(Ordering::Relaxed) {
            Err(io::Error::from(io::ErrorKind::Interrupted))
        } else if failed.load(Ordering::Relaxed) {
            Err(io::Error::from(io::ErrorKind::UnexpectedEof))
        } else if let Some((offsets, expected, replacement)) = patch {
            patch_file_offsets(&mut dst_file, offsets, expected, replacement).map(|()| size)
        } else {
            Ok(size)
        };
        let outcome = match outcome {
            Ok(copied) if preserve_permissions => dst_file.set_permissions(src_meta.permissions()).map(|()| copied),
            other => other,
        };
        if outcome.is_err() {
            drop(dst_file);
            let _ = fs::remove_file(destination);
        }
        return Some(outcome);
    }
    if size < PARALLEL_COPY_MIN_BYTES || max_threads <= 1 {
        let _ = unsafe { fallocate(dst_fd, 0, 0, total) };
        let mut off_in = 0i64;
        let mut off_out = 0i64;
        let mut used_cfr = true;
        while off_in < total {
            if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
                drop(dst_file);
                let _ = fs::remove_file(destination);
                return Some(Err(io::Error::from(io::ErrorKind::Interrupted)));
            }
            let step = ((total - off_in) as usize).min(PARALLEL_COPY_SLICE_BYTES);
            let copied = unsafe { copy_file_range(src_fd, &mut off_in, dst_fd, &mut off_out, step, 0) };
            if copied > 0 {
                continue;
            }
            if copied < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                continue;
            }
            used_cfr = false;
            break;
        }
        if used_cfr && off_in == total {
            if let Some((offsets, expected, replacement)) = patch
                && let Err(error) = patch_file_offsets(&mut dst_file, offsets, expected, replacement)
            {
                return Some(Err(error));
            }
            if preserve_permissions && let Err(error) = dst_file.set_permissions(src_meta.permissions()) {
                return Some(Err(error));
            }
            return Some(Ok(size));
        }
        drop(dst_file);
        let _ = fs::remove_file(destination);
        return None;
    }
    let threads = crate::noop::max_workers().clamp(1, max_threads.clamp(1, PARALLEL_COPY_THREADS_MAX));
    if let Err(error) = dst_file.set_len(size) {
        drop(dst_file);
        let _ = fs::remove_file(destination);
        return Some(Err(error));
    }
    let _ = unsafe { fallocate(dst_file.as_raw_fd(), 0, 0, total) };
    let chunk = ((size as usize).div_ceil(threads).next_multiple_of(4096)) as i64;
    let stopped = AtomicBool::new(false);
    let failed = AtomicBool::new(false);
    std::thread::scope(|scope| {
        for part in 0..threads {
            let start = part as i64 * chunk;
            if start >= total {
                break;
            }
            let end = (start + chunk).min(total);
            let (stopped, failed) = (&stopped, &failed);
            scope.spawn(move || {
                let mut off_in = start;
                let mut off_out = start;
                while off_in < end {
                    if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
                        stopped.store(true, Ordering::Relaxed);
                        return;
                    }
                    if failed.load(Ordering::Relaxed) {
                        return;
                    }
                    let step = ((end - off_in) as usize).min(PARALLEL_COPY_SLICE_BYTES);
                    let copied = unsafe { copy_file_range(src_fd, &mut off_in, dst_fd, &mut off_out, step, 0) };
                    if copied > 0 {
                        continue;
                    }
                    if copied < 0 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                        continue;
                    }
                    copy_range_fallback(src_fd, dst_fd, off_in, end, abort, stopped, failed);
                    return;
                }
            });
        }
    });
    let outcome: io::Result<u64> = if stopped.load(Ordering::Relaxed) {
        Err(io::Error::from(io::ErrorKind::Interrupted))
    } else if failed.load(Ordering::Relaxed) {
        Err(io::Error::from(io::ErrorKind::UnexpectedEof))
    } else if let Some((offsets, expected, replacement)) = patch {
        patch_file_offsets(&mut dst_file, offsets, expected, replacement).map(|()| size)
    } else {
        Ok(size)
    };
    let outcome = match outcome {
        Ok(copied) if preserve_permissions => dst_file.set_permissions(src_meta.permissions()).map(|()| copied),
        other => other,
    };
    if outcome.is_err() {
        drop(dst_file);
        let _ = fs::remove_file(destination);
    }
    Some(outcome)
}

#[cfg(not(target_os = "linux"))]
fn try_copy_and_patch_linux(
    _source: &Path,
    _destination: &Path,
    _expected_bytes: Option<u64>,
    _patch: Option<(&[u64], &[u8], &[u8])>,
    _abort: Option<&AtomicBool>,
    _max_threads: usize,
    _preserve_permissions: bool,
) -> Option<io::Result<u64>> {
    None
}

pub fn copy_file_fast(source: &Path, destination: &Path) -> io::Result<u64> {
    if let Ok(mut file) = fs::File::open(source)
        && file_starts_with_lz4(&mut file).unwrap_or(false)
    {
        let mut frame = Vec::new();
        file.read_to_end(&mut frame)?;
        let decoded = nanorust::lz4::decompress_frame(&frame).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
        fs::write(destination, &decoded)?;
        return Ok(decoded.len() as u64);
    }
    if let Some(result) = try_copy_and_patch_linux(source, destination, None, None, None, PARALLEL_COPY_THREADS_MAX, true) {
        return result;
    }
    fs::copy(source, destination)
}

fn copy_and_patch_file(
    source: &Path,
    destination: &Path,
    expected_bytes: Option<u64>,
    patch: Option<(&[u64], &[u8], &[u8])>,
    abort: Option<&AtomicBool>,
    max_threads: usize,
) -> io::Result<u64> {
    if let Some(result) = try_copy_and_patch_linux(source, destination, expected_bytes, patch, abort, max_threads, false) {
        return result;
    }
    if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
        return Err(io::Error::from(io::ErrorKind::Interrupted));
    }
    let copied = fs::copy(source, destination)?;
    if let Some(expected) = expected_bytes
        && copied != expected
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("blob has {copied} bytes, record says {expected}"),
        ));
    }
    if let Some((offsets, expected, replacement)) = patch {
        fs::set_permissions(destination, fs::Permissions::from_mode(0o644))?;
        let mut file = fs::OpenOptions::new().read(true).write(true).open(destination)?;
        patch_file_offsets(&mut file, offsets, expected, replacement)?;
    }
    Ok(copied)
}

type WorktreeScan = (Digest, u64, Vec<u64>);

#[cfg(target_os = "linux")]
#[allow(clippy::too_many_arguments)]
fn scan_worktree_mmap(
    file: &fs::File,
    file_size: u64,
    path: &Path,
    ws_needle: &[u8],
    ws_table: Option<&[usize; 256]>,
    target_needle: &[u8],
    target_table: Option<&[usize; 256]>,
    alias_bytes: Option<&[u8]>,
    alias_table: Option<&[usize; 256]>,
    sentinel_bytes: &[u8],
) -> Option<Result<WorktreeScan, String>> {
    use std::os::unix::io::AsRawFd;
    if file_size < PARALLEL_COPY_MIN_BYTES {
        return None;
    }
    let len = usize::try_from(file_size).ok()?;
    let map_failed = !0usize as *mut std::ffi::c_void;
    let ptr = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
    if ptr == map_failed {
        return None;
    }
    let slice = unsafe { std::slice::from_raw_parts(ptr.cast::<u8>(), len) };
    let threads = crate::noop::max_workers().clamp(1, PARALLEL_COPY_THREADS_MAX);
    let overlap = ws_needle.len().max(target_needle.len()).max(alias_bytes.map_or(0, <[u8]>::len));
    let chunk = len.div_ceil(threads);
    let found_bad = AtomicBool::new(false);
    let mut offsets: Vec<u64> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for part in 0..threads {
            let start = part * chunk;
            if start >= len {
                break;
            }
            let end = (start + chunk).min(len);
            let scan_end = (end + overlap.saturating_sub(1)).min(len);
            let found_bad = &found_bad;
            handles.push(scope.spawn(move || {
                let mut local: Vec<u64> = Vec::new();
                if found_bad.load(Ordering::Relaxed) {
                    return local;
                }
                let window = &slice[start..scan_end];
                if let (Some(from), Some(table)) = (alias_bytes, alias_table) {
                    let needle_len = from.len();
                    let last = needle_len - 1;
                    let last_byte = from[last];
                    let limit = window.len().saturating_sub(needle_len);
                    let mut pos = 0usize;
                    while pos <= limit && start + pos < end {
                        let byte = window[pos + last];
                        if byte == last_byte && &window[pos..pos + needle_len] == from {
                            local.push((start + pos) as u64);
                            pos += needle_len;
                        } else {
                            pos += table[usize::from(byte)];
                        }
                    }
                }
                if found_bad.load(Ordering::Relaxed) {
                    return local;
                }
                let bad_ws = ws_table.is_some_and(|table| contains_bytes_with(window, ws_needle, table));
                let bad_target = !bad_ws && target_table.is_some_and(|table| contains_bytes_with(window, target_needle, table));
                if bad_ws || bad_target {
                    found_bad.store(true, Ordering::Relaxed);
                }
                local
            }));
        }
        let mut merged = Vec::new();
        for handle in handles {
            if let Ok(part) = handle.join() {
                merged.extend(part);
            }
        }
        merged
    });
    if found_bad.load(Ordering::Relaxed) {
        unsafe {
            let _ = munmap(ptr, len);
        }
        return Some(Err(format!("{} holds the workspace or target path", path.display())));
    }
    offsets.sort_unstable();
    let mut non_overlapping: Vec<u64> = Vec::with_capacity(offsets.len());
    let alias_len = alias_bytes.map_or(0, <[u8]>::len);
    let mut min_next = 0u64;
    for off in offsets {
        if off >= min_next {
            non_overlapping.push(off);
            min_next = off + alias_len as u64;
        }
    }
    let mut hasher = Sha256::new();
    let mut cursor = 0usize;
    for &off in &non_overlapping {
        let at = off as usize;
        hasher.update(&slice[cursor..at]);
        hasher.update(sentinel_bytes);
        cursor = at + alias_len;
    }
    if cursor < len {
        hasher.update(&slice[cursor..]);
    }
    let digest = hasher.finish();
    unsafe {
        let _ = munmap(ptr, len);
    }
    Some(Ok((digest, file_size, non_overlapping)))
}

#[cfg(not(target_os = "linux"))]
#[allow(clippy::too_many_arguments)]
fn scan_worktree_mmap(
    _file: &fs::File,
    _file_size: u64,
    _path: &Path,
    _ws_needle: &[u8],
    _ws_table: Option<&[usize; 256]>,
    _target_needle: &[u8],
    _target_table: Option<&[usize; 256]>,
    _alias_bytes: Option<&[u8]>,
    _alias_table: Option<&[usize; 256]>,
    _sentinel_bytes: &[u8],
) -> Option<Result<WorktreeScan, String>> {
    None
}

#[cfg(target_os = "linux")]
struct MmapStatTable {
    ptr: *mut AtomicU64,
}

#[cfg(target_os = "linux")]
unsafe impl Send for MmapStatTable {}
#[cfg(target_os = "linux")]
unsafe impl Sync for MmapStatTable {}

#[cfg(target_os = "linux")]
impl Drop for MmapStatTable {
    fn drop(&mut self) {
        unsafe {
            let _ = munmap(self.ptr.cast::<std::ffi::c_void>(), STAT_TABLE_BYTES);
        }
    }
}

#[cfg(target_os = "linux")]
impl MmapStatTable {
    fn open(path: &Path, tmp_dir: &Path) -> Option<MmapStatTable> {
        use std::os::fd::AsRawFd;
        let file = match fs::OpenOptions::new().read(true).write(true).open(path) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                if let Some(parent) = path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let _ = fs::create_dir_all(tmp_dir);
                let staging = tmp_dir.join(temporary_name("stat-tbl"));
                let created = fs::OpenOptions::new().read(true).write(true).create_new(true).open(&staging).ok()?;
                if created.set_len(STAT_TABLE_BYTES as u64).is_err() || created.set_permissions(fs::Permissions::from_mode(0o644)).is_err()
                {
                    drop(created);
                    let _ = fs::remove_file(&staging);
                    return None;
                }
                drop(created);
                let link_res = fs::hard_link(&staging, path);
                let _ = fs::remove_file(&staging);
                match link_res {
                    Ok(()) => {}
                    Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(_) => return None,
                }
                fs::OpenOptions::new().read(true).write(true).open(path).ok()?
            }
            Err(_) => return None,
        };
        let meta = file.metadata().ok()?;
        if meta.len() != STAT_TABLE_BYTES as u64 {
            return None;
        }
        let ptr = unsafe {
            mmap(
                std::ptr::null_mut(),
                STAT_TABLE_BYTES,
                PROT_READ | PROT_WRITE,
                MAP_SHARED,
                file.as_raw_fd(),
                0,
            )
        };
        if ptr == usize::MAX as *mut std::ffi::c_void {
            return None;
        }
        Some(MmapStatTable {
            ptr: ptr.cast::<AtomicU64>(),
        })
    }

    fn slot_index(dev: u64, ino: u64, aux: u64) -> usize {
        let mut h =
            dev.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ino.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ aux.wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 30;
        h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h ^= h >> 27;
        h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 31;
        (h as usize) & (STAT_TABLE_SLOTS - 1)
    }

    fn tag(dev: u64, ino: u64, size: u64, mtime: u64, aux: u64, flags: u64, d: [u64; 4]) -> (u64, u64) {
        let mut buf = [0u8; 80];
        buf[0..8].copy_from_slice(&dev.to_le_bytes());
        buf[8..16].copy_from_slice(&ino.to_le_bytes());
        buf[16..24].copy_from_slice(&size.to_le_bytes());
        buf[24..32].copy_from_slice(&mtime.to_le_bytes());
        buf[32..40].copy_from_slice(&aux.to_le_bytes());
        buf[40..48].copy_from_slice(&flags.to_le_bytes());
        buf[48..56].copy_from_slice(&d[0].to_le_bytes());
        buf[56..64].copy_from_slice(&d[1].to_le_bytes());
        buf[64..72].copy_from_slice(&d[2].to_le_bytes());
        buf[72..80].copy_from_slice(&d[3].to_le_bytes());
        let sum = nanorust::sha256::digest(&buf);
        let lo = u64::from_le_bytes(sum.0[0..8].try_into().expect("8")) | 1;
        let hi = u64::from_le_bytes(sum.0[8..16].try_into().expect("8"));
        (lo, hi)
    }

    fn slot(&self, index: usize) -> &[AtomicU64; STAT_TABLE_SLOT_WORDS] {
        unsafe {
            let base = self.ptr.add(index * STAT_TABLE_SLOT_WORDS);
            &*(base as *const [AtomicU64; STAT_TABLE_SLOT_WORDS])
        }
    }

    fn get(&self, dev: u64, ino: u64, size: u64, mtime: i128, aux: u64) -> Option<(u64, Digest)> {
        let mtime_u64 = mtime as i64 as u64;
        let s = self.slot(Self::slot_index(dev, ino, aux));
        let lo1 = s[0].load(Ordering::Acquire);
        if lo1 == 0 {
            return None;
        }
        let hi1 = s[1].load(Ordering::Acquire);
        let r_dev = s[2].load(Ordering::Relaxed);
        let r_ino = s[3].load(Ordering::Relaxed);
        let r_size = s[4].load(Ordering::Relaxed);
        let r_mtime = s[5].load(Ordering::Relaxed);
        let r_aux = s[6].load(Ordering::Relaxed);
        let r_flags = s[7].load(Ordering::Relaxed);
        let d = [
            s[8].load(Ordering::Relaxed),
            s[9].load(Ordering::Relaxed),
            s[10].load(Ordering::Relaxed),
            s[11].load(Ordering::Relaxed),
        ];
        std::sync::atomic::fence(Ordering::Acquire);
        let lo2 = s[0].load(Ordering::Relaxed);
        let hi2 = s[1].load(Ordering::Relaxed);
        if lo1 != lo2 || hi1 != hi2 || r_dev != dev || r_ino != ino || r_size != size || r_mtime != mtime_u64 || r_aux != aux {
            return None;
        }
        if Self::tag(r_dev, r_ino, r_size, r_mtime, r_aux, r_flags, d) != (lo1, hi1) {
            return None;
        }
        let mut bytes = [0u8; 32];
        bytes[0..8].copy_from_slice(&d[0].to_le_bytes());
        bytes[8..16].copy_from_slice(&d[1].to_le_bytes());
        bytes[16..24].copy_from_slice(&d[2].to_le_bytes());
        bytes[24..32].copy_from_slice(&d[3].to_le_bytes());
        Some((r_flags, Digest(bytes)))
    }

    #[allow(clippy::too_many_arguments)]
    fn put(&self, dev: u64, ino: u64, size: u64, mtime: i128, aux: u64, flags: u64, digest: &Digest) {
        let mtime_u64 = mtime as i64 as u64;
        let d = [
            u64::from_le_bytes(digest.0[0..8].try_into().expect("8")),
            u64::from_le_bytes(digest.0[8..16].try_into().expect("8")),
            u64::from_le_bytes(digest.0[16..24].try_into().expect("8")),
            u64::from_le_bytes(digest.0[24..32].try_into().expect("8")),
        ];
        let (lo, hi) = Self::tag(dev, ino, size, mtime_u64, aux, flags, d);
        let s = self.slot(Self::slot_index(dev, ino, aux));
        s[0].store(0, Ordering::Release);
        s[2].store(dev, Ordering::Relaxed);
        s[3].store(ino, Ordering::Relaxed);
        s[4].store(size, Ordering::Relaxed);
        s[5].store(mtime_u64, Ordering::Relaxed);
        s[6].store(aux, Ordering::Relaxed);
        s[7].store(flags, Ordering::Relaxed);
        s[8].store(d[0], Ordering::Relaxed);
        s[9].store(d[1], Ordering::Relaxed);
        s[10].store(d[2], Ordering::Relaxed);
        s[11].store(d[3], Ordering::Relaxed);
        std::sync::atomic::fence(Ordering::Release);
        s[1].store(hi, Ordering::Release);
        s[0].store(lo, Ordering::Release);
    }
}

#[cfg(target_os = "linux")]
fn tag_u64(bytes: &[u8]) -> u64 {
    let sum = nanorust::sha256::digest(bytes);
    u64::from_le_bytes(sum.0[0..8].try_into().expect("8"))
}

#[cfg(target_os = "linux")]
enum RelocatedWork {
    Raw {
        _src_file: fs::File,
        dst_file: std::sync::Mutex<Option<fs::File>>,
        src_fd: i32,
        dst_fd: i32,
        extents: Vec<(i64, i64)>,
    },
    Lz4 {
        src_file: std::sync::Mutex<Option<fs::File>>,
        disk_len: u64,
        expected_len: u64,
    },
}

#[cfg(target_os = "linux")]
struct RelocatedFileJob<'a> {
    spec_idx: usize,
    staging: PathBuf,
    offsets: &'a [u64],
    mode: u32,
    done_ok: AtomicBool,
    work: RelocatedWork,
}

#[cfg(target_os = "linux")]
pub struct RelocatedBatch<'a> {
    files: Vec<RelocatedFileJob<'a>>,
    next_file: AtomicUsize,
    sentinel_bytes: Vec<u8>,
    alias_bytes: Vec<u8>,
    alias_path: String,
    ready_aliases: Vec<Option<String>>,
}

#[cfg(target_os = "linux")]
impl<'a> RelocatedBatch<'a> {
    fn empty(len: usize) -> Self {
        Self {
            files: Vec::new(),
            next_file: AtomicUsize::new(0),
            sentinel_bytes: Vec::new(),
            alias_bytes: Vec::new(),
            alias_path: String::new(),
            ready_aliases: vec![None; len],
        }
    }

    pub fn chunk_count(&self) -> usize {
        self.files.len()
    }

    pub fn run_worker(&self, abort: &AtomicBool) {
        loop {
            if abort.load(Ordering::Relaxed) {
                return;
            }
            let idx = self.next_file.fetch_add(1, Ordering::Relaxed);
            let Some(job) = self.files.get(idx) else {
                return;
            };
            match &job.work {
                RelocatedWork::Raw {
                    dst_file,
                    src_fd,
                    dst_fd,
                    extents,
                    ..
                } => {
                    let stopped = AtomicBool::new(false);
                    let failed = AtomicBool::new(false);
                    for &(start, end) in extents {
                        if abort.load(Ordering::Relaxed) || stopped.load(Ordering::Relaxed) || failed.load(Ordering::Relaxed) {
                            break;
                        }
                        copy_extent_linux(*src_fd, *dst_fd, start, end, Some(abort), &stopped, &failed);
                    }
                    if !abort.load(Ordering::Relaxed)
                        && !stopped.load(Ordering::Relaxed)
                        && !failed.load(Ordering::Relaxed)
                        && let Ok(mut guard) = dst_file.lock()
                        && let Some(mut file) = guard.take()
                    {
                        let ok = patch_file_offsets(&mut file, job.offsets, &self.sentinel_bytes, &self.alias_bytes).is_ok()
                            && file.set_permissions(fs::Permissions::from_mode(job.mode)).is_ok();
                        if ok {
                            job.done_ok.store(true, Ordering::Release);
                        } else {
                            drop(file);
                            let _ = fs::remove_file(&job.staging);
                        }
                    } else {
                        if let Ok(mut guard) = dst_file.lock() {
                            let _ = guard.take();
                        }
                        let _ = fs::remove_file(&job.staging);
                    }
                }
                RelocatedWork::Lz4 {
                    src_file,
                    disk_len,
                    expected_len,
                } => {
                    let mut ok = false;
                    if !abort.load(Ordering::Relaxed)
                        && let Ok(mut guard) = src_file.lock()
                        && let Some(mut file) = guard.take()
                    {
                        let mut frame = Vec::with_capacity(usize::try_from(*disk_len).unwrap_or(0));
                        if file.read_to_end(&mut frame).is_ok()
                            && !abort.load(Ordering::Relaxed)
                            && let Ok(mut decoded) = nanorust::lz4::decompress_frame(&frame)
                            && (decoded.len() as u64 == *expected_len || *disk_len == *expected_len)
                            && !abort.load(Ordering::Relaxed)
                            && patch_in_memory(&mut decoded, job.offsets, &self.sentinel_bytes, &self.alias_bytes).is_ok()
                            && let Ok(mut dst) = fs::OpenOptions::new().create_new(true).write(true).open(&job.staging)
                        {
                            ok = dst.write_all(&decoded).is_ok() && dst.set_permissions(fs::Permissions::from_mode(job.mode)).is_ok();
                        }
                    }
                    if ok && !abort.load(Ordering::Relaxed) {
                        job.done_ok.store(true, Ordering::Release);
                    } else {
                        let _ = fs::remove_file(&job.staging);
                    }
                }
            }
        }
    }

    pub fn finish(mut self, aborted: bool) -> Vec<Option<String>> {
        for job in self.files {
            if !aborted && job.done_ok.load(Ordering::Acquire) {
                self.ready_aliases[job.spec_idx] = Some(self.alias_path.clone());
            } else {
                if let RelocatedWork::Raw { dst_file, .. } = &job.work
                    && let Ok(mut guard) = dst_file.lock()
                {
                    let _ = guard.take();
                }
                let _ = fs::remove_file(&job.staging);
            }
        }
        self.ready_aliases
    }
}

#[cfg(not(target_os = "linux"))]
pub struct RelocatedBatch<'a> {
    len: usize,
    _offsets: std::marker::PhantomData<&'a [u64]>,
}

#[cfg(not(target_os = "linux"))]
impl RelocatedBatch<'_> {
    pub fn chunk_count(&self) -> usize {
        0
    }

    pub fn run_worker(&self, _abort: &AtomicBool) {}

    pub fn finish(self, _aborted: bool) -> Vec<Option<String>> {
        vec![None; self.len]
    }
}

pub struct Store {
    pub layout: Layout,
    existing_only: bool,
    root_id: Option<(u64, u64)>,
    stored_delta_bytes: AtomicU64,
    #[cfg(target_os = "linux")]
    stat_table: OnceLock<Option<MmapStatTable>>,
    #[cfg(target_os = "linux")]
    stat_rel_table: OnceLock<Option<MmapStatTable>>,
    #[cfg(target_os = "linux")]
    clean_table: OnceLock<Option<MmapStatTable>>,
    #[cfg(target_os = "linux")]
    blobs_dir: OnceLock<DirFd>,
    #[cfg(target_os = "linux")]
    actions_dir: OnceLock<DirFd>,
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
            existing_only: false,
            root_id: None,
            stored_delta_bytes: AtomicU64::new(0),
            #[cfg(target_os = "linux")]
            stat_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            stat_rel_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            clean_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            blobs_dir: OnceLock::new(),
            #[cfg(target_os = "linux")]
            actions_dir: OnceLock::new(),
        })
    }

    pub fn open_existing(root: &Path) -> Result<Store, StoreError> {
        let layout = Layout::new(root);
        let version = layout.version_file();
        match fs::read_to_string(&version) {
            Ok(text) if text.trim() == LAYOUT_VERSION => {}
            Ok(text) => return Err(StoreError::Version(version, text.trim().to_string())),
            Err(error) => return Err(StoreError::Io(version, error)),
        }
        let metadata = fs::metadata(root).map_err(io_at(root))?;
        let tmp = layout.tmp();
        if !tmp.is_dir() {
            return Err(StoreError::Io(tmp, io::Error::from(io::ErrorKind::NotFound)));
        }
        Ok(Store {
            layout,
            existing_only: true,
            root_id: Some((metadata.dev(), metadata.ino())),
            stored_delta_bytes: AtomicU64::new(0),
            #[cfg(target_os = "linux")]
            stat_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            stat_rel_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            clean_table: OnceLock::new(),
            #[cfg(target_os = "linux")]
            blobs_dir: OnceLock::new(),
            #[cfg(target_os = "linux")]
            actions_dir: OnceLock::new(),
        })
    }

    #[cfg(target_os = "linux")]
    fn stat_mmap(&self) -> Option<&MmapStatTable> {
        self.stat_table
            .get_or_init(|| {
                if !self.root_intact() {
                    return None;
                }
                MmapStatTable::open(&self.layout.stat_table(), &self.layout.tmp())
            })
            .as_ref()
    }

    #[cfg(target_os = "linux")]
    fn stat_rel_mmap(&self) -> Option<&MmapStatTable> {
        self.stat_rel_table
            .get_or_init(|| {
                if !self.root_intact() {
                    return None;
                }
                MmapStatTable::open(&self.layout.stat_rel_table(), &self.layout.tmp())
            })
            .as_ref()
    }

    #[cfg(target_os = "linux")]
    fn clean_mmap(&self) -> Option<&MmapStatTable> {
        self.clean_table
            .get_or_init(|| {
                if !self.root_intact() {
                    return None;
                }
                MmapStatTable::open(&self.layout.worktree_clean_table(), &self.layout.tmp())
            })
            .as_ref()
    }

    pub fn root_intact(&self) -> bool {
        if !self.existing_only {
            return true;
        }
        let Some(expected) = self.root_id else {
            return false;
        };
        let Ok(metadata) = fs::metadata(&self.layout.root) else {
            return false;
        };
        (metadata.dev(), metadata.ino()) == expected && self.layout.version_file().is_file()
    }

    fn ensure_intact(&self, path: &Path) -> Result<(), StoreError> {
        if self.root_intact() {
            Ok(())
        } else {
            Err(StoreError::Io(path.to_path_buf(), io::Error::from(io::ErrorKind::NotFound)))
        }
    }

    pub fn write_atomic_checked(&self, path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
        self.ensure_intact(path)?;
        let parent = path.parent().expect("atomic write target has a parent");
        let (temporary, mut file) = create_temp_file(parent, "write", mode).map_err(io_at(path))?;
        let result = (|| {
            file.write_all(bytes)?;
            file.set_permissions(fs::Permissions::from_mode(mode))?;
            drop(file);
            if !self.root_intact() {
                return Err(io::Error::from(io::ErrorKind::NotFound));
            }
            fs::rename(&temporary, path)
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        result.map_err(io_at(path))
    }

    pub fn write_immutable_atomic_checked(&self, path: &Path, bytes: &[u8], mode: u32) -> Result<(), StoreError> {
        self.ensure_intact(path)?;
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
        if !self.root_intact() {
            let _ = fs::remove_file(&temporary);
            return Err(StoreError::Io(path.to_path_buf(), io::Error::from(io::ErrorKind::NotFound)));
        }
        commit_immutable(&temporary, path, mode & 0o111 != 0).map_err(io_at(path))
    }

    pub fn check_worktree_clean(&self, metadata: &fs::Metadata, scope_tag: u64) -> Option<Digest> {
        #[cfg(target_os = "linux")]
        if let Some(table) = self.clean_mmap()
            && let Some((flags, digest)) = table.get(metadata.dev(), metadata.ino(), metadata.size(), mtime_nanos(metadata), scope_tag)
            && flags == 1
        {
            return Some(digest);
        }
        let _ = (metadata, scope_tag);
        None
    }

    pub fn worktree_scope_tag(ws: &[u8], target: &[u8], alias: Option<&str>) -> u64 {
        let mut h = Sha256::new();
        h.field("ws", ws);
        h.field("target", target);
        if let Some(alias) = alias {
            h.field("alias", alias.as_bytes());
        }
        let d = h.finish();
        u64::from_le_bytes(d.0[0..8].try_into().expect("8"))
    }

    fn note_relocating_worktree_clean(
        &self,
        meta: &fs::Metadata,
        roots: &nanorust::roots::Roots,
        held: &[bool; nanorust::roots::Root::COUNT],
        alias: Option<&str>,
        offsets_empty: bool,
        digest: &Digest,
    ) {
        if !held[nanorust::roots::Root::Ws as usize]
            && !held[nanorust::roots::Root::Target as usize]
            && let (Some(ws), Some(target)) = (roots.get(nanorust::roots::Root::Ws), roots.get(nanorust::roots::Root::Target))
        {
            let tag = Self::worktree_scope_tag(ws.as_bytes(), target.as_bytes(), alias);
            self.note_worktree_clean(meta, tag, digest);
            if offsets_empty && alias.is_some() {
                let plain_tag = Self::worktree_scope_tag(ws.as_bytes(), target.as_bytes(), None);
                self.note_worktree_clean(meta, plain_tag, digest);
            }
        }
    }

    pub fn note_worktree_clean(&self, metadata: &fs::Metadata, scope_tag: u64, digest: &Digest) {
        #[cfg(target_os = "linux")]
        if let Some(table) = self.clean_mmap() {
            table.put(
                metadata.dev(),
                metadata.ino(),
                metadata.size(),
                mtime_nanos(metadata),
                scope_tag,
                1,
                digest,
            );
            return;
        }
        let _ = (metadata, scope_tag, digest);
    }

    pub fn file_digest(&self, path: &Path) -> Result<Digest, StoreError> {
        if let (Ok(cached_path), Ok(cached_hex)) = (
            std::env::var("NANORUST_CACHED_BACKEND_PATH"),
            std::env::var("NANORUST_CACHED_BACKEND_DIGEST"),
        ) && Path::new(&cached_path) == path
            && let Some(digest) = Digest::from_hex(&cached_hex)
        {
            return Ok(digest);
        }
        let metadata = fs::metadata(path).map_err(io_at(path))?;
        self.file_digest_with_meta(path, &metadata)
    }

    #[cfg(target_os = "linux")]
    pub fn file_digest_cached_stat(&self, dev: u64, ino: u64, size: u64, mtime_ns: i64) -> Option<Digest> {
        let table = self.stat_mmap()?;
        table
            .get(dev, ino, size, i128::from(mtime_ns), 0)
            .and_then(|(tag, digest)| (tag == 1).then_some(digest))
    }

    pub fn file_digest_with_meta(&self, path: &Path, metadata: &fs::Metadata) -> Result<Digest, StoreError> {
        let dev = metadata.dev();
        let ino = metadata.ino();
        let size = metadata.size();
        let mtime = mtime_nanos(metadata);
        #[cfg(target_os = "linux")]
        if let Some(table) = self.stat_mmap()
            && let Some((1, digest)) = table.get(dev, ino, size, mtime, 0)
        {
            return Ok(digest);
        }
        #[cfg(not(target_os = "linux"))]
        {
            let record = self.layout.stat(dev, ino);
            let stamp = format!("{size} {mtime}");
            if let Ok(text) = fs::read_to_string(&record)
                && let Some(hex) = text.trim().strip_prefix(&stamp).and_then(|rest| rest.strip_prefix(' '))
                && let Some(digest) = Digest::from_hex(hex)
            {
                return Ok(digest);
            }
        }
        let file = fs::File::open(path).map_err(io_at(path))?;
        let (digest, bytes) = hash_reader(file).map_err(io_at(path))?;
        let after = fs::metadata(path).map_err(io_at(path))?;
        let settled = metadata
            .modified()
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age >= STAT_SETTLED);
        if bytes == size && after.size() == size && mtime_nanos(&after) == mtime && settled {
            #[cfg(target_os = "linux")]
            if let Some(table) = self.stat_mmap() {
                table.put(dev, ino, size, mtime, 0, 1, &digest);
                return Ok(digest);
            }
            let record = self.layout.stat(dev, ino);
            let stamp = format!("{size} {mtime}");
            let _ = self.write_atomic_checked(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
        }
        Ok(digest)
    }

    pub fn note_rlib_rmeta(&self, path: &Path, digest: &Digest) {
        #[cfg(target_os = "linux")]
        {
            if !self.root_intact() {
                return;
            }
            if let Ok(metadata) = fs::metadata(path)
                && let Some(table) = self.stat_mmap()
            {
                table.put(
                    metadata.dev(),
                    metadata.ino(),
                    metadata.size(),
                    mtime_nanos(&metadata),
                    RLIB_RMETA_STAT_AUX,
                    1,
                    digest,
                );
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (path, digest);
        }
    }

    pub fn rlib_rmeta_digest(&self, path: &Path) -> Option<Digest> {
        let path_str = path.to_str()?;
        #[cfg(target_os = "linux")]
        {
            let metadata = fs::metadata(path).ok()?;
            let dev = metadata.dev();
            let ino = metadata.ino();
            let size = metadata.size();
            let mtime = mtime_nanos(&metadata);
            if let Some(table) = self.stat_mmap()
                && let Some((1, digest)) = table.get(dev, ino, size, mtime, RLIB_RMETA_STAT_AUX)
            {
                return Some(digest);
            }
            let digest = nanorust::derive::rlib_rmeta_digest(path_str)?;
            if let Ok(after) = fs::metadata(path)
                && after.size() == size
                && mtime_nanos(&after) == mtime
                && let Some(table) = self.stat_mmap()
            {
                let settled = metadata
                    .modified()
                    .ok()
                    .and_then(|modified| SystemTime::now().duration_since(modified).ok())
                    .is_some_and(|age| age >= STAT_SETTLED);
                if settled {
                    table.put(dev, ino, size, mtime, RLIB_RMETA_STAT_AUX, 1, &digest);
                }
            }
            Some(digest)
        }
        #[cfg(not(target_os = "linux"))]
        {
            nanorust::derive::rlib_rmeta_digest(path_str)
        }
    }

    pub fn note_written(&self, path: &Path, digest: &Digest) {
        if !self.root_intact() {
            return;
        }
        if let Ok(metadata) = fs::metadata(path) {
            #[cfg(target_os = "linux")]
            if let Some(table) = self.stat_mmap() {
                table.put(
                    metadata.dev(),
                    metadata.ino(),
                    metadata.size(),
                    mtime_nanos(&metadata),
                    0,
                    1,
                    digest,
                );
                return;
            }
            let record = self.layout.stat(metadata.dev(), metadata.ino());
            let stamp = format!("{} {}", metadata.size(), mtime_nanos(&metadata));
            let _ = self.write_atomic_checked(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
        }
    }

    #[cfg(target_os = "linux")]
    fn blobs_dir_fd(&self) -> Option<&DirFd> {
        if let Some(fd) = self.blobs_dir.get() {
            return Some(fd);
        }
        let opened = DirFd::open(&self.layout.blobs())?;
        let _ = self.blobs_dir.set(opened);
        self.blobs_dir.get()
    }

    #[cfg(target_os = "linux")]
    fn actions_dir_fd(&self) -> Option<&DirFd> {
        if let Some(fd) = self.actions_dir.get() {
            return Some(fd);
        }
        let opened = DirFd::open(&self.layout.actions())?;
        let _ = self.actions_dir.set(opened);
        self.actions_dir.get()
    }

    pub fn has_blob(&self, digest: &Digest) -> bool {
        #[cfg(target_os = "linux")]
        {
            if let Some(bfd) = self.blobs_dir_fd() {
                let mut rel = [0u8; 68];
                write_blob_rel_cstr(digest, &mut rel);
                return bfd.stat_cstr(&rel).is_some_and(|st| st.is_file());
            }
        }
        self.layout.blob(digest).is_file()
    }

    pub fn open_blob_fast(&self, digest: &Digest) -> io::Result<fs::File> {
        #[cfg(target_os = "linux")]
        {
            if let Some(bfd) = self.blobs_dir_fd() {
                let mut rel = [0u8; 68];
                write_blob_rel_cstr(digest, &mut rel);
                let fd = unsafe { openat(bfd.0, rel.as_ptr() as *const std::ffi::c_char, O_RDONLY | O_CLOEXEC) };
                if fd >= 0 {
                    return Ok(unsafe { <fs::File as std::os::unix::io::FromRawFd>::from_raw_fd(fd) });
                }
                return Err(io::Error::last_os_error());
            }
        }
        fs::File::open(self.layout.blob(digest))
    }

    pub fn open_action_fast(&self, key: &Digest) -> io::Result<fs::File> {
        #[cfg(target_os = "linux")]
        {
            if let Some(afd) = self.actions_dir_fd() {
                let mut rel = [0u8; 68];
                write_blob_rel_cstr(key, &mut rel);
                let fd = unsafe { openat(afd.0, rel.as_ptr() as *const std::ffi::c_char, O_RDONLY | O_CLOEXEC) };
                if fd >= 0 {
                    return Ok(unsafe { <fs::File as std::os::unix::io::FromRawFd>::from_raw_fd(fd) });
                }
                return Err(io::Error::last_os_error());
            }
        }
        fs::File::open(self.layout.action(key))
    }

    pub fn note_stored_bytes(&self, written_bytes: u64) {
        if written_bytes == 0 || std::env::var("NANORUST_BG_GC").is_ok_and(|value| value == "0") {
            return;
        }
        let budget = crate::storecmd::store_budget_bytes();
        if budget == 0 {
            return;
        }
        let step = (budget / 64).clamp(4096, 32 * 1024 * 1024);
        let prev = self.stored_delta_bytes.fetch_add(written_bytes, Ordering::Relaxed);
        let total = prev.saturating_add(written_bytes);
        let est_path = self.layout.root.join(crate::storecmd::BG_GC_EST_FILE);
        let est_exists = est_path.is_file();
        if total < step && est_exists {
            return;
        }
        let delta = self.stored_delta_bytes.swap(0, Ordering::Relaxed);
        if !est_exists {
            let _ = crate::storecmd::spawn_bg_gc(&self.layout.root, budget);
            return;
        }
        let est = fs::read_to_string(&est_path)
            .ok()
            .and_then(|text| text.trim().parse::<u64>().ok())
            .unwrap_or(0);
        let new_est = est.saturating_add(delta);
        let _ = write_atomic(
            &est_path,
            format!(
                "{new_est}
"
            )
            .as_bytes(),
            0o644,
        );
        if nanorust::retain::should_trigger_bg_gc(new_est, budget) {
            let _ = crate::storecmd::spawn_bg_gc(&self.layout.root, budget);
        }
    }

    pub fn store_file_as_blob(&self, source: &Path, digest: &Digest, raw_bytes: u64, executable: bool) -> Result<(), StoreError> {
        let blob = self.layout.blob(digest);
        let mode = if executable { 0o555 } else { 0o444 };
        if blob.is_file() {
            if executable {
                ensure_executable_blob(&blob);
            }
            return Ok(());
        }
        if raw_bytes <= BLOB_COMPRESS_IN_MEM_MAX_BYTES && nanorust::lz4::compression_enabled() {
            let raw = fs::read(source).map_err(io_at(source))?;
            let encoded = nanorust::lz4::maybe_compress(&raw);
            self.write_immutable_atomic_checked(&blob, &encoded, mode)?;
            self.note_stored_bytes(encoded.len() as u64);
            return Ok(());
        }
        let temporary = self.layout.tmp().join(temporary_name("blob-file"));
        let res = (|| -> Result<(), StoreError> {
            copy_file_fast(source, &temporary).map_err(io_at(source))?;
            #[cfg(target_os = "linux")]
            if raw_bytes >= SPARSE_PUNCH_MIN_FILE_BYTES {
                punch_zero_holes(&temporary);
            }
            fs::set_permissions(&temporary, fs::Permissions::from_mode(mode)).map_err(io_at(&temporary))?;
            commit_immutable(&temporary, &blob, executable).map_err(io_at(&blob))
        })();
        if res.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        res?;
        self.note_stored_bytes(raw_bytes);
        Ok(())
    }

    pub fn put_blob(&self, bytes: &[u8]) -> Result<Digest, StoreError> {
        let digest = nanorust::sha256::digest(bytes);
        let path = self.layout.blob(&digest);
        if !path.is_file() {
            let encoded = nanorust::lz4::maybe_compress(bytes);
            self.write_immutable_atomic_checked(&path, &encoded, 0o444)?;
            self.note_stored_bytes(encoded.len() as u64);
        }
        Ok(digest)
    }

    pub fn ws_alias_allowed(&self, ws: &str, target: Option<&str>) -> bool {
        if std::env::var("NANORUST_NO_WS_ALIAS").is_ok_and(|value| value == "1") {
            return false;
        }
        let alias = self.ws_alias_path(ws);
        let plain_ws = nanorust::roots::plain(ws);
        if alias.len() != self.ws_sentinel().len() {
            return false;
        }
        if target.is_some_and(|dir| {
            let plain_target = nanorust::roots::plain(dir);
            plain_target == plain_ws || plain_target.starts_with(&format!("{plain_ws}/"))
        }) {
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
        self.ensure_intact(link)?;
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
        if !self.root_intact() {
            let _ = fs::remove_file(&temporary);
            return Err(StoreError::Io(link.to_path_buf(), io::Error::from(io::ErrorKind::NotFound)));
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
        self.write_immutable_atomic_checked(&path, &bytes, 0o444)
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
        let _ = self.note_written_relocated_meta(path, digest, alias);
    }

    pub fn note_written_relocated_meta(&self, path: &Path, digest: &Digest, alias: &str) -> Option<fs::Metadata> {
        let metadata = fs::metadata(path).ok()?;
        if self.root_intact() {
            let tag = nanorust::sha256::digest(alias.as_bytes()).hex();
            self.note_written_relocated_with_meta(&metadata, digest, &tag[..16]);
        }
        Some(metadata)
    }

    pub fn note_written_relocated_with_meta(&self, metadata: &fs::Metadata, digest: &Digest, alias_tag: &str) {
        #[cfg(target_os = "linux")]
        if let Some(table) = self.stat_rel_mmap() {
            let aux = tag_u64(alias_tag.as_bytes());
            table.put(
                metadata.dev(),
                metadata.ino(),
                metadata.size(),
                mtime_nanos(metadata),
                aux,
                1,
                digest,
            );
            return;
        }
        let record = self.layout.stat_relocated(metadata.dev(), metadata.ino());
        let stamp = format!("{} {} {}", metadata.size(), mtime_nanos(metadata), alias_tag);
        let _ = self.write_atomic_checked(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
    }

    pub fn file_digest_relocating(&self, path: &Path, alias: &str) -> Result<Digest, StoreError> {
        let metadata = fs::metadata(path).map_err(io_at(path))?;
        let tag = nanorust::sha256::digest(alias.as_bytes()).hex();
        let tag_prefix = &tag[..16];
        #[cfg(target_os = "linux")]
        if let Some(table) = self.stat_rel_mmap() {
            let aux = tag_u64(tag_prefix.as_bytes());
            if let Some((1, digest)) = table.get(metadata.dev(), metadata.ino(), metadata.size(), mtime_nanos(&metadata), aux) {
                return Ok(digest);
            }
        }
        let record = self.layout.stat_relocated(metadata.dev(), metadata.ino());
        let stamp = format!("{} {} {}", metadata.size(), mtime_nanos(&metadata), tag_prefix);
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
        let table = bmh_table(from);
        let mut file = fs::File::open(path).map_err(io_at(path))?;
        let mut hasher = Sha256::new();
        let keep_max = from.len().saturating_sub(1);
        let chunk_size = usize::try_from(metadata.size())
            .unwrap_or(HASH_CHUNK_BYTES)
            .clamp(4096, HASH_CHUNK_BYTES);
        let mut window: Vec<u8> = Vec::with_capacity(chunk_size + keep_max);
        let mut buffer = vec![0u8; chunk_size];
        let mut emitted = 0u64;
        let mut scratch = Vec::new();
        loop {
            let read = file.read(&mut buffer).map_err(io_at(path))?;
            if read == 0 {
                break;
            }
            window.extend_from_slice(&buffer[..read]);
            scratch.clear();
            replace_fixed_offsets_with(&mut window, from, to, &table, emitted, &mut scratch);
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
            #[cfg(target_os = "linux")]
            if let Some(table) = self.stat_rel_mmap() {
                let aux = tag_u64(tag_prefix.as_bytes());
                table.put(
                    metadata.dev(),
                    metadata.ino(),
                    metadata.size(),
                    mtime_nanos(&metadata),
                    aux,
                    1,
                    &digest,
                );
                return Ok(digest);
            }
            let _ = self.write_atomic_checked(&record, format!("{stamp} {}\n", digest.hex()).as_bytes(), 0o644);
        }
        Ok(digest)
    }

    pub fn ingest_relocating(
        &self,
        path: &Path,
        roots: &nanorust::roots::Roots,
        held: &mut [bool; nanorust::roots::Root::COUNT],
        alias: Option<&str>,
    ) -> Result<(Digest, u64), StoreError> {
        self.ensure_intact(&self.layout.root)?;
        let sentinel = self.ws_sentinel();
        let meta = fs::metadata(path).map_err(io_at(path))?;
        if meta.len() <= BLOB_COMPRESS_IN_MEM_MAX_BYTES && nanorust::lz4::compression_enabled() {
            if self.existing_only && !self.root_intact() {
                return Err(StoreError::Io(path.to_path_buf(), io::Error::from(io::ErrorKind::NotFound)));
            }
            let mut raw = fs::read(path).map_err(io_at(path))?;
            let rmeta_digest = path
                .extension()
                .is_some_and(|ext| ext == "rlib")
                .then(|| nanorust::derive::rlib_rmeta_digest_bytes(&raw))
                .flatten();
            let alias_bytes = alias.map(str::as_bytes);
            let sentinel_bytes = sentinel.as_bytes();
            if let Some(from) = alias_bytes {
                assert_eq!(from.len(), sentinel_bytes.len());
            }
            let mut offsets: Vec<u64> = Vec::new();
            if let Some(from) = alias_bytes
                && !from.is_empty()
            {
                let table = bmh_table(from);
                replace_fixed_offsets_with(&mut raw, from, sentinel_bytes, &table, 0, &mut offsets);
            }
            roots.held_in(&raw, held);
            let digest = nanorust::sha256::digest(&raw);
            let total = raw.len() as u64;
            if !offsets.is_empty() {
                self.write_offsets(&digest, &offsets)?;
            }
            let blob = self.layout.blob(&digest);
            if !blob.is_file() {
                let encoded = nanorust::lz4::maybe_compress(&raw);
                self.write_immutable_atomic_checked(&blob, &encoded, 0o444)?;
                self.note_stored_bytes(encoded.len() as u64);
            }
            if let Some(alias) = alias {
                self.note_written_relocated(path, &digest, alias);
            }
            if offsets.is_empty() {
                self.note_written(path, &digest);
            }
            if let Some(rmeta) = rmeta_digest {
                self.note_rlib_rmeta(path, &rmeta);
            }
            self.note_relocating_worktree_clean(&meta, roots, held, alias, offsets.is_empty(), &digest);
            return Ok((digest, total));
        }
        let (temporary, mut output) = create_temp_file(&self.layout.tmp(), "ingest", 0o600).map_err(io_at(path))?;
        let result = (|| -> Result<(Digest, u64, Vec<u64>), StoreError> {
            let mut input = fs::File::open(path).map_err(io_at(path))?;
            let file_size = meta.len();
            let mut hasher = Sha256::new();
            let alias_bytes = alias.map(str::as_bytes);
            let sentinel_bytes = sentinel.as_bytes();
            if let Some(from) = alias_bytes {
                assert_eq!(from.len(), sentinel_bytes.len());
            }
            let alias_table = alias_bytes.filter(|bytes| !bytes.is_empty()).map(bmh_table);
            let overlap = nanorust::roots::ROOT_BYTES_MAX.max(alias_bytes.map_or(0, <[u8]>::len));
            let keep_max = overlap.saturating_sub(1);
            let chunk_size = usize::try_from(file_size).unwrap_or(HASH_CHUNK_BYTES).clamp(4096, HASH_CHUNK_BYTES);
            let mut window: Vec<u8> = Vec::with_capacity(chunk_size + overlap);
            let mut buffer = vec![0u8; chunk_size];
            let mut emitted = 0u64;
            let mut offsets: Vec<u64> = Vec::new();
            loop {
                if self.existing_only && !self.root_intact() {
                    return Err(StoreError::Io(temporary.clone(), io::Error::from(io::ErrorKind::NotFound)));
                }
                let read = input.read(&mut buffer).map_err(io_at(path))?;
                if read == 0 {
                    break;
                }
                window.extend_from_slice(&buffer[..read]);
                if let (Some(from), Some(table)) = (alias_bytes, &alias_table) {
                    replace_fixed_offsets_with(&mut window, from, sentinel_bytes, table, emitted, &mut offsets);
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
            self.ensure_intact(&temporary)?;
            let digest = hasher.finish();
            if !offsets.is_empty() {
                self.write_offsets(&digest, &offsets)?;
            }
            let blob = self.layout.blob(&digest);
            if blob.is_file() {
                let _ = fs::remove_file(&temporary);
            } else if emitted <= BLOB_COMPRESS_IN_MEM_MAX_BYTES && nanorust::lz4::compression_enabled() {
                let raw = fs::read(&temporary).map_err(io_at(&temporary))?;
                let _ = fs::remove_file(&temporary);
                let encoded = nanorust::lz4::maybe_compress(&raw);
                self.write_immutable_atomic_checked(&blob, &encoded, 0o444)?;
                self.note_stored_bytes(encoded.len() as u64);
            } else {
                #[cfg(target_os = "linux")]
                if emitted >= SPARSE_PUNCH_MIN_FILE_BYTES {
                    punch_zero_holes(&temporary);
                }
                self.ensure_intact(&blob)?;
                fs::set_permissions(&temporary, fs::Permissions::from_mode(0o444)).map_err(io_at(&temporary))?;
                self.ensure_intact(&blob)?;
                commit_immutable(&temporary, &blob, false).map_err(io_at(&blob))?;
                self.note_stored_bytes(emitted);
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
        self.note_relocating_worktree_clean(&meta, roots, held, alias, offsets.is_empty(), &digest);
        Ok((digest, total))
    }

    pub fn ingest_worktree_output(
        &self,
        path: &Path,
        ws_needle: &[u8],
        target_needle: &[u8],
        alias: Option<&str>,
        executable: bool,
    ) -> Result<(Digest, Vec<u64>), String> {
        self.ensure_intact(&self.layout.root).map_err(|error| error.to_string())?;
        let sentinel = self.ws_sentinel();
        let alias_bytes = alias.map(str::as_bytes);
        let sentinel_bytes = sentinel.as_bytes();
        if let Some(from) = alias_bytes {
            assert_eq!(from.len(), sentinel_bytes.len());
        }
        let alias_table = alias_bytes.filter(|bytes| !bytes.is_empty()).map(bmh_table);
        let ws_table = (!ws_needle.is_empty()).then(|| bmh_table(ws_needle));
        let target_table = (!target_needle.is_empty()).then(|| bmh_table(target_needle));
        let mut input = fs::File::open(path).map_err(|error| format!("{}: {error}", path.display()))?;
        let meta = input.metadata().map_err(|error| format!("{}: {error}", path.display()))?;
        let file_size = meta.len();
        let mtime = mtime_nanos(&meta);
        let overlap = ws_needle.len().max(target_needle.len()).max(alias_bytes.map_or(0, <[u8]>::len));
        let keep_max = overlap.saturating_sub(1);
        let chunk_size = usize::try_from(file_size).unwrap_or(HASH_CHUNK_BYTES).clamp(4096, HASH_CHUNK_BYTES);
        let (digest, emitted, offsets) = if let Some(scanned) = scan_worktree_mmap(
            &input,
            file_size,
            path,
            ws_needle,
            ws_table.as_ref(),
            target_needle,
            target_table.as_ref(),
            alias_bytes,
            alias_table.as_ref(),
            sentinel_bytes,
        ) {
            drop(input);
            scanned?
        } else {
            let mut hasher = Sha256::new();
            let mut window: Vec<u8> = Vec::with_capacity(chunk_size + overlap);
            let mut buffer = vec![0u8; chunk_size];
            let mut emitted = 0u64;
            let mut offsets: Vec<u64> = Vec::new();
            loop {
                let read = input.read(&mut buffer).map_err(|error| error.to_string())?;
                if read == 0 {
                    break;
                }
                window.extend_from_slice(&buffer[..read]);
                if let (Some(from), Some(table)) = (alias_bytes, &alias_table) {
                    replace_fixed_offsets_with(&mut window, from, sentinel_bytes, table, emitted, &mut offsets);
                }
                if ws_table
                    .as_ref()
                    .is_some_and(|table| contains_bytes_with(&window, ws_needle, table))
                    || target_table
                        .as_ref()
                        .is_some_and(|table| contains_bytes_with(&window, target_needle, table))
                {
                    return Err(format!("{} holds the workspace or target path", path.display()));
                }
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
            drop(input);
            (hasher.finish(), emitted, offsets)
        };
        let relocated = !offsets.is_empty();
        if relocated {
            self.write_offsets(&digest, &offsets).map_err(|error| error.to_string())?;
        }
        let blob = self.layout.blob(&digest);
        let blob_mode = if executable { 0o555 } else { 0o444 };
        if blob.is_file() {
            if executable
                && let Ok(blob_meta) = fs::metadata(&blob)
                && blob_meta.permissions().mode() & 0o111 == 0
            {
                let _ = fs::set_permissions(&blob, fs::Permissions::from_mode(0o555));
            }
            return Ok((digest, offsets));
        }
        if emitted <= BLOB_COMPRESS_IN_MEM_MAX_BYTES && nanorust::lz4::compression_enabled() {
            let mut raw = fs::read(path).map_err(|error| error.to_string())?;
            if raw.len() as u64 != emitted {
                return Err(format!("{} changed while storing", path.display()));
            }
            if relocated {
                patch_in_memory(&mut raw, &offsets, alias_bytes.expect("relocated has alias"), sentinel_bytes)
                    .map_err(|error| error.to_string())?;
            }
            let after = fs::metadata(path).map_err(|error| error.to_string())?;
            if after.len() != file_size || mtime_nanos(&after) != mtime {
                return Err(format!("{} changed while storing", path.display()));
            }
            if blob.is_file() {
                if executable {
                    ensure_executable_blob(&blob);
                }
            } else {
                let encoded = nanorust::lz4::maybe_compress(&raw);
                self.write_immutable_atomic_checked(&blob, &encoded, blob_mode)
                    .map_err(|error| error.to_string())?;
                self.note_stored_bytes(encoded.len() as u64);
            }
            return Ok((digest, offsets));
        }
        let temporary = self.layout.tmp().join(temporary_name("wt-ingest"));
        let copied_result = (|| -> Result<(), String> {
            let patch = if relocated {
                Some((offsets.as_slice(), alias_bytes.expect("relocated has alias"), sentinel_bytes))
            } else {
                None
            };
            copy_and_patch_file(path, &temporary, Some(emitted), patch, None, PARALLEL_COPY_THREADS_MAX)
                .map_err(|error| error.to_string())?;
            punch_zero_holes(&temporary);
            let after = fs::metadata(path).map_err(|error| error.to_string())?;
            if after.len() != file_size || mtime_nanos(&after) != mtime {
                return Err(format!("{} changed while storing", path.display()));
            }
            if blob.is_file() {
                let _ = fs::remove_file(&temporary);
                if executable
                    && let Ok(blob_meta) = fs::metadata(&blob)
                    && blob_meta.permissions().mode() & 0o111 == 0
                {
                    let _ = fs::set_permissions(&blob, fs::Permissions::from_mode(0o555));
                }
            } else {
                self.ensure_intact(&blob).map_err(|error| error.to_string())?;
                fs::set_permissions(&temporary, fs::Permissions::from_mode(blob_mode)).map_err(|error| error.to_string())?;
                self.ensure_intact(&blob).map_err(|error| error.to_string())?;
                commit_immutable(&temporary, &blob, executable).map_err(|error| error.to_string())?;
                self.note_stored_bytes(emitted);
            }
            Ok(())
        })();
        if copied_result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        copied_result?;
        Ok((digest, offsets))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn stage_relocated_blob(
        &self,
        digest: &Digest,
        offsets: &[u64],
        bytes: u64,
        staging: &Path,
        executable: bool,
        ws: &str,
        abort: Option<&AtomicBool>,
    ) -> Result<String, StoreError> {
        self.stage_relocated_blob_with_threads(digest, offsets, bytes, staging, executable, ws, abort, PARALLEL_COPY_THREADS_MAX)
    }

    #[cfg(target_os = "linux")]
    pub fn prepare_relocated_batch<'a>(
        &self,
        specs: &[(Digest, &'a [u64], u64, PathBuf, bool)],
        ws: &str,
        abort: &AtomicBool,
    ) -> RelocatedBatch<'a> {
        let Ok(alias) = self.ensure_ws_alias(ws) else {
            return RelocatedBatch::empty(specs.len());
        };
        let sentinel = self.ws_sentinel();
        if alias.len() != sentinel.len() {
            return RelocatedBatch::empty(specs.len());
        }
        let sentinel_bytes = sentinel.into_bytes();
        let alias_bytes = alias.as_bytes().to_vec();
        let mut ready_aliases: Vec<Option<String>> = vec![None; specs.len()];
        let mut files: Vec<RelocatedFileJob<'a>> = Vec::with_capacity(specs.len());
        let mut order: Vec<usize> = (0..specs.len()).collect();
        order.sort_by(|&a, &b| specs[b].2.cmp(&specs[a].2).then_with(|| a.cmp(&b)));
        enum PrepItem<'a> {
            Ready(usize),
            Job(RelocatedFileJob<'a>),
        }
        let prep_one = |spec_idx: usize| -> Option<PrepItem<'a>> {
            if abort.load(Ordering::Relaxed) {
                return None;
            }
            let (digest, offsets, expected_len, staging, executable) = &specs[spec_idx];
            let source = self.layout.blob(digest);
            let mut src_file = fs::File::open(&source).ok()?;
            let src_meta = src_file.metadata().ok()?;
            let size = src_meta.len();
            if file_starts_with_lz4(&mut src_file).ok()? {
                let mode = if *executable { 0o755 } else { 0o644 };
                return Some(PrepItem::Job(RelocatedFileJob {
                    spec_idx,
                    staging: staging.clone(),
                    offsets,
                    mode,
                    done_ok: AtomicBool::new(false),
                    work: RelocatedWork::Lz4 {
                        src_file: std::sync::Mutex::new(Some(src_file)),
                        disk_len: size,
                        expected_len: *expected_len,
                    },
                }));
            }
            if size != *expected_len {
                return None;
            }
            let mut dst_file = fs::OpenOptions::new().create_new(true).read(true).write(true).open(staging).ok()?;
            let mode = if *executable { 0o755 } else { 0o644 };
            use std::os::fd::AsRawFd;
            let src_fd = src_file.as_raw_fd();
            let dst_fd = dst_file.as_raw_fd();
            let src_dev = src_meta.dev();
            let cloned = if REFLINK_UNSUPPORTED_DEV.load(Ordering::Relaxed) == src_dev {
                false
            } else if unsafe { ioctl(dst_fd, FICLONE, src_fd) } == 0 {
                true
            } else {
                if matches!(io::Error::last_os_error().raw_os_error(), Some(95 | 18 | 22)) {
                    REFLINK_UNSUPPORTED_DEV.store(src_dev, Ordering::Relaxed);
                }
                false
            };
            if cloned {
                let ok = patch_file_offsets(&mut dst_file, offsets, &sentinel_bytes, &alias_bytes).is_ok()
                    && dst_file.set_permissions(fs::Permissions::from_mode(mode)).is_ok();
                if ok {
                    return Some(PrepItem::Ready(spec_idx));
                }
                drop(dst_file);
                let _ = fs::remove_file(staging);
                return None;
            }
            let total = size as i64;
            let is_sparse = total > 0 && src_meta.blocks().saturating_mul(512) < size;
            let extents = if total == 0 {
                Vec::new()
            } else if is_sparse {
                sparse_extents(src_fd, total).unwrap_or_else(|| vec![(0, total)])
            } else {
                vec![(0, total)]
            };
            if is_sparse {
                if dst_file.set_len(size).is_err() {
                    drop(dst_file);
                    let _ = fs::remove_file(staging);
                    return None;
                }
            } else {
                let allocated = total > 0 && unsafe { fallocate(dst_fd, 0, 0, total) } == 0;
                if !allocated && dst_file.set_len(size).is_err() {
                    drop(dst_file);
                    let _ = fs::remove_file(staging);
                    return None;
                }
            }
            if extents.is_empty() {
                let ok = patch_file_offsets(&mut dst_file, offsets, &sentinel_bytes, &alias_bytes).is_ok()
                    && dst_file.set_permissions(fs::Permissions::from_mode(mode)).is_ok();
                if ok {
                    return Some(PrepItem::Ready(spec_idx));
                }
                drop(dst_file);
                let _ = fs::remove_file(staging);
                return None;
            }
            Some(PrepItem::Job(RelocatedFileJob {
                spec_idx,
                staging: staging.clone(),
                offsets,
                mode,
                done_ok: AtomicBool::new(false),
                work: RelocatedWork::Raw {
                    _src_file: src_file,
                    dst_file: std::sync::Mutex::new(Some(dst_file)),
                    src_fd,
                    dst_fd,
                    extents,
                },
            }))
        };
        let prepped: Vec<Option<PrepItem<'a>>> = if order.len() <= 1 {
            order.iter().map(|&idx| prep_one(idx)).collect()
        } else {
            let workers = crate::noop::max_workers().min(order.len());
            let next = AtomicUsize::new(0);
            let mut ordered: Vec<Option<PrepItem<'a>>> = (0..order.len()).map(|_| None).collect();
            let parts: Vec<Vec<(usize, Option<PrepItem<'a>>)>> = std::thread::scope(|scope| {
                let handles: Vec<_> = (0..workers)
                    .map(|_| {
                        let (order_ref, next_ref, prep_ref) = (&order, &next, &prep_one);
                        scope.spawn(move || {
                            let mut local = Vec::new();
                            loop {
                                let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                                let Some(&idx) = order_ref.get(pos) else {
                                    return local;
                                };
                                local.push((pos, prep_ref(idx)));
                            }
                        })
                    })
                    .collect();
                handles.into_iter().filter_map(|h| h.join().ok()).collect()
            });
            for part in parts {
                for (pos, item) in part {
                    ordered[pos] = item;
                }
            }
            ordered
        };
        for item in prepped.into_iter().flatten() {
            match item {
                PrepItem::Ready(spec_idx) => {
                    ready_aliases[spec_idx] = Some(alias.clone());
                }
                PrepItem::Job(job) => {
                    files.push(job);
                }
            }
        }
        RelocatedBatch {
            files,
            next_file: AtomicUsize::new(0),
            sentinel_bytes,
            alias_bytes,
            alias_path: alias,
            ready_aliases,
        }
    }

    #[cfg(not(target_os = "linux"))]
    pub fn prepare_relocated_batch<'a>(
        &self,
        specs: &[(Digest, &'a [u64], u64, PathBuf, bool)],
        _ws: &str,
        _abort: &AtomicBool,
    ) -> RelocatedBatch<'a> {
        RelocatedBatch {
            len: specs.len(),
            _offsets: std::marker::PhantomData,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn stage_relocated_blob_with_threads(
        &self,
        digest: &Digest,
        offsets: &[u64],
        bytes: u64,
        staging: &Path,
        executable: bool,
        ws: &str,
        abort: Option<&AtomicBool>,
        max_threads: usize,
    ) -> Result<String, StoreError> {
        let alias = self.ensure_ws_alias(ws)?;
        let sentinel = self.ws_sentinel();
        if alias.len() != sentinel.len() {
            return Err(StoreError::Corrupt(
                self.layout.blob(digest),
                "workspace alias length mismatch".to_string(),
            ));
        }
        let source = self.layout.blob(digest);
        let result = (|| -> io::Result<()> {
            let mut src_file = fs::File::open(&source)?;
            let disk_len = src_file.metadata()?.len();
            if file_starts_with_lz4(&mut src_file)? {
                let mut frame = Vec::with_capacity(usize::try_from(disk_len).unwrap_or(0));
                src_file.read_to_end(&mut frame)?;
                let mut decoded =
                    nanorust::lz4::decompress_frame(&frame).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err.to_string()))?;
                if decoded.len() as u64 != bytes && disk_len != bytes {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("blob has {} bytes, record says {bytes}", decoded.len()),
                    ));
                }
                patch_in_memory(&mut decoded, offsets, sentinel.as_bytes(), alias.as_bytes())?;
                fs::write(staging, &decoded)?;
            } else {
                drop(src_file);
                copy_and_patch_file(
                    &source,
                    staging,
                    Some(bytes),
                    Some((offsets, sentinel.as_bytes(), alias.as_bytes())),
                    abort,
                    max_threads,
                )?;
            }
            fs::set_permissions(staging, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 }))
        })();
        if result.is_err() {
            let _ = fs::remove_file(staging);
        }
        result.map_err(io_at(&source))?;
        Ok(alias)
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
        let parent = destination.parent().expect("restore target has a parent");
        let temporary = parent.join(temporary_name("restore"));
        let alias = self.stage_relocated_blob(digest, &offsets, bytes, &temporary, executable, ws, None)?;
        match fs::rename(&temporary, destination) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let _ = fs::remove_file(destination);
                if let Err(e2) = fs::rename(&temporary, destination) {
                    let _ = fs::remove_file(&temporary);
                    return Err(io_at(destination)(e2));
                }
            }
            Err(error) => {
                let _ = fs::remove_file(&temporary);
                return Err(io_at(destination)(error));
            }
        }
        self.note_written_relocated(destination, digest, &alias);
        Ok(())
    }

    pub fn read_blob(&self, digest: &Digest) -> Result<Vec<u8>, StoreError> {
        let path = self.layout.blob(digest);
        let raw = fs::read(&path).map_err(io_at(&path))?;
        if nanorust::lz4::is_frame(&raw) {
            nanorust::lz4::decompress_frame(&raw).map_err(|err| StoreError::Corrupt(path, err.to_string()))
        } else {
            Ok(raw)
        }
    }

    pub fn restore_blob(&self, digest: &Digest, bytes: u64, destination: &Path, executable: bool) -> Result<(), StoreError> {
        let source = self.layout.blob(digest);
        if let (Ok(src_meta), Ok(dst_meta)) = (fs::metadata(&source), fs::metadata(destination))
            && src_meta.dev() == dst_meta.dev()
            && src_meta.ino() == dst_meta.ino()
            && dst_meta.len() == bytes
            && (!executable || dst_meta.permissions().mode() & 0o111 != 0)
        {
            return Ok(());
        }
        let parent = destination.parent().expect("restore target has a parent");
        let temporary = parent.join(temporary_name("restore"));
        let result = (|| -> io::Result<()> {
            let copied = materialize_blob_file(&source, &temporary)?;
            if copied != bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("blob has {copied} bytes, record says {bytes}"),
                ));
            }
            fs::set_permissions(&temporary, fs::Permissions::from_mode(if executable { 0o755 } else { 0o644 }))?;
            match fs::rename(&temporary, destination) {
                Ok(()) => Ok(()),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                    let _ = fs::remove_file(destination);
                    fs::rename(&temporary, destination)
                }
                Err(error) => Err(error),
            }
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        result.map_err(io_at(&source))?;
        self.note_written(destination, digest);
        Ok(())
    }

    pub fn write_dep_bundle(&self, key: &Digest, rows: &[nanorust::journal::DepBundleRow], env: &str) -> Result<(), StoreError> {
        if rows.is_empty() {
            return Ok(());
        }
        let mut sorted = rows.to_vec();
        sorted.sort_by(|left, right| left.path.cmp(&right.path));
        sorted.dedup_by(|left, right| left.path == right.path);
        let mut bytes = nanorust::journal::encode_dep_bundle(&sorted);
        crate::noop::append_env(&mut bytes, env);
        let path = self.layout.bundle(key);
        if path.is_file() {
            return Ok(());
        }
        self.write_immutable_atomic_checked(&path, &bytes, 0o444)
    }

    pub fn hydrate_dep_bundle(&self, key: &Digest, target_dir: &Path) -> Option<usize> {
        use std::os::unix::ffi::OsStrExt;
        let path = self.layout.bundle(key);
        let mapped = nanorust::journal::MappedBytes::open(&path).ok()?;
        let view = nanorust::journal::DepBundleView::open(crate::noop::check_env(&mapped)?.0)?;
        let count = view.len();
        if count == 0 {
            return Some(0);
        }
        let mut parents: Vec<&[u8]> = Vec::new();
        for index in 0..count {
            let rel = view.path(index);
            if let Some(pos) = rel.iter().rposition(|&b| b == b'/') {
                parents.push(&rel[..pos]);
            }
        }
        parents.sort_unstable();
        parents.dedup();
        let mut leaf_parents: Vec<&[u8]> = Vec::with_capacity(parents.len());
        for idx in 0..parents.len() {
            let cur = parents[idx];
            let covered = parents
                .get(idx + 1)
                .is_some_and(|next| next.len() > cur.len() && next[cur.len()] == b'/' && &next[..cur.len()] == cur);
            if !covered {
                leaf_parents.push(cur);
            }
        }
        if fs::create_dir_all(target_dir).is_err() {
            return None;
        }
        let cachedir_tag = target_dir.join("CACHEDIR.TAG");
        if !cachedir_tag.exists() {
            let _ = write_atomic(&cachedir_tag, b"Signature: 8a477f597d28d172789f06886806bc55\n", 0o644);
        }
        let dir_failed = AtomicBool::new(false);
        if leaf_parents.len() <= 2 {
            for rel_parent in &leaf_parents {
                if fs::create_dir_all(target_dir.join(std::ffi::OsStr::from_bytes(rel_parent))).is_err() {
                    return None;
                }
            }
        } else {
            let workers = crate::noop::max_workers().min(leaf_parents.len());
            let next_dir = AtomicUsize::new(0);
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    let (leaf_parents, next_dir, dir_failed) = (&leaf_parents, &next_dir, &dir_failed);
                    scope.spawn(move || {
                        loop {
                            if dir_failed.load(Ordering::Relaxed) {
                                return;
                            }
                            let idx = next_dir.fetch_add(1, Ordering::Relaxed);
                            let Some(rel_parent) = leaf_parents.get(idx) else {
                                return;
                            };
                            if fs::create_dir_all(target_dir.join(std::ffi::OsStr::from_bytes(rel_parent))).is_err() {
                                dir_failed.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                    });
                }
            });
            if dir_failed.load(Ordering::Relaxed) {
                return None;
            }
        }
        #[cfg(target_os = "linux")]
        let blobs_fd = DirFd::open(&self.layout.root.join("blobs"));
        #[cfg(target_os = "linux")]
        let target_fd = DirFd::open(target_dir);
        #[cfg(target_os = "linux")]
        let parent_fds: Vec<(&[u8], DirFd)> = if let Some(tfd) = target_fd.as_ref() {
            let mut open_cbuf = Vec::with_capacity(128);
            let mut list = Vec::with_capacity(parents.len().min(PARENT_FD_CAP));
            for &rel_parent in parents.iter().take(PARENT_FD_CAP) {
                if let Some(pfd) = tfd.open_subdir(rel_parent, &mut open_cbuf) {
                    list.push((rel_parent, pfd));
                }
            }
            list
        } else {
            Vec::new()
        };
        const BATCH: usize = 16;
        let threads = crate::noop::max_workers().min(count.div_ceil(BATCH).max(1));
        let next = AtomicUsize::new(0);
        let hydrated = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..threads {
                let (view, next, hydrated) = (&view, &next, &hydrated);
                #[cfg(target_os = "linux")]
                let (blobs_fd_ref, target_fd_ref, parent_fds_ref) = (blobs_fd.as_ref(), target_fd.as_ref(), &parent_fds);
                scope.spawn(move || {
                    #[cfg(target_os = "linux")]
                    let mut cbuf: Vec<u8> = Vec::with_capacity(128);
                    #[cfg(target_os = "linux")]
                    let mut blob_rel = [0u8; 68];
                    let mut local_hydrated = 0usize;
                    loop {
                        let start = next.fetch_add(BATCH, Ordering::Relaxed);
                        if start >= count {
                            break;
                        }
                        let end = (start + BATCH).min(count);
                        for index in start..end {
                            let digest = view.digest(index);
                            let executable = view.executable(index);
                            #[cfg(target_os = "linux")]
                            if let (Some(bfd), Some(tfd)) = (blobs_fd_ref, target_fd_ref) {
                                write_blob_rel_cstr(&digest, &mut blob_rel);
                                let Some(st) = bfd.stat_cstr(&blob_rel) else {
                                    continue;
                                };
                                if !st.is_file() {
                                    continue;
                                }
                                let blob_path = self.layout.blob(&digest);
                                let maybe_lz4 = st.size != view.size(index)
                                    || fs::File::open(&blob_path)
                                        .ok()
                                        .and_then(|mut file| file_starts_with_lz4(&mut file).ok())
                                        .unwrap_or(false);
                                if !maybe_lz4 {
                                    if executable && (st.mode & 0o111) == 0 {
                                        let _ = bfd.chmod_cstr(&blob_rel, 0o555);
                                    }
                                    let rel = view.path(index);
                                    let (dst_dir, dst_rel) = match rel.iter().rposition(|&b| b == b'/') {
                                        Some(pos) => match parent_fds_ref.binary_search_by_key(&&rel[..pos], |entry| entry.0) {
                                            Ok(pidx) => (&parent_fds_ref[pidx].1, &rel[pos + 1..]),
                                            Err(_) => (tfd, rel),
                                        },
                                        None => (tfd, rel),
                                    };
                                    if DirFd::prep_cstr(dst_rel, &mut cbuf) {
                                        match dst_dir.link_from_cstr(bfd, &blob_rel, &cbuf) {
                                            Ok(()) => {
                                                local_hydrated += 1;
                                                continue;
                                            }
                                            Err(EEXIST) => continue,
                                            Err(_) => {}
                                        }
                                    }
                                }
                            }
                            let blob = self.layout.blob(&digest);
                            let Ok(blob_meta) = fs::metadata(&blob) else {
                                continue;
                            };
                            let compressed = fs::File::open(&blob)
                                .ok()
                                .and_then(|mut file| file_starts_with_lz4(&mut file).ok())
                                .unwrap_or(false);
                            let logical_len = if compressed {
                                let Ok(len) = peek_blob_uncompressed_len(&blob) else {
                                    continue;
                                };
                                len
                            } else {
                                blob_meta.len()
                            };
                            if !blob_meta.is_file() || logical_len != view.size(index) {
                                continue;
                            }
                            if executable && !compressed && blob_meta.permissions().mode() & 0o111 == 0 {
                                let _ = fs::set_permissions(&blob, fs::Permissions::from_mode(0o555));
                            }
                            let dst = target_dir.join(std::ffi::OsStr::from_bytes(view.path(index)));
                            if dst.exists() {
                                continue;
                            }
                            if !compressed && fs::hard_link(&blob, &dst).is_ok() {
                                local_hydrated += 1;
                            } else if materialize_blob_file(&blob, &dst).is_ok() {
                                let mode = if executable { 0o755 } else { 0o644 };
                                let _ = fs::set_permissions(&dst, fs::Permissions::from_mode(mode));
                                local_hydrated += 1;
                            }
                        }
                    }
                    if local_hydrated > 0 {
                        hydrated.fetch_add(local_hydrated, Ordering::Relaxed);
                    }
                });
            }
        });
        Some(hydrated.load(Ordering::Relaxed))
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
        let encoded = action.encode();
        self.write_immutable_atomic_checked(&self.layout.action(key), &encoded, 0o444)?;
        self.note_stored_bytes(encoded.len() as u64);
        Ok(())
    }

    pub fn has_manifests(&self, pre_key: &Digest) -> bool {
        self.layout.manifest_dir(pre_key).is_dir()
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
            self.write_immutable_atomic_checked(&path, text.as_bytes(), 0o444)?;
        }
        Ok(digest)
    }

    pub fn append_event(&self, line: &str) {
        if !self.root_intact() {
            return;
        }
        append_line(&self.layout.events(), line);
    }

    #[allow(dead_code)]
    pub fn batch_blobs_by_shard(&self, digests: &[Digest], servers: &[String]) -> Vec<Vec<usize>> {
        nanorust::shard::group_by_owner(digests, servers)
    }

    #[allow(dead_code)]
    pub fn batch_blob_owners(&self, digests: &[Digest], servers: &[String]) -> Vec<usize> {
        nanorust::shard::owners_batch(digests, servers)
    }
}

pub fn append_line(path: &Path, line: &str) {
    assert!(!line.contains('\n'));
    if let Ok(mut file) = fs::File::options().create(true).append(true).open(path) {
        let _ = file.write_all(format!("{line}\n").as_bytes());
    }
}
