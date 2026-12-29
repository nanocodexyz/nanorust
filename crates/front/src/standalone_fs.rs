use super::super::{Option, SaFilter, SaIter, SaMap, SaNext, Vec, sa_byte_eq, sa_ptr_add, sa_ptr_read, sa_ptr_write, sa_slice_len, sa_slice_ptr, sa_slice_raw, sa_str_len, sa_str_ptr, sa_str_raw};
use super::path::AsPathBytes;

const SYS_READ: isize = 0;
const SYS_WRITE: isize = 1;
const SYS_OPEN: isize = 2;
const SYS_CLOSE: isize = 3;
const SYS_STAT: isize = 4;
const SYS_GETDENTS64: isize = 217;
const EINTR: isize = 4;
const O_RDONLY: usize = 0;
const O_WRONLY: usize = 1;
const O_CREAT: usize = 0o100;
const O_TRUNC: usize = 0o1000;
const O_DIRECTORY: usize = 0o200000;
const O_CLOEXEC: usize = 0o2000000;
const CREATE_MODE: usize = 0o666;
const INITIAL_READ_BYTES: usize = 4096;
const GETDENTS_BUF_BYTES: usize = 4096;
const STAT_BUF_BYTES: usize = 144;
const STAT_MODE_OFFSET: usize = 24;
const STAT_SIZE_OFFSET: usize = 48;
const S_IFMT: u32 = 0o170000;
const S_IFDIR: u32 = 0o040000;
const S_IFREG: u32 = 0o100000;

unsafe fn linux_x86_64_syscall(mut number: isize, first: usize, second: usize, third: usize) -> isize {
    unsafe {
        __nr_asm(
            "syscall", "nostack",
            "inout_same:rax:", number,
            "in:rdi:", first,
            "in:rsi:", second,
            "in:rdx:", third,
            "lateout_wild:rcx:", "lateout_wild:r11:",
        );
    }
    number
}

unsafe fn retry_interrupted(number: isize, first: usize, second: usize, third: usize) -> isize {
    loop {
        let result = unsafe { linux_x86_64_syscall(number, first, second, third) };
        if result != -EINTR {
            return result;
        }
    }
}

fn c_path(path: &[u8]) -> Result<Vec<u8>, String> {
    let len = sa_slice_len(path);
    let mut index = 0usize;
    while index < len {
        if path[index] == 0 {
            return Result::Err(String::from("path contains a NUL byte"));
        }
        index += 1;
    }
    let mut name = Vec::with_capacity(len + 1);
    name.extend_from_slice(path);
    name.push(0);
    Result::Ok(name)
}

fn open(path: &[u8], flags: usize) -> Result<usize, String> {
    let name = match c_path(path) {
        Result::Ok(name) => name,
        Result::Err(error) => return Result::Err(error),
    };
    let fd = unsafe { retry_interrupted(SYS_OPEN, name.as_ptr() as usize, flags | O_CLOEXEC, CREATE_MODE) };
    name.free();
    if fd < 0 {
        return Result::Err(String::from("failed to open file"));
    }
    Result::Ok(fd as usize)
}

fn read_u16_le(bytes: &[u8], off: usize) -> u16 {
    (bytes[off] as u16) | ((bytes[off + 1] as u16) << 8)
}

fn read_u32_le(bytes: &[u8], off: usize) -> u32 {
    (bytes[off] as u32)
        | ((bytes[off + 1] as u32) << 8)
        | ((bytes[off + 2] as u32) << 16)
        | ((bytes[off + 3] as u32) << 24)
}

fn read_u64_le(bytes: &[u8], off: usize) -> u64 {
    (read_u32_le(bytes, off) as u64) | ((read_u32_le(bytes, off + 4) as u64) << 32)
}

pub struct Metadata {
    mode: u32,
    size: u64,
}

impl Metadata {
    pub fn is_dir(&self) -> bool { (self.mode & S_IFMT) == S_IFDIR }
    pub fn is_file(&self) -> bool { (self.mode & S_IFMT) == S_IFREG }
    pub fn len(&self) -> u64 { self.size }
    pub fn is_empty(&self) -> bool { self.size == 0 }
}

fn stat_raw(path: &[u8]) -> Result<Metadata, String> {
    let name = match c_path(path) {
        Result::Ok(name) => name,
        Result::Err(error) => return Result::Err(error),
    };
    let mut buf = [0u8; STAT_BUF_BYTES];
    let res = unsafe { retry_interrupted(SYS_STAT, name.as_ptr() as usize, &mut buf[0] as *mut u8 as usize, 0) };
    name.free();
    if res < 0 {
        return Result::Err(String::from("failed to stat path"));
    }
    let slice = unsafe { sa_slice_raw(&buf[0] as *const u8, STAT_BUF_BYTES) };
    Result::Ok(Metadata {
        mode: read_u32_le(slice, STAT_MODE_OFFSET),
        size: read_u64_le(slice, STAT_SIZE_OFFSET),
    })
}

pub fn metadata<P: AsPathBytes>(path: P) -> Result<Metadata, String> {
    stat_raw(path.path_bytes())
}

pub(crate) fn sa_path_is_dir(path: &super::path::Path) -> bool {
    match stat_raw(path.path_bytes()) {
        Result::Ok(meta) => meta.is_dir(),
        Result::Err(_) => false,
    }
}

pub(crate) fn sa_path_is_file(path: &super::path::Path) -> bool {
    match stat_raw(path.path_bytes()) {
        Result::Ok(meta) => meta.is_file(),
        Result::Err(_) => false,
    }
}

pub(crate) fn sa_path_exists(path: &super::path::Path) -> bool {
    stat_raw(path.path_bytes()).is_ok()
}

pub(crate) fn sa_path_extension(path: &super::path::Path) -> Option<&str> {
    let name = match path.file_name() {
        Option::Some(name) => name,
        Option::None => return Option::None,
    };
    let bytes = name.as_encoded_bytes();
    let len = sa_slice_len(bytes);
    let mut idx = len;
    while idx > 1 {
        idx -= 1;
        if bytes[idx] == b'.' {
            let ext_start = idx + 1;
            let ext_len = len - ext_start;
            let ptr = unsafe { sa_ptr_add(sa_slice_ptr(bytes) as *mut u8, ext_start) as *const u8 };
            let ext_bytes = unsafe { sa_slice_raw(ptr, ext_len) };
            if !super::env::valid_utf8(ext_bytes, ext_len) {
                return Option::None;
            }
            return Option::Some(unsafe { sa_str_raw(ptr, ext_len) });
        }
    }
    Option::None
}

pub(crate) fn sa_dir_entry_path(entry: &DirEntry) -> super::path::PathBuf {
    entry.path.as_path().to_path_buf()
}

fn sa_join_path_bytes(base: &[u8], child: &[u8]) -> super::path::PathBuf {
    let child_len = sa_slice_len(child);
    if child_len > 0 && child[0] == b'/' {
        return super::path::Path::new(super::ffi::OsStr::from_bytes(child)).to_path_buf();
    }
    let base_len = sa_slice_len(base);
    let mut buf = Vec::<u8>::with_capacity(base_len + 1 + child_len);
    buf.extend_from_slice(base);
    if base_len > 0 && base[base_len - 1] != b'/' {
        buf.push(b'/');
    }
    buf.extend_from_slice(child);
    let out = super::path::Path::new(super::ffi::OsStr::from_bytes(buf.as_slice())).to_path_buf();
    buf.free();
    out
}

pub(crate) fn sa_fs_read_dir(path: &super::path::Path) -> Result<Vec<Result<DirEntry, String>>, String> {
    let base = path.path_bytes();
    let fd = match open(base, O_RDONLY | O_DIRECTORY) {
        Result::Ok(fd) => fd,
        Result::Err(error) => return Result::Err(error),
    };
    let mut entries = Vec::<Result<DirEntry, String>>::new();
    let mut buf = [0u8; GETDENTS_BUF_BYTES];
    loop {
        let count = unsafe { retry_interrupted(SYS_GETDENTS64, fd, &mut buf[0] as *mut u8 as usize, GETDENTS_BUF_BYTES) };
        if count < 0 {
            let _ = unsafe { linux_x86_64_syscall(SYS_CLOSE, fd, 0, 0) };
            entries.free();
            return Result::Err(String::from("failed to read directory"));
        }
        if count == 0 {
            break;
        }
        let total = count as usize;
        let slice = unsafe { sa_slice_raw(&buf[0] as *const u8, total) };
        let mut pos = 0usize;
        while pos + 19 <= total {
            let reclen = read_u16_le(slice, pos + 16) as usize;
            if reclen < 19 || pos + reclen > total {
                let _ = unsafe { linux_x86_64_syscall(SYS_CLOSE, fd, 0, 0) };
                entries.free();
                return Result::Err(String::from("corrupt directory entry"));
            }
            let name_start = pos + 19;
            let record_end = pos + reclen;
            let mut name_end = name_start;
            while name_end < record_end && slice[name_end] != 0 {
                name_end += 1;
            }
            let name_len = name_end - name_start;
            let is_dot = name_len == 1 && slice[name_start] == b'.';
            let is_dotdot = name_len == 2 && slice[name_start] == b'.' && slice[name_start + 1] == b'.';
            if name_len > 0 && !is_dot && !is_dotdot {
                let name_ptr = unsafe { sa_ptr_add(&buf[0] as *mut u8, name_start) as *const u8 };
                let name_bytes = unsafe { sa_slice_raw(name_ptr, name_len) };
                let child = sa_join_path_bytes(base, name_bytes);
                entries.push(Result::Ok(DirEntry { path: child }));
            }
            pos += reclen;
        }
    }
    let closed = unsafe { linux_x86_64_syscall(SYS_CLOSE, fd, 0, 0) };
    if closed < 0 {
        entries.free();
        return Result::Err(String::from("failed to close directory"));
    }
    Result::Ok(entries)
}

fn read_bytes(path: &[u8]) -> Result<Vec<u8>, String> {
    let fd = match open(path, O_RDONLY) {
        Result::Ok(fd) => fd,
        Result::Err(error) => return Result::Err(error),
    };
    let mut bytes = Vec::<u8>::with_capacity(INITIAL_READ_BYTES);
    loop {
        bytes.reserve(1);
        let len = bytes.len();
        let dst = unsafe { sa_ptr_add(bytes.as_mut_ptr(), len) };
        let count = unsafe { retry_interrupted(SYS_READ, fd, dst as usize, bytes.capacity() - len) };
        if count <= 0 {
            let closed = unsafe { linux_x86_64_syscall(SYS_CLOSE, fd, 0, 0) };
            if count < 0 || closed < 0 {
                bytes.free();
                return Result::Err(String::from("failed to read file"));
            }
            return Result::Ok(bytes);
        }
        bytes.len += count as usize;
    }
}

pub fn read<P: AsPathBytes>(path: P) -> Result<Vec<u8>, String> {
    read_bytes(path.path_bytes())
}

pub fn read_to_string<P: AsPathBytes>(path: P) -> Result<String, String> {
    match read_bytes(path.path_bytes()) {
        Result::Err(error) => Result::Err(error),
        Result::Ok(bytes) => {
            if !super::env::valid_utf8(bytes.as_slice(), bytes.len()) {
                bytes.free();
                return Result::Err(String::from("invalid UTF-8"));
            }
            Result::Ok(String { buf: bytes })
        }
    }
}

pub trait AsFileBytes {
    fn file_bytes(&self) -> &[u8];
}

impl<T: AsFileBytes + ?Sized> AsFileBytes for &T {
    fn file_bytes(&self) -> &[u8] { AsFileBytes::file_bytes(*self) }
}

impl AsFileBytes for str {
    fn file_bytes(&self) -> &[u8] { self.path_bytes() }
}

impl AsFileBytes for String {
    fn file_bytes(&self) -> &[u8] { self.as_bytes() }
}

impl AsFileBytes for Vec<u8> {
    fn file_bytes(&self) -> &[u8] { self.as_slice() }
}

impl AsFileBytes for [u8] {
    fn file_bytes(&self) -> &[u8] { self }
}

impl<const N: usize> AsFileBytes for [u8; N] {
    fn file_bytes(&self) -> &[u8] { self }
}

fn write_bytes(path: &[u8], contents: &[u8]) -> Result<(), String> {
    let fd = match open(path, O_WRONLY | O_CREAT | O_TRUNC) {
        Result::Ok(fd) => fd,
        Result::Err(error) => return Result::Err(error),
    };
    let len = sa_slice_len(contents);
    let mut written = 0usize;
    while written < len {
        let src = unsafe { sa_ptr_add(sa_slice_ptr(contents) as *mut u8, written) };
        let count = unsafe { retry_interrupted(SYS_WRITE, fd, src as usize, len - written) };
        if count <= 0 {
            break;
        }
        written += count as usize;
    }
    let closed = unsafe { linux_x86_64_syscall(SYS_CLOSE, fd, 0, 0) };
    if written != len || closed < 0 {
        return Result::Err(String::from("failed to write file"));
    }
    Result::Ok(())
}

pub fn write<P: AsPathBytes, C: AsFileBytes>(path: P, contents: C) -> Result<(), String> {
    write_bytes(path.path_bytes(), contents.file_bytes())
}

fn utf8_lossy_from_bytes(bytes: &[u8]) -> String {
    let len = sa_slice_len(bytes);
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    while i < len {
        let b0 = bytes[i];
        if b0 < 0x80 {
            out.buf.push(b0);
            i += 1;
            continue;
        }
        if b0 >= 0xc2 && b0 < 0xe0 && i + 1 < len {
            let b1 = bytes[i + 1];
            if b1 >= 0x80 && b1 < 0xc0 {
                out.buf.push(b0);
                out.buf.push(b1);
                i += 2;
                continue;
            }
        } else if b0 >= 0xe0 && b0 < 0xf0 && i + 2 < len {
            let b1 = bytes[i + 1];
            let b2 = bytes[i + 2];
            let ok1 = if b0 == 0xe0 {
                b1 >= 0xa0 && b1 < 0xc0
            } else if b0 == 0xed {
                b1 >= 0x80 && b1 < 0xa0
            } else {
                b1 >= 0x80 && b1 < 0xc0
            };
            if ok1 && b2 >= 0x80 && b2 < 0xc0 {
                out.buf.push(b0);
                out.buf.push(b1);
                out.buf.push(b2);
                i += 3;
                continue;
            }
        } else if b0 >= 0xf0 && b0 <= 0xf4 && i + 3 < len {
            let b1 = bytes[i + 1];
            let b2 = bytes[i + 2];
            let b3 = bytes[i + 3];
            let ok1 = if b0 == 0xf0 {
                b1 >= 0x90 && b1 < 0xc0
            } else if b0 == 0xf4 {
                b1 >= 0x80 && b1 < 0x90
            } else {
                b1 >= 0x80 && b1 < 0xc0
            };
            if ok1 && b2 >= 0x80 && b2 < 0xc0 && b3 >= 0x80 && b3 < 0xc0 {
                out.buf.push(b0);
                out.buf.push(b1);
                out.buf.push(b2);
                out.buf.push(b3);
                i += 4;
                continue;
            }
        }
        out.push('\u{FFFD}');
        i += 1;
    }
    out
}

impl super::path::Path {
    pub fn to_string_lossy(&self) -> String {
        utf8_lossy_from_bytes(self.path_bytes())
    }
}

impl super::path::PathBuf {
    pub fn clone(&self) -> super::path::PathBuf {
        self.as_path().to_path_buf()
    }
}

impl super::ffi::OsStr {
    pub fn to_string_lossy(&self) -> String {
        utf8_lossy_from_bytes(self.as_encoded_bytes())
    }
}

pub trait SaReplacePat {
    fn sa_replace(self, hay: &str, to: &str) -> String;
}

impl SaReplacePat for char {
    fn sa_replace(self, hay: &str, to: &str) -> String {
        let mut needle = String::new();
        needle.push(self);
        let out = needle.as_str().sa_replace(hay, to);
        needle.free();
        out
    }
}

impl SaReplacePat for &str {
    fn sa_replace(self, hay: &str, to: &str) -> String {
        let h_bytes = hay.as_bytes();
        let h_len = sa_slice_len(h_bytes);
        let n_len = sa_str_len(self);
        let n_ptr = sa_str_ptr(self);
        let mut out = String::with_capacity(h_len);
        if n_len == 0 {
            out.push_str(to);
            let mut i = 0usize;
            while i < h_len {
                let mut next = i + 1;
                while next < h_len && (h_bytes[next] & 0xc0) == 0x80 {
                    next += 1;
                }
                let p = unsafe { sa_ptr_add(sa_slice_ptr(h_bytes) as *mut u8, i) as *const u8 };
                out.push_str(unsafe { sa_str_raw(p, next - i) });
                out.push_str(to);
                i = next;
            }
            return out;
        }
        let mut i = 0usize;
        while i < h_len {
            if i + n_len <= h_len {
                let hp = unsafe { sa_ptr_add(sa_slice_ptr(h_bytes) as *mut u8, i) as *const u8 };
                if sa_byte_eq(hp, n_ptr, n_len) {
                    out.push_str(to);
                    i += n_len;
                    continue;
                }
            }
            out.buf.push(h_bytes[i]);
            i += 1;
        }
        out
    }
}

impl String {
    pub fn replace<P: SaReplacePat>(&self, from: P, to: &str) -> String {
        from.sa_replace(self.as_str(), to)
    }
}

pub struct SaVecIntoIter<T> {
    vec: Vec<T>,
    index: usize,
}

impl<T> SaNext<T> for SaVecIntoIter<T> {
    fn sa_next(&mut self) -> Option<T> {
        if self.index >= self.vec.len() {
            return Option::None;
        }
        let item = unsafe { sa_ptr_read(sa_ptr_add(self.vec.as_mut_ptr(), self.index) as *const T) };
        self.index += 1;
        Option::Some(item)
    }
}

impl<T> Vec<T> {
    pub fn into_iter(self) -> SaIter<SaVecIntoIter<T>, T> {
        SaIter {
            source: SaVecIntoIter { vec: self, index: 0 },
            item: [],
        }
    }

    pub fn map<B, F: FnMut(T) -> B>(self, f: F) -> SaIter<SaMap<SaVecIntoIter<T>, T, F>, B> {
        self.into_iter().map(f)
    }

    pub fn filter<P: FnMut(&T) -> bool>(self, predicate: P) -> SaIter<SaFilter<SaVecIntoIter<T>, T, P>, T> {
        self.into_iter().filter(predicate)
    }
}

impl<S: SaNext<T>, T> SaIter<S, T> {
    pub fn collect(mut self) -> Vec<T> {
        let mut out = Vec::new();
        while let Option::Some(value) = self.next() {
            out.push(value);
        }
        out
    }
}

fn sa_next_path_comp(bytes: &[u8], pos: &mut usize, out_start: &mut usize, out_end: &mut usize) -> u8 {
    let len = sa_slice_len(bytes);
    if *pos == 0 && len > 0 && bytes[0] == b'/' {
        let mut p = 1usize;
        while p < len && bytes[p] == b'/' {
            p += 1;
        }
        *pos = p;
        *out_start = 0;
        *out_end = 1;
        return 1;
    }
    loop {
        while *pos < len && bytes[*pos] == b'/' {
            *pos += 1;
        }
        if *pos >= len {
            *out_start = 0;
            *out_end = 0;
            return 0;
        }
        let start = *pos;
        while *pos < len && bytes[*pos] != b'/' {
            *pos += 1;
        }
        let end = *pos;
        let clen = end - start;
        if clen == 1 && bytes[start] == b'.' {
            if start == 0 {
                *out_start = start;
                *out_end = end;
                return 2;
            }
            continue;
        }
        if clen == 2 && bytes[start] == b'.' && bytes[start + 1] == b'.' {
            *out_start = start;
            *out_end = end;
            return 3;
        }
        *out_start = start;
        *out_end = end;
        return 4;
    }
}

fn sa_bytes_cmp(a: &[u8], a_s: usize, a_e: usize, b: &[u8], b_s: usize, b_e: usize) -> i32 {
    let al = a_e - a_s;
    let bl = b_e - b_s;
    let m = if al < bl { al } else { bl };
    let mut i = 0usize;
    while i < m {
        let ba = a[a_s + i];
        let bb = b[b_s + i];
        if ba < bb { return -1; }
        if ba > bb { return 1; }
        i += 1;
    }
    if al < bl { -1 } else if al > bl { 1 } else { 0 }
}

fn sa_path_bytes_cmp(a: &[u8], b: &[u8]) -> i32 {
    let mut a_ref = a;
    let mut b_ref = b;
    let mut pa = 0usize;
    let mut pb = 0usize;
    let mut as0 = 0usize;
    let mut ae0 = 0usize;
    let mut bs0 = 0usize;
    let mut be0 = 0usize;
    loop {
        let ka = sa_next_path_comp(a_ref, &mut pa, &mut as0, &mut ae0);
        let kb = sa_next_path_comp(b_ref, &mut pb, &mut bs0, &mut be0);
        if ka == 0 && kb == 0 {
            return 0;
        }
        if ka != kb {
            return if ka < kb { -1 } else { 1 };
        }
        if ka == 4 {
            let c = sa_bytes_cmp(a_ref, as0, ae0, b_ref, bs0, be0);
            if c != 0 {
                return c;
            }
        }
    }
}

impl Vec<super::path::PathBuf> {
    pub fn sort(&mut self) {
        let n = self.len();
        let ptr = self.as_mut_ptr();
        let mut i = 1usize;
        while i < n {
            let cur = unsafe { sa_ptr_read(sa_ptr_add(ptr, i) as *const super::path::PathBuf) };
            let mut j = i;
            while j > 0 {
                let prev = unsafe { &*(sa_ptr_add(ptr, j - 1) as *const super::path::PathBuf) };
                if sa_path_bytes_cmp(prev.path_bytes(), cur.path_bytes()) <= 0 {
                    break;
                }
                let moved = unsafe { sa_ptr_read(sa_ptr_add(ptr, j - 1) as *const super::path::PathBuf) };
                unsafe { sa_ptr_write(sa_ptr_add(ptr, j), moved); }
                j -= 1;
            }
            unsafe { sa_ptr_write(sa_ptr_add(ptr, j), cur); }
            i += 1;
        }
    }
}

impl Vec<String> {
    pub fn sort(&mut self) {
        let n = self.len();
        let ptr = self.as_mut_ptr();
        let mut i = 1usize;
        while i < n {
            let cur = unsafe { sa_ptr_read(sa_ptr_add(ptr, i) as *const String) };
            let mut j = i;
            while j > 0 {
                let prev = unsafe { &*(sa_ptr_add(ptr, j - 1) as *const String) };
                let pb = prev.as_bytes();
                let cb = cur.as_bytes();
                if sa_bytes_cmp(pb, 0, sa_slice_len(pb), cb, 0, sa_slice_len(cb)) <= 0 {
                    break;
                }
                let moved = unsafe { sa_ptr_read(sa_ptr_add(ptr, j - 1) as *const String) };
                unsafe { sa_ptr_write(sa_ptr_add(ptr, j), moved); }
                j -= 1;
            }
            unsafe { sa_ptr_write(sa_ptr_add(ptr, j), cur); }
            i += 1;
        }
    }
}
