use super::super::{Vec, sa_ptr_add, sa_slice_len, sa_slice_ptr};
use super::path::AsPathBytes;

const SYS_READ: isize = 0;
const SYS_WRITE: isize = 1;
const SYS_OPEN: isize = 2;
const SYS_CLOSE: isize = 3;
const EINTR: isize = 4;
const O_RDONLY: usize = 0;
const O_WRONLY: usize = 1;
const O_CREAT: usize = 0o100;
const O_TRUNC: usize = 0o1000;
const O_CLOEXEC: usize = 0o2000000;
const CREATE_MODE: usize = 0o666;
const INITIAL_READ_BYTES: usize = 4096;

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

fn open(path: &[u8], flags: usize) -> Result<usize, String> {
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
    let fd = unsafe { retry_interrupted(SYS_OPEN, name.as_ptr() as usize, flags | O_CLOEXEC, CREATE_MODE) };
    name.free();
    if fd < 0 {
        return Result::Err(String::from("failed to open file"));
    }
    Result::Ok(fd as usize)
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
