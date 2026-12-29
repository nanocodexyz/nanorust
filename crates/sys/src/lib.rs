use std::ffi::{c_char, c_void};

#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "macos")]
mod macos;

#[cfg(target_os = "linux")]
pub use linux::*;
#[cfg(target_os = "macos")]
pub use macos::*;

pub const PROT_NONE: i32 = 0;
pub const PROT_READ: i32 = 1;
pub const PROT_WRITE: i32 = 2;
pub const PROT_EXEC: i32 = 4;
pub const MAP_SHARED: i32 = 1;
pub const MAP_PRIVATE: i32 = 2;
pub const MAP_FIXED: i32 = 0x10;
pub const RTLD_NOW: i32 = 2;
pub const SIGILL: i32 = 4;
pub const SIGFPE: i32 = 8;
pub const SIGSEGV: i32 = 11;

unsafe extern "C" {
    pub fn mmap(address: *mut u8, length: usize, protection: i32, flags: i32, descriptor: i32, offset: i64) -> *mut u8;
    pub fn mprotect(address: *mut u8, length: usize, protection: i32) -> i32;
    pub fn munmap(address: *mut u8, length: usize) -> i32;
    pub fn ftruncate(descriptor: i32, length: i64) -> i32;
    pub fn close(descriptor: i32) -> i32;
    pub fn write(descriptor: i32, buffer: *const c_void, count: usize) -> isize;
    pub fn dlopen(path: *const c_char, flags: i32) -> *mut c_void;
    pub fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    pub fn dlclose(handle: *mut c_void) -> i32;
    pub fn dlerror() -> *const c_char;
    fn sysconf(name: i32) -> isize;
    pub fn siglongjmp(buffer: *mut u8, value: i32) -> !;
    pub fn sigaction(signal: i32, action: *const SigAction, previous: *mut SigAction) -> i32;
}

pub fn page_bytes() -> Option<usize> {
    let raw = unsafe { sysconf(SC_PAGESIZE) };
    (raw > 0 && (raw as usize).is_power_of_two()).then_some(raw as usize)
}
