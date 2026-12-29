use std::ffi::{CStr, c_void};

pub const MAP_ANONYMOUS: i32 = 0x20;
pub const MAP_POPULATE: i32 = 0x8000;
pub const RTLD_LOCAL: i32 = 0;
pub const RTLD_DEFAULT: *mut c_void = std::ptr::null_mut();
pub const SIGBUS: i32 = 7;
pub const SA_NODEFER: i32 = 0x4000_0000;
pub(crate) const SC_PAGESIZE: i32 = 30;
const AT_PHDR: u64 = 3;
const MFD_CLOEXEC: u32 = 1;
#[cfg(target_arch = "x86_64")]
const SYS_MEMFD_CREATE: i64 = 319;
#[cfg(target_arch = "aarch64")]
const SYS_MEMFD_CREATE: i64 = 279;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

impl SigAction {
    pub const DEFAULT: SigAction = SigAction {
        handler: 0,
        mask: [0; 16],
        flags: 0,
        restorer: 0,
    };

    pub fn new(handler: usize, flags: i32) -> SigAction {
        SigAction {
            handler,
            flags,
            ..SigAction::DEFAULT
        }
    }
}

unsafe extern "C" {
    #[link_name = "__sigsetjmp"]
    pub fn sigsetjmp(buffer: *mut u8, save_mask: i32) -> i32;
    fn fallocate(descriptor: i32, mode: i32, offset: i64, length: i64) -> i32;
    fn getauxval(kind: u64) -> u64;
    fn syscall(number: i64, ...) -> i64;
}

pub fn memfd(name: &CStr) -> Option<i32> {
    let descriptor = unsafe { syscall(SYS_MEMFD_CREATE, name.as_ptr(), MFD_CLOEXEC) } as i32;
    (descriptor >= 0).then_some(descriptor)
}

pub fn preallocate(descriptor: i32, bytes: u64) -> bool {
    unsafe { fallocate(descriptor, 0, 0, bytes as i64) == 0 }
}

pub fn executable_bias(phdr: u64) -> Option<u64> {
    Some(unsafe { getauxval(AT_PHDR) }.wrapping_sub(phdr))
}

#[cfg(target_arch = "x86_64")]
pub fn thread_pointer() -> usize {
    let pointer: usize;
    unsafe {
        std::arch::asm!("mov {}, fs:0", out(reg) pointer, options(nostack, pure, readonly));
    }
    pointer
}

#[cfg(target_arch = "aarch64")]
pub fn thread_pointer() -> usize {
    let pointer: usize;
    unsafe {
        std::arch::asm!("mrs {}, tpidr_el0", out(reg) pointer, options(nostack, nomem, preserves_flags));
    }
    pointer
}
