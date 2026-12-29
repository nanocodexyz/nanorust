use std::ffi::{CStr, c_void};

pub const MAP_ANONYMOUS: i32 = 0x1000;
pub const MAP_POPULATE: i32 = 0;
pub const RTLD_LOCAL: i32 = 4;
pub const RTLD_DEFAULT: *mut c_void = std::ptr::without_provenance_mut(usize::MAX - 1);
pub const SIGBUS: i32 = 10;
pub const SA_NODEFER: i32 = 0x10;
pub(crate) const SC_PAGESIZE: i32 = 29;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct SigAction {
    handler: usize,
    mask: u32,
    flags: i32,
}

impl SigAction {
    pub const DEFAULT: SigAction = SigAction {
        handler: 0,
        mask: 0,
        flags: 0,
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
    pub fn sigsetjmp(buffer: *mut u8, save_mask: i32) -> i32;
}

pub fn memfd(_name: &CStr) -> Option<i32> {
    None
}

pub fn preallocate(_descriptor: i32, _bytes: u64) -> bool {
    false
}

pub fn executable_bias(_phdr: u64) -> Option<u64> {
    None
}

#[cfg(target_arch = "x86_64")]
pub fn thread_pointer() -> usize {
    let pointer: usize;
    unsafe {
        std::arch::asm!("mov {}, gs:0", out(reg) pointer, options(nostack, pure, readonly));
    }
    pointer
}

#[cfg(target_arch = "aarch64")]
pub fn thread_pointer() -> usize {
    let pointer: usize;
    unsafe {
        std::arch::asm!("mrs {}, tpidrro_el0", out(reg) pointer, options(nostack, nomem, preserves_flags));
    }
    pointer & !7
}
