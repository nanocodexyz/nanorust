use crate::native_build::{self, DaemonCompilePlan, NativeAction, NativeOpts};
use std::cell::Cell;
use std::collections::HashMap;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

pub const PROTO_REQ_MAGIC: &[u8; 4] = b"NRJD";
pub const PROTO_RESP_MAGIC: &[u8; 4] = b"NRJR";
pub const PROTO_VERSION: u8 = 1;

pub const OP_STATUS: u8 = 1;
pub const OP_RUN: u8 = 2;
pub const OP_STOP: u8 = 3;
pub const OP_EVICT: u8 = 4;

pub const FLAG_ACTION_RUN: u16 = 1 << 0;
pub const FLAG_RELEASE: u16 = 1 << 1;
pub const FLAG_QUIET: u16 = 1 << 2;
pub const FLAG_TEST_IGNORED: u16 = 1 << 3;
pub const FLAG_TEST_LIST: u16 = 1 << 4;
pub const FLAG_NO_DEFAULT_FEATURES: u16 = 1 << 5;
pub const FLAG_ALL_FEATURES: u16 = 1 << 6;
pub const FLAG_LIB_ONLY: u16 = 1 << 7;

pub const STATUS_OK: u8 = 0;
pub const STATUS_ERROR: u8 = 1;
pub const STATUS_TRAP: u8 = 2;
pub const STATUS_BAD_REQ: u8 = 3;

pub const CACHE_COLD_MISS: u8 = 0;
pub const CACHE_RAM_HOT_HIT: u8 = 1;
pub const CACHE_HOT_PATCHED: u8 = 2;
pub const CACHE_HOT_RELOADED: u8 = 3;

const MAX_PAYLOAD_BYTES: usize = 4 * 1024 * 1024;
const MAX_CAPTURE_BYTES: usize = 16 * 1024 * 1024;
const UNIX_PATH_BYTES_MAX: usize = 104;
const DEFAULT_IDLE_SECS: u64 = 600;
const LIVE_ARENA_SLAB_BYTES: usize = 32 * 1024 * 1024;
const LIVE_ARENA_ROTATE_BYTES: usize = 24 * 1024 * 1024;

static STOP_REQUESTED: AtomicBool = AtomicBool::new(false);

pub fn fnv64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

pub fn fnv64_extend(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[repr(C)]
struct PollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[repr(C)]
struct SigAction {
    sa_handler: usize,
    sa_mask: [u64; 16],
    sa_flags: i32,
    _pad: i32,
    sa_restorer: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[repr(C, align(16))]
struct SigJmpBuf {
    words: [u64; 32],
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const POLLIN: i16 = 1;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const POLLERR: i16 = 8;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const POLLHUP: i16 = 16;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGINT: i32 = 2;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGILL: i32 = 4;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGABRT: i32 = 6;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGBUS: i32 = 7;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGFPE: i32 = 8;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGSEGV: i32 = 11;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SIGTERM: i32 = 15;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SA_NODEFER: i32 = 0x4000_0000;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe extern "C" {
    fn mmap(addr: *mut std::ffi::c_void, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut std::ffi::c_void;
    fn munmap(addr: *mut std::ffi::c_void, len: usize) -> i32;
    fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    fn setsid() -> i32;
    fn getuid() -> u32;
    fn poll(fds: *mut PollFd, nfds: usize, timeout: i32) -> i32;
    fn sigaction(signum: i32, act: *const SigAction, oldact: *mut SigAction) -> i32;
    fn raise(sig: i32) -> i32;
    fn __sigsetjmp(env: *mut SigJmpBuf, savemask: i32) -> i32;
    fn siglongjmp(env: *mut SigJmpBuf, val: i32) -> !;
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
unsafe extern "C" {
    fn setsid() -> i32;
    fn getuid() -> u32;
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct CaptureBufs {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct AllocTracker {
    heap: Vec<(*mut u8, usize, usize)>,
    maps: Vec<(*mut u8, usize)>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
impl AllocTracker {
    fn new() -> Self {
        Self {
            heap: Vec::with_capacity(16),
            maps: Vec::with_capacity(4),
        }
    }

    fn record_alloc(&mut self, ptr: *mut u8, size: usize, align: usize) {
        if !ptr.is_null() && size > 0 {
            self.heap.push((ptr, size, align));
        }
    }

    fn remove_alloc(&mut self, ptr: *mut u8) {
        if let Some(pos) = self.heap.iter().rposition(|&(p, _, _)| p == ptr) {
            self.heap.swap_remove(pos);
        }
    }

    fn update_realloc(&mut self, old_ptr: *mut u8, new_ptr: *mut u8, new_size: usize, align: usize) {
        if let Some(slot) = self.heap.iter_mut().rev().find(|(p, _, _)| *p == old_ptr) {
            *slot = (new_ptr, new_size, align);
        } else if !new_ptr.is_null() && new_size > 0 {
            self.heap.push((new_ptr, new_size, align));
        }
    }

    fn record_mmap(&mut self, ptr: *mut u8, len: usize) {
        if !ptr.is_null() && (ptr as isize) != -1 && len > 0 {
            self.maps.push((ptr, len));
        }
    }

    fn remove_mmap(&mut self, ptr: *mut u8) {
        if let Some(pos) = self.maps.iter().rposition(|&(p, _)| p == ptr) {
            self.maps.swap_remove(pos);
        }
    }

    fn cleanup_all(&mut self) {
        for (ptr, size, align) in self.heap.drain(..) {
            if let Ok(layout) = std::alloc::Layout::from_size_align(size, align) {
                unsafe { std::alloc::dealloc(ptr, layout) };
            }
        }
        for (ptr, len) in self.maps.drain(..) {
            unsafe {
                munmap(ptr.cast::<std::ffi::c_void>(), len);
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct TrapContext {
    jmp: SigJmpBuf,
    armed: bool,
    code: i32,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
thread_local! {
    static CAPTURE_PTR: Cell<*mut CaptureBufs> = const { Cell::new(std::ptr::null_mut()) };
    static ALLOC_TRACKER_PTR: Cell<*mut AllocTracker> = const { Cell::new(std::ptr::null_mut()) };
    static TRAP_CTX_PTR: Cell<*mut TrapContext> = const { Cell::new(std::ptr::null_mut()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn daemon_stop_signal_handler(_sig: i32) {
    STOP_REQUESTED.store(true, Ordering::Relaxed);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn jit_trap_signal_handler(sig: i32) {
    let ctx = TRAP_CTX_PTR.with(Cell::get);
    if !ctx.is_null() {
        unsafe {
            if (*ctx).armed {
                (*ctx).armed = false;
                (*ctx).code = 128 + sig;
                siglongjmp(&mut (*ctx).jmp as *mut SigJmpBuf, 1);
            }
        }
    }
    let dfl = SigAction {
        sa_handler: 0,
        sa_mask: [0; 16],
        sa_flags: 0,
        _pad: 0,
        sa_restorer: 0,
    };
    unsafe {
        sigaction(sig, &dfl, std::ptr::null_mut());
        raise(sig);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn install_daemon_signal_handlers() {
    let stop_act = SigAction {
        sa_handler: daemon_stop_signal_handler as *const () as usize,
        sa_mask: [0; 16],
        sa_flags: 0,
        _pad: 0,
        sa_restorer: 0,
    };
    let trap_act = SigAction {
        sa_handler: jit_trap_signal_handler as *const () as usize,
        sa_mask: [0; 16],
        sa_flags: SA_NODEFER,
        _pad: 0,
        sa_restorer: 0,
    };
    unsafe {
        sigaction(SIGINT, &stop_act, std::ptr::null_mut());
        sigaction(SIGTERM, &stop_act, std::ptr::null_mut());
        for sig in [SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGABRT] {
            sigaction(sig, &trap_act, std::ptr::null_mut());
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_alloc(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    let ptr = unsafe { std::alloc::alloc(layout) };
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() {
        unsafe { (*tracker).record_alloc(ptr, size, align) };
    }
    ptr
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_alloc_zeroed(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() {
        unsafe { (*tracker).record_alloc(ptr, size, align) };
    }
    ptr
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_dealloc(ptr: *mut u8, size: usize, align: usize) {
    if size == 0 || (ptr as usize) < 4096 {
        return;
    }
    let align = align.max(1).next_power_of_two();
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() {
        unsafe { (*tracker).remove_alloc(ptr) };
    }
    if let Ok(layout) = std::alloc::Layout::from_size_align(size, align) {
        unsafe { std::alloc::dealloc(ptr, layout) };
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_realloc(ptr: *mut u8, old_size: usize, align: usize, new_size: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if old_size == 0 || (ptr as usize) < 4096 {
        return inproc_sa_alloc(new_size, align);
    }
    if new_size == 0 {
        inproc_sa_dealloc(ptr, old_size, align);
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(old_size, align) else {
        return std::ptr::null_mut();
    };
    let new_ptr = unsafe { std::alloc::realloc(ptr, layout, new_size) };
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() && !new_ptr.is_null() {
        unsafe { (*tracker).update_realloc(ptr, new_ptr, new_size, align) };
    }
    new_ptr
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_write_stdout(ptr: *const u8, len: usize) -> isize {
    if len == 0 || ptr.is_null() {
        return 0;
    }
    let cap = CAPTURE_PTR.with(Cell::get);
    if !cap.is_null() {
        let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
        let dst = unsafe { &mut (*cap).stdout };
        let avail = MAX_CAPTURE_BYTES.saturating_sub(dst.len());
        if avail > 0 {
            dst.extend_from_slice(&slice[..len.min(avail)]);
        }
        return len as isize;
    }
    unsafe { write(1, ptr.cast::<std::ffi::c_void>(), len) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_write_stderr(ptr: *const u8, len: usize) -> isize {
    if len == 0 || ptr.is_null() {
        return 0;
    }
    let cap = CAPTURE_PTR.with(Cell::get);
    if !cap.is_null() {
        let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
        let dst = unsafe { &mut (*cap).stderr };
        let avail = MAX_CAPTURE_BYTES.saturating_sub(dst.len());
        if avail > 0 {
            dst.extend_from_slice(&slice[..len.min(avail)]);
        }
        return len as isize;
    }
    unsafe { write(2, ptr.cast::<std::ffi::c_void>(), len) }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_mmap(len: usize) -> *mut u8 {
    let ptr = unsafe { mmap(std::ptr::null_mut(), len, 3, 0x22, -1, 0).cast::<u8>() };
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() {
        unsafe { (*tracker).record_mmap(ptr, len) };
    }
    ptr
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_munmap(ptr: *mut u8, len: usize) -> isize {
    let tracker = ALLOC_TRACKER_PTR.with(Cell::get);
    if !tracker.is_null() {
        unsafe { (*tracker).remove_mmap(ptr) };
    }
    unsafe { munmap(ptr.cast::<std::ffi::c_void>(), len) as isize }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_panic_abort() -> ! {
    let ctx = TRAP_CTX_PTR.with(Cell::get);
    if !ctx.is_null() {
        unsafe {
            if (*ctx).armed {
                (*ctx).armed = false;
                (*ctx).code = 101;
                siglongjmp(&mut (*ctx).jmp as *mut SigJmpBuf, 1);
            }
        }
    }
    std::process::exit(101);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memcpy(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy_nonoverlapping(src, dst, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memmove(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy(src, dst, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memset(dst: *mut u8, val: i32, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::write_bytes(dst, val as u8, len) };
    }
    dst
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_memcmp(a: *const u8, b: *const u8, len: usize) -> i32 {
    if len == 0 {
        return 0;
    }
    let sa = unsafe { std::slice::from_raw_parts(a, len) };
    let sb = unsafe { std::slice::from_raw_parts(b, len) };
    for i in 0..len {
        if sa[i] != sb[i] {
            return i32::from(sa[i]) - i32::from(sb[i]);
        }
    }
    0
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_strlen(s: *const u8) -> usize {
    let mut n = 0usize;
    unsafe {
        while *s.add(n) != 0 {
            n += 1;
        }
    }
    n
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_udivti3(a: u128, b: u128) -> u128 {
    a / b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_divti3(a: i128, b: i128) -> i128 {
    a / b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_umodti3(a: u128, b: u128) -> u128 {
    a % b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn inproc_sa_modti3(a: i128, b: i128) -> i128 {
    a % b
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn inproc_sa_builtin(name: &str) -> Option<u64> {
    let addr = match name {
        "__nanorust_alloc" => inproc_sa_alloc as *const () as usize,
        "__nanorust_alloc_zeroed" => inproc_sa_alloc_zeroed as *const () as usize,
        "__nanorust_dealloc" => inproc_sa_dealloc as *const () as usize,
        "__nanorust_realloc" => inproc_sa_realloc as *const () as usize,
        "__nanorust_write_stdout" => inproc_sa_write_stdout as *const () as usize,
        "__nanorust_write_stderr" => inproc_sa_write_stderr as *const () as usize,
        "__nanorust_mmap" => inproc_sa_mmap as *const () as usize,
        "__nanorust_munmap" => inproc_sa_munmap as *const () as usize,
        "__nanorust_panic"
        | "__nanorust_panic_abort"
        | "__nanorust_abort"
        | "panic_bounds_check"
        | "panic_const_add_overflow"
        | "panic_const_sub_overflow"
        | "panic_const_mul_overflow"
        | "panic_const_div_overflow"
        | "panic_const_rem_overflow"
        | "panic_const_div_by_zero"
        | "panic_const_rem_by_zero"
        | "panic_const_shl_overflow"
        | "panic_const_shr_overflow"
        | "panic_const_neg_overflow"
        | "panic_misaligned_pointer_dereference" => inproc_sa_panic_abort as *const () as usize,
        "memcpy" => inproc_sa_memcpy as *const () as usize,
        "memmove" => inproc_sa_memmove as *const () as usize,
        "memset" => inproc_sa_memset as *const () as usize,
        "memcmp" => inproc_sa_memcmp as *const () as usize,
        "strlen" => inproc_sa_strlen as *const () as usize,
        "__udivti3" => inproc_sa_udivti3 as *const () as usize,
        "__divti3" => inproc_sa_divti3 as *const () as usize,
        "__umodti3" => inproc_sa_umodti3 as *const () as usize,
        "__modti3" => inproc_sa_modti3 as *const () as usize,
        _ => return None,
    };
    Some(addr as u64)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u16(b: &[u8], off: usize) -> Option<u16> {
    let s = b.get(off..off + 2)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u32(b: &[u8], off: usize) -> Option<u32> {
    let s = b.get(off..off + 4)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_u64(b: &[u8], off: usize) -> Option<u64> {
    let s = b.get(off..off + 8)?;
    Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_i64(b: &[u8], off: usize) -> Option<i64> {
    Some(elf_u64(b, off)? as i64)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn elf_cstr(strtab: &[u8], off: usize) -> Option<&str> {
    let tail = strtab.get(off..)?;
    let end = tail.iter().position(|&c| c == 0)?;
    std::str::from_utf8(&tail[..end]).ok()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_u32_unaligned(dst: *mut u8, val: u32) {
    unsafe { std::ptr::write_unaligned(dst.cast::<u32>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_i32_unaligned(dst: *mut u8, val: i32) {
    unsafe { std::ptr::write_unaligned(dst.cast::<i32>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_u64_unaligned(dst: *mut u8, val: u64) {
    unsafe { std::ptr::write_unaligned(dst.cast::<u64>(), val.to_le()) };
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline]
fn write_jmp_stub(dst: *mut u8, target: u64) {
    let mut stub = [0u8; 16];
    stub[0] = 0xff;
    stub[1] = 0x25;
    stub[6..14].copy_from_slice(&target.to_le_bytes());
    unsafe {
        std::ptr::copy_nonoverlapping(stub.as_ptr(), dst, 16);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct ParsedSec {
    sh_type: u32,
    sh_flags: u64,
    sh_offset: usize,
    sh_size: usize,
    sh_info: usize,
    sh_addralign: usize,
    sh_entsize: usize,
    mapped_off: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct ParsedObjRef<'a> {
    bytes: &'a [u8],
    secs: Vec<ParsedSec>,
    symtab_idx: usize,
    strtab_idx: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn parse_obj_ref<'a>(bytes: &'a [u8]) -> Result<(ParsedObjRef<'a>, usize), String> {
    if bytes.len() < 64 || bytes[0..4] != [0x7f, b'E', b'L', b'F'] || bytes[4] != 2 || bytes[5] != 1 {
        return Err("not elf64 le".to_string());
    }
    if elf_u16(bytes, 16) != Some(1) || elf_u16(bytes, 18) != Some(62) {
        return Err("not x86_64 rel".to_string());
    }
    let shoff = elf_u64(bytes, 40).ok_or("shoff")? as usize;
    let shentsize = elf_u16(bytes, 58).ok_or("shentsize")? as usize;
    let shnum = elf_u16(bytes, 60).ok_or("shnum")? as usize;
    if shentsize < 64 {
        return Err("bad shentsize".to_string());
    }
    let mut secs = Vec::with_capacity(shnum);
    let mut symtab_idx = usize::MAX;
    let mut strtab_idx = usize::MAX;
    let mut relas = 0usize;
    for si in 0..shnum {
        let base = shoff + si * shentsize;
        let sh_type = elf_u32(bytes, base + 4).ok_or("sh_type")?;
        let sh_flags = elf_u64(bytes, base + 8).ok_or("sh_flags")?;
        let sh_offset = elf_u64(bytes, base + 24).ok_or("sh_offset")? as usize;
        let sh_size = elf_u64(bytes, base + 32).ok_or("sh_size")? as usize;
        let sh_link = elf_u32(bytes, base + 40).ok_or("sh_link")? as usize;
        let sh_info = elf_u32(bytes, base + 44).ok_or("sh_info")? as usize;
        let sh_addralign = (elf_u64(bytes, base + 48).ok_or("sh_align")? as usize).max(1);
        let sh_entsize = elf_u64(bytes, base + 56).ok_or("sh_entsize")? as usize;
        if sh_type == 2 {
            symtab_idx = si;
            strtab_idx = sh_link;
        } else if sh_type == 4 && sh_entsize > 0 {
            relas += sh_size / sh_entsize;
        }
        secs.push(ParsedSec {
            sh_type,
            sh_flags,
            sh_offset,
            sh_size,
            sh_info,
            sh_addralign,
            sh_entsize,
            mapped_off: usize::MAX,
        });
    }
    if symtab_idx == usize::MAX || strtab_idx >= secs.len() {
        return Err("missing symtab".to_string());
    }
    Ok((
        ParsedObjRef {
            bytes,
            secs,
            symtab_idx,
            strtab_idx,
        },
        relas,
    ))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn run_standalone_elf_inproc_slices(obj_slices: &[&[u8]]) -> Result<i32, String> {
    let mut objs: Vec<ParsedObjRef<'_>> = Vec::with_capacity(obj_slices.len());
    let mut cursor = 0usize;
    let mut total_relas = 0usize;
    for &bytes in obj_slices {
        let (mut obj, relas) = parse_obj_ref(bytes)?;
        total_relas += relas;
        for sec in &mut obj.secs {
            if sec.sh_flags & 2 != 0 && sec.sh_type != 0x7000_0001 {
                let align = sec.sh_addralign.next_power_of_two();
                cursor = (cursor + align - 1) & !(align - 1);
                sec.mapped_off = cursor;
                cursor += sec.sh_size;
            }
        }
        objs.push(obj);
    }

    cursor = (cursor + 15) & !15;
    let got_base_off = cursor;
    cursor += total_relas * 8;
    cursor = (cursor + 15) & !15;
    let plt_base_off = cursor;
    cursor += total_relas * 16;
    let map_len = (cursor.max(4096) + 4095) & !4095;

    struct MmapGuard(*mut std::ffi::c_void, usize);
    impl Drop for MmapGuard {
        fn drop(&mut self) {
            unsafe {
                munmap(self.0, self.1);
            }
        }
    }
    let raw_mem = unsafe { mmap(std::ptr::null_mut(), map_len, 7, 0x22, -1, 0) };
    if raw_mem.is_null() || raw_mem as isize == -1 {
        return Err("mmap failed".to_string());
    }
    let _guard = MmapGuard(raw_mem, map_len);
    let mem = raw_mem.cast::<u8>();
    let base_addr = mem as u64;

    let mut globals: HashMap<&str, u64> = HashMap::with_capacity(64);
    for obj in &objs {
        for sec in &obj.secs {
            if sec.mapped_off != usize::MAX && sec.sh_type != 8 && sec.sh_size > 0 {
                let Some(src) = obj.bytes.get(sec.sh_offset..sec.sh_offset + sec.sh_size) else {
                    return Err("section out of bounds".to_string());
                };
                unsafe {
                    std::ptr::copy_nonoverlapping(src.as_ptr(), mem.add(sec.mapped_off), sec.sh_size);
                }
            }
        }
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let Some(strtab) = obj.bytes.get(str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size) else {
            return Err("strtab out of bounds".to_string());
        };
        let ent = sym_sec.sh_entsize.max(24);
        let nsyms = sym_sec.sh_size / ent;
        for si in 1..nsyms {
            let off = sym_sec.sh_offset + si * ent;
            let st_name = elf_u32(obj.bytes, off).unwrap_or(0) as usize;
            let st_info = *obj.bytes.get(off + 4).unwrap_or(&0);
            let bind = st_info >> 4;
            let st_shndx = elf_u16(obj.bytes, off + 6).unwrap_or(0);
            let st_value = elf_u64(obj.bytes, off + 8).unwrap_or(0);
            if bind == 0 || st_shndx == 0 {
                continue;
            }
            let Some(name) = elf_cstr(strtab, st_name) else {
                continue;
            };
            if name.is_empty() {
                continue;
            }
            let addr = if st_shndx == 0xfff1 {
                st_value
            } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
            } else {
                continue;
            };
            if bind == 1 {
                globals.insert(name, addr);
            } else {
                globals.entry(name).or_insert(addr);
            }
        }
    }

    let mut got_cur = got_base_off;
    let mut plt_cur = plt_base_off;
    let mut got_slots: HashMap<u64, u64> = HashMap::new();
    let mut plt_slots: HashMap<u64, u64> = HashMap::new();

    for obj in &objs {
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let strtab = &obj.bytes[str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size];
        let sym_ent = sym_sec.sh_entsize.max(24);
        for sec in &obj.secs {
            if sec.sh_type != 4 || sec.sh_info >= obj.secs.len() {
                continue;
            }
            let target_sec = &obj.secs[sec.sh_info];
            if target_sec.mapped_off == usize::MAX {
                continue;
            }
            let rela_ent = sec.sh_entsize.max(24);
            let nrel = sec.sh_size / rela_ent;
            for ri in 0..nrel {
                let roff = sec.sh_offset + ri * rela_ent;
                let r_offset = elf_u64(obj.bytes, roff).unwrap_or(0) as usize;
                let r_info = elf_u64(obj.bytes, roff + 8).unwrap_or(0);
                let r_addend = elf_i64(obj.bytes, roff + 16).unwrap_or(0);
                let r_type = (r_info & 0xffff_ffff) as u32;
                let sym_idx = (r_info >> 32) as usize;
                let soff = sym_sec.sh_offset + sym_idx * sym_ent;
                let st_name = elf_u32(obj.bytes, soff).unwrap_or(0) as usize;
                let st_info = *obj.bytes.get(soff + 4).unwrap_or(&0);
                let bind = st_info >> 4;
                let st_shndx = elf_u16(obj.bytes, soff + 6).unwrap_or(0);
                let st_value = elf_u64(obj.bytes, soff + 8).unwrap_or(0);

                let sym_addr = if st_shndx == 0 {
                    let Some(name) = elf_cstr(strtab, st_name) else {
                        return Err("bad sym name".to_string());
                    };
                    if let Some(&a) = globals.get(name) {
                        a
                    } else if let Some(a) = inproc_sa_builtin(name) {
                        a
                    } else if bind == 2 {
                        0
                    } else {
                        return Err(format!("unresolved symbol {name}"));
                    }
                } else if st_shndx == 0xfff1 {
                    st_value
                } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                    base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
                } else {
                    return Err("bad sym section".to_string());
                };

                let patch_off = target_sec.mapped_off + r_offset;
                let p_addr = base_addr + patch_off as u64;
                let dst = unsafe { mem.add(patch_off) };
                match r_type {
                    0 => {}
                    1 => {
                        let val = (sym_addr as i64).wrapping_add(r_addend) as u64;
                        write_u64_unaligned(dst, val);
                    }
                    2 | 4 => {
                        let disp = (sym_addr as i128) + (r_addend as i128) - (p_addr as i128);
                        if let Ok(d32) = i32::try_from(disp) {
                            write_i32_unaligned(dst, d32);
                        } else if r_addend == -4 {
                            let veneer = *plt_slots.entry(sym_addr).or_insert_with(|| {
                                let v_off = plt_cur;
                                plt_cur += 16;
                                write_jmp_stub(unsafe { mem.add(v_off) }, sym_addr);
                                base_addr + v_off as u64
                            });
                            let vdisp = (veneer as i128) + (r_addend as i128) - (p_addr as i128);
                            let Ok(d32) = i32::try_from(vdisp) else {
                                return Err("veneer out of range".to_string());
                            };
                            write_i32_unaligned(dst, d32);
                        } else {
                            return Err("pc32 out of range".to_string());
                        }
                    }
                    9 | 41 | 42 => {
                        let gslot = *got_slots.entry(sym_addr).or_insert_with(|| {
                            let g_off = got_cur;
                            got_cur += 8;
                            write_u64_unaligned(unsafe { mem.add(g_off) }, sym_addr);
                            base_addr + g_off as u64
                        });
                        let gdisp = (gslot as i128) + (r_addend as i128) - (p_addr as i128);
                        let Ok(d32) = i32::try_from(gdisp) else {
                            return Err("gotpcrel out of range".to_string());
                        };
                        write_i32_unaligned(dst, d32);
                    }
                    10 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = u32::try_from(val) else {
                            return Err("r32 out of range".to_string());
                        };
                        write_u32_unaligned(dst, v32);
                    }
                    11 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = i32::try_from(val) else {
                            return Err("r32s out of range".to_string());
                        };
                        write_i32_unaligned(dst, v32);
                    }
                    _ => {
                        return Err(format!("unsupported rela {r_type}"));
                    }
                }
            }
        }
    }

    let Some(&main_addr) = globals.get("main") else {
        return Err("missing main symbol".to_string());
    };
    let entry: extern "C" fn() -> i32 = unsafe { std::mem::transmute::<usize, extern "C" fn() -> i32>(main_addr as usize) };
    Ok(entry())
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub fn run_standalone_elf_inproc_slices(_obj_slices: &[&[u8]]) -> Result<i32, String> {
    Err("unsupported target".to_string())
}

pub fn run_standalone_elf_inproc_paths(obj_paths: &[PathBuf]) -> Result<i32, String> {
    let mut bufs: Vec<Vec<u8>> = Vec::with_capacity(obj_paths.len());
    for path in obj_paths {
        let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        bufs.push(bytes);
    }
    let slices: Vec<&[u8]> = bufs.iter().map(Vec::as_slice).collect();
    run_standalone_elf_inproc_slices(&slices)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct SlabBacking {
    ptr: *mut u8,
    len: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
impl SlabBacking {
    fn new(len: usize) -> Result<Self, String> {
        let map_len = (len.max(4096) + 4095) & !4095;
        let raw = unsafe { mmap(std::ptr::null_mut(), map_len, 7, 0x22, -1, 0) };
        if raw.is_null() || raw as isize == -1 {
            return Err("live arena mmap failed".to_string());
        }
        Ok(Self {
            ptr: raw.cast::<u8>(),
            len: map_len,
        })
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
impl Drop for SlabBacking {
    fn drop(&mut self) {
        if !self.ptr.is_null() && self.len > 0 {
            unsafe {
                munmap(self.ptr.cast::<std::ffi::c_void>(), self.len);
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct LiveJitArena {
    slab: Rc<SlabBacking>,
    cursor: usize,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
impl LiveJitArena {
    fn new() -> Result<Self, String> {
        Ok(Self {
            slab: Rc::new(SlabBacking::new(LIVE_ARENA_SLAB_BYTES)?),
            cursor: 0,
        })
    }

    fn alloc(&mut self, bytes: usize, align: usize) -> Result<(Rc<SlabBacking>, *mut u8), String> {
        let align = align.max(16).next_power_of_two();
        let need = bytes.max(1);
        let aligned = (self.cursor + align - 1) & !(align - 1);
        if aligned + need > self.slab.len || self.cursor > LIVE_ARENA_ROTATE_BYTES {
            let cap = LIVE_ARENA_SLAB_BYTES.max((need + 4095) & !4095);
            self.slab = Rc::new(SlabBacking::new(cap)?);
            self.cursor = 0;
        }
        let start = (self.cursor + align - 1) & !(align - 1);
        self.cursor = start + need;
        let ptr = unsafe { self.slab.ptr.add(start) };
        Ok((Rc::clone(&self.slab), ptr))
    }

    fn used_bytes(&self) -> usize {
        self.cursor
    }

    fn capacity_bytes(&self) -> usize {
        self.slab.len
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct RwSnapshot {
    addr: *mut u8,
    len: usize,
    init: Vec<u8>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct LoadedSuite {
    _slabs: Vec<Rc<SlabBacking>>,
    main_addr: u64,
    rw_snapshots: Vec<RwSnapshot>,
    patch_slots: HashMap<String, (u64, u64)>,
    func_hashes: HashMap<String, u64>,
    nonfunc_sec_addrs: HashMap<usize, (u64, usize)>,
    dep_globals: HashMap<String, u64>,
    data_sig: u64,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct RootFuncInfo<'a> {
    name: &'a str,
    sec_idx: usize,
    value: usize,
    size: usize,
    hash: u64,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct RootInspect<'a> {
    funcs: Vec<RootFuncInfo<'a>>,
    data_sig: u64,
    nonfunc_layout: Vec<(usize, usize)>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn inspect_root_funcs<'a>(obj: &'a ParsedObjRef<'a>) -> Result<RootInspect<'a>, String> {
    let sym_sec = &obj.secs[obj.symtab_idx];
    let str_sec = &obj.secs[obj.strtab_idx];
    let strtab = obj
        .bytes
        .get(str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size)
        .ok_or("strtab out of bounds")?;
    let sym_ent = sym_sec.sh_entsize.max(24);
    let nsyms = sym_sec.sh_size / sym_ent;

    let mut func_secs = vec![false; obj.secs.len()];
    let mut raw_funcs: Vec<(&'a str, usize, usize, usize)> = Vec::new();
    for si in 1..nsyms {
        let off = sym_sec.sh_offset + si * sym_ent;
        let st_name = elf_u32(obj.bytes, off).unwrap_or(0) as usize;
        let st_info = *obj.bytes.get(off + 4).unwrap_or(&0);
        let bind = st_info >> 4;
        let kind = st_info & 0x0f;
        let st_shndx = elf_u16(obj.bytes, off + 6).unwrap_or(0);
        let st_value = elf_u64(obj.bytes, off + 8).unwrap_or(0) as usize;
        let st_size = elf_u64(obj.bytes, off + 16).unwrap_or(0) as usize;
        if bind == 0 || kind != 2 || st_shndx == 0 || (st_shndx as usize) >= obj.secs.len() {
            continue;
        }
        let sec_idx = st_shndx as usize;
        if obj.secs[sec_idx].sh_flags & 6 != 6 {
            continue;
        }
        let Some(name) = elf_cstr(strtab, st_name) else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        func_secs[sec_idx] = true;
        raw_funcs.push((name, sec_idx, st_value, st_size));
    }

    let mut data_sig: u64 = 0xcbf2_9ce4_8422_2325;
    let mut nonfunc_layout: Vec<(usize, usize)> = Vec::new();
    for (si, sec) in obj.secs.iter().enumerate() {
        if sec.sh_flags & 2 == 0 || sec.sh_type == 0x7000_0001 || func_secs[si] {
            continue;
        }
        nonfunc_layout.push((si, sec.sh_size));
        data_sig = fnv64_extend(data_sig, &(si as u32).to_le_bytes());
        data_sig = fnv64_extend(data_sig, &(sec.sh_type).to_le_bytes());
        data_sig = fnv64_extend(data_sig, &(sec.sh_size as u64).to_le_bytes());
        if sec.sh_type != 8
            && sec.sh_size > 0
            && let Some(slice) = obj.bytes.get(sec.sh_offset..sec.sh_offset + sec.sh_size)
        {
            data_sig = fnv64_extend(data_sig, slice);
        }
    }

    let mut rela_by_sec: Vec<Option<usize>> = vec![None; obj.secs.len()];
    for (si, sec) in obj.secs.iter().enumerate() {
        if sec.sh_type == 4 && sec.sh_info < obj.secs.len() {
            rela_by_sec[sec.sh_info] = Some(si);
        }
    }

    let mut out = Vec::with_capacity(raw_funcs.len());
    for (name, sec_idx, value, size) in raw_funcs {
        let sec = &obj.secs[sec_idx];
        let eff_size = if size > 0 { size } else { sec.sh_size.saturating_sub(value) };
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        h = fnv64_extend(h, name.as_bytes());
        h = fnv64_extend(h, &(eff_size as u64).to_le_bytes());
        if let Some(code) = obj.bytes.get(sec.sh_offset + value..sec.sh_offset + value + eff_size) {
            h = fnv64_extend(h, code);
        }
        if let Some(rsec_idx) = rela_by_sec[sec_idx] {
            let rsec = &obj.secs[rsec_idx];
            let rent = rsec.sh_entsize.max(24);
            let nrel = rsec.sh_size / rent;
            for ri in 0..nrel {
                let roff = rsec.sh_offset + ri * rent;
                let r_offset = elf_u64(obj.bytes, roff).unwrap_or(0) as usize;
                if r_offset < value || r_offset >= value + eff_size {
                    continue;
                }
                let r_info = elf_u64(obj.bytes, roff + 8).unwrap_or(0);
                let r_addend = elf_i64(obj.bytes, roff + 16).unwrap_or(0);
                let r_type = (r_info & 0xffff_ffff) as u32;
                let sym_idx = (r_info >> 32) as usize;
                let soff = sym_sec.sh_offset + sym_idx * sym_ent;
                let st_name = elf_u32(obj.bytes, soff).unwrap_or(0) as usize;
                let st_shndx = elf_u16(obj.bytes, soff + 6).unwrap_or(0);
                let st_value = elf_u64(obj.bytes, soff + 8).unwrap_or(0);
                h = fnv64_extend(h, &((r_offset - value) as u32).to_le_bytes());
                h = fnv64_extend(h, &r_type.to_le_bytes());
                h = fnv64_extend(h, &r_addend.to_le_bytes());
                h = fnv64_extend(h, &st_shndx.to_le_bytes());
                h = fnv64_extend(h, &st_value.to_le_bytes());
                if let Some(sname) = elf_cstr(strtab, st_name) {
                    h = fnv64_extend(h, sname.as_bytes());
                }
            }
        }
        out.push(RootFuncInfo {
            name,
            sec_idx,
            value,
            size: eff_size,
            hash: h,
        });
    }
    Ok(RootInspect {
        funcs: out,
        data_sig,
        nonfunc_layout,
    })
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn load_suite_into_arena(arena: &mut LiveJitArena, obj_slices: &[&[u8]]) -> Result<LoadedSuite, String> {
    if obj_slices.is_empty() {
        return Err("empty object list".to_string());
    }
    let mut objs: Vec<ParsedObjRef<'_>> = Vec::with_capacity(obj_slices.len());
    let mut cursor = 0usize;
    let mut total_relas = 0usize;
    for &bytes in obj_slices {
        let (mut obj, relas) = parse_obj_ref(bytes)?;
        total_relas += relas;
        for sec in &mut obj.secs {
            if sec.sh_flags & 2 != 0 && sec.sh_type != 0x7000_0001 {
                let align = sec.sh_addralign.next_power_of_two();
                cursor = (cursor + align - 1) & !(align - 1);
                sec.mapped_off = cursor;
                cursor += sec.sh_size;
            }
        }
        objs.push(obj);
    }
    let root_idx = objs.len() - 1;
    let RootInspect {
        funcs: root_funcs,
        data_sig,
        nonfunc_layout,
    } = inspect_root_funcs(&objs[root_idx])?;
    let patch_count = root_funcs.len();

    cursor = (cursor + 15) & !15;
    let patch_base_off = cursor;
    cursor += patch_count * 16;
    cursor = (cursor + 15) & !15;
    let got_base_off = cursor;
    cursor += total_relas * 8;
    cursor = (cursor + 15) & !15;
    let plt_base_off = cursor;
    cursor += total_relas * 16;
    let total_len = cursor.max(64);

    let (slab, mem) = arena.alloc(total_len, 64)?;
    let base_addr = mem as u64;

    let mut rw_ranges: Vec<(*mut u8, usize, bool)> = Vec::new();
    let mut globals: HashMap<&str, u64> = HashMap::with_capacity(64);
    let mut dep_globals: HashMap<String, u64> = HashMap::new();

    for (oi, obj) in objs.iter().enumerate() {
        for sec in &obj.secs {
            if sec.mapped_off == usize::MAX || sec.sh_size == 0 {
                continue;
            }
            let dst = unsafe { mem.add(sec.mapped_off) };
            if sec.sh_type == 8 {
                unsafe { std::ptr::write_bytes(dst, 0, sec.sh_size) };
                if sec.sh_flags & 1 != 0 {
                    rw_ranges.push((dst, sec.sh_size, true));
                }
            } else {
                let Some(src) = obj.bytes.get(sec.sh_offset..sec.sh_offset + sec.sh_size) else {
                    return Err("section out of bounds".to_string());
                };
                unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), dst, sec.sh_size) };
                if sec.sh_flags & 1 != 0 {
                    rw_ranges.push((dst, sec.sh_size, false));
                }
            }
        }
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let strtab = &obj.bytes[str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size];
        let ent = sym_sec.sh_entsize.max(24);
        let nsyms = sym_sec.sh_size / ent;
        for si in 1..nsyms {
            let off = sym_sec.sh_offset + si * ent;
            let st_name = elf_u32(obj.bytes, off).unwrap_or(0) as usize;
            let st_info = *obj.bytes.get(off + 4).unwrap_or(&0);
            let bind = st_info >> 4;
            let st_shndx = elf_u16(obj.bytes, off + 6).unwrap_or(0);
            let st_value = elf_u64(obj.bytes, off + 8).unwrap_or(0);
            if bind == 0 || st_shndx == 0 {
                continue;
            }
            let Some(name) = elf_cstr(strtab, st_name) else {
                continue;
            };
            if name.is_empty() {
                continue;
            }
            let addr = if st_shndx == 0xfff1 {
                st_value
            } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
            } else {
                continue;
            };
            if bind == 1 {
                globals.insert(name, addr);
                if oi < root_idx {
                    dep_globals.insert(name.to_string(), addr);
                }
            } else {
                globals.entry(name).or_insert(addr);
                if oi < root_idx {
                    dep_globals.entry(name.to_string()).or_insert(addr);
                }
            }
        }
    }

    let mut patch_slots: HashMap<String, (u64, u64)> = HashMap::with_capacity(patch_count);
    let mut func_hashes: HashMap<String, u64> = HashMap::with_capacity(patch_count);
    let mut patch_stub_by_name: HashMap<&str, u64> = HashMap::with_capacity(patch_count);
    let mut patch_cur = patch_base_off;
    for rf in &root_funcs {
        let sec = &objs[root_idx].secs[rf.sec_idx];
        if sec.mapped_off == usize::MAX {
            continue;
        }
        let target_addr = base_addr + sec.mapped_off as u64 + rf.value as u64;
        let stub_off = patch_cur;
        patch_cur += 16;
        write_jmp_stub(unsafe { mem.add(stub_off) }, target_addr);
        let stub_addr = base_addr + stub_off as u64;
        let slot_addr = stub_addr + 6;
        patch_slots.insert(rf.name.to_string(), (stub_addr, slot_addr));
        func_hashes.insert(rf.name.to_string(), rf.hash);
        patch_stub_by_name.insert(rf.name, stub_addr);
        globals.insert(rf.name, stub_addr);
    }

    let mut nonfunc_sec_addrs: HashMap<usize, (u64, usize)> = HashMap::with_capacity(nonfunc_layout.len());
    for (si, sz) in nonfunc_layout {
        let moff = objs[root_idx].secs[si].mapped_off;
        if moff != usize::MAX {
            nonfunc_sec_addrs.insert(si, (base_addr + moff as u64, sz));
        }
    }

    let mut got_cur = got_base_off;
    let mut plt_cur = plt_base_off;
    let mut got_slots: HashMap<u64, u64> = HashMap::new();
    let mut plt_slots: HashMap<u64, u64> = HashMap::new();

    for (oi, obj) in objs.iter().enumerate() {
        let sym_sec = &obj.secs[obj.symtab_idx];
        let str_sec = &obj.secs[obj.strtab_idx];
        let strtab = &obj.bytes[str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size];
        let sym_ent = sym_sec.sh_entsize.max(24);
        for sec in &obj.secs {
            if sec.sh_type != 4 || sec.sh_info >= obj.secs.len() {
                continue;
            }
            let target_sec = &obj.secs[sec.sh_info];
            if target_sec.mapped_off == usize::MAX {
                continue;
            }
            let rela_ent = sec.sh_entsize.max(24);
            let nrel = sec.sh_size / rela_ent;
            for ri in 0..nrel {
                let roff = sec.sh_offset + ri * rela_ent;
                let r_offset = elf_u64(obj.bytes, roff).unwrap_or(0) as usize;
                let r_info = elf_u64(obj.bytes, roff + 8).unwrap_or(0);
                let r_addend = elf_i64(obj.bytes, roff + 16).unwrap_or(0);
                let r_type = (r_info & 0xffff_ffff) as u32;
                let sym_idx = (r_info >> 32) as usize;
                let soff = sym_sec.sh_offset + sym_idx * sym_ent;
                let st_name = elf_u32(obj.bytes, soff).unwrap_or(0) as usize;
                let st_info = *obj.bytes.get(soff + 4).unwrap_or(&0);
                let bind = st_info >> 4;
                let kind = st_info & 0x0f;
                let st_shndx = elf_u16(obj.bytes, soff + 6).unwrap_or(0);
                let st_value = elf_u64(obj.bytes, soff + 8).unwrap_or(0);

                let sym_addr = if st_shndx == 0 {
                    let Some(name) = elf_cstr(strtab, st_name) else {
                        return Err("bad sym name".to_string());
                    };
                    if let Some(&a) = globals.get(name) {
                        a
                    } else if let Some(a) = inproc_sa_builtin(name) {
                        a
                    } else if bind == 2 {
                        0
                    } else {
                        return Err(format!("unresolved symbol {name}"));
                    }
                } else if st_shndx == 0xfff1 {
                    st_value
                } else if oi == root_idx
                    && bind != 0
                    && kind == 2
                    && let Some(name) = elf_cstr(strtab, st_name)
                    && let Some(&stub_addr) = patch_stub_by_name.get(name)
                {
                    stub_addr
                } else if (st_shndx as usize) < obj.secs.len() && obj.secs[st_shndx as usize].mapped_off != usize::MAX {
                    base_addr + obj.secs[st_shndx as usize].mapped_off as u64 + st_value
                } else {
                    return Err("bad sym section".to_string());
                };

                let patch_off = target_sec.mapped_off + r_offset;
                let p_addr = base_addr + patch_off as u64;
                let dst = unsafe { mem.add(patch_off) };
                match r_type {
                    0 => {}
                    1 => {
                        let val = (sym_addr as i64).wrapping_add(r_addend) as u64;
                        write_u64_unaligned(dst, val);
                    }
                    2 | 4 => {
                        let disp = (sym_addr as i128) + (r_addend as i128) - (p_addr as i128);
                        if let Ok(d32) = i32::try_from(disp) {
                            write_i32_unaligned(dst, d32);
                        } else if r_addend == -4 {
                            let veneer = *plt_slots.entry(sym_addr).or_insert_with(|| {
                                let v_off = plt_cur;
                                plt_cur += 16;
                                write_jmp_stub(unsafe { mem.add(v_off) }, sym_addr);
                                base_addr + v_off as u64
                            });
                            let vdisp = (veneer as i128) + (r_addend as i128) - (p_addr as i128);
                            let Ok(d32) = i32::try_from(vdisp) else {
                                return Err("veneer out of range".to_string());
                            };
                            write_i32_unaligned(dst, d32);
                        } else {
                            return Err("pc32 out of range".to_string());
                        }
                    }
                    9 | 41 | 42 => {
                        let gslot = *got_slots.entry(sym_addr).or_insert_with(|| {
                            let g_off = got_cur;
                            got_cur += 8;
                            write_u64_unaligned(unsafe { mem.add(g_off) }, sym_addr);
                            base_addr + g_off as u64
                        });
                        let gdisp = (gslot as i128) + (r_addend as i128) - (p_addr as i128);
                        let Ok(d32) = i32::try_from(gdisp) else {
                            return Err("gotpcrel out of range".to_string());
                        };
                        write_i32_unaligned(dst, d32);
                    }
                    10 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = u32::try_from(val) else {
                            return Err("r32 out of range".to_string());
                        };
                        write_u32_unaligned(dst, v32);
                    }
                    11 => {
                        let val = (sym_addr as i128) + (r_addend as i128);
                        let Ok(v32) = i32::try_from(val) else {
                            return Err("r32s out of range".to_string());
                        };
                        write_i32_unaligned(dst, v32);
                    }
                    _ => {
                        return Err(format!("unsupported rela {r_type}"));
                    }
                }
            }
        }
    }

    let mut rw_snapshots = Vec::with_capacity(rw_ranges.len());
    for (addr, len, is_bss) in rw_ranges {
        let init = if is_bss {
            Vec::new()
        } else {
            unsafe { std::slice::from_raw_parts(addr, len).to_vec() }
        };
        rw_snapshots.push(RwSnapshot { addr, len, init });
    }

    let Some(&main_addr) = globals.get("main") else {
        return Err("missing main symbol".to_string());
    };
    Ok(LoadedSuite {
        _slabs: vec![slab],
        main_addr,
        rw_snapshots,
        patch_slots,
        func_hashes,
        nonfunc_sec_addrs,
        dep_globals,
        data_sig,
    })
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn try_hot_patch_suite(arena: &mut LiveJitArena, suite: &mut LoadedSuite, new_root_obj: &[u8]) -> Result<bool, String> {
    let (obj, _) = parse_obj_ref(new_root_obj)?;
    let RootInspect {
        funcs: new_funcs,
        data_sig: new_data_sig,
        nonfunc_layout,
    } = inspect_root_funcs(&obj)?;
    if new_data_sig != suite.data_sig || nonfunc_layout.len() != suite.nonfunc_sec_addrs.len() {
        return Ok(false);
    }
    for (si, sz) in &nonfunc_layout {
        let Some(&(_, old_sz)) = suite.nonfunc_sec_addrs.get(si) else {
            return Ok(false);
        };
        if old_sz != *sz {
            return Ok(false);
        }
    }
    if new_funcs.len() != suite.patch_slots.len() {
        return Ok(false);
    }
    let mut changed: Vec<&RootFuncInfo<'_>> = Vec::new();
    for rf in &new_funcs {
        if !suite.patch_slots.contains_key(rf.name) {
            return Ok(false);
        }
        if suite.func_hashes.get(rf.name).copied() != Some(rf.hash) {
            if rf.size == 0 {
                return Ok(false);
            }
            changed.push(rf);
        }
    }
    if changed.is_empty() {
        return Ok(true);
    }

    let sym_sec = &obj.secs[obj.symtab_idx];
    let str_sec = &obj.secs[obj.strtab_idx];
    let strtab = &obj.bytes[str_sec.sh_offset..str_sec.sh_offset + str_sec.sh_size];
    let sym_ent = sym_sec.sh_entsize.max(24);
    let mut rela_by_sec: Vec<Option<usize>> = vec![None; obj.secs.len()];
    for (si, sec) in obj.secs.iter().enumerate() {
        if sec.sh_type == 4 && sec.sh_info < obj.secs.len() {
            rela_by_sec[sec.sh_info] = Some(si);
        }
    }

    let mut total_code = 0usize;
    let mut total_relas = 0usize;
    for rf in &changed {
        total_code = ((total_code + 15) & !15) + rf.size;
        if let Some(rsec_idx) = rela_by_sec[rf.sec_idx] {
            let rsec = &obj.secs[rsec_idx];
            total_relas += rsec.sh_size / rsec.sh_entsize.max(24);
        }
    }
    let got_off = (total_code + 15) & !15;
    let plt_off = (got_off + total_relas * 8 + 15) & !15;
    let alloc_len = plt_off + total_relas * 16;

    let (slab, mem) = arena.alloc(alloc_len, 16)?;
    let base_addr = mem as u64;
    let mut code_cur = 0usize;
    let mut got_cur = got_off;
    let mut plt_cur = plt_off;
    let mut got_slots: HashMap<u64, u64> = HashMap::new();
    let mut plt_slots: HashMap<u64, u64> = HashMap::new();
    let mut pending_updates: Vec<(u64, u64, String, u64)> = Vec::with_capacity(changed.len());

    for rf in &changed {
        let sec = &obj.secs[rf.sec_idx];
        let Some(src) = obj.bytes.get(sec.sh_offset + rf.value..sec.sh_offset + rf.value + rf.size) else {
            return Ok(false);
        };
        code_cur = (code_cur + 15) & !15;
        let fn_off = code_cur;
        code_cur += rf.size;
        let fn_ptr = unsafe { mem.add(fn_off) };
        let fn_addr = base_addr + fn_off as u64;
        unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), fn_ptr, rf.size) };

        if let Some(rsec_idx) = rela_by_sec[rf.sec_idx] {
            let rsec = &obj.secs[rsec_idx];
            let rent = rsec.sh_entsize.max(24);
            let nrel = rsec.sh_size / rent;
            for ri in 0..nrel {
                let roff = rsec.sh_offset + ri * rent;
                let r_offset = elf_u64(obj.bytes, roff).unwrap_or(0) as usize;
                if r_offset < rf.value || r_offset >= rf.value + rf.size {
                    continue;
                }
                let local_off = r_offset - rf.value;
                let r_info = elf_u64(obj.bytes, roff + 8).unwrap_or(0);
                let r_addend = elf_i64(obj.bytes, roff + 16).unwrap_or(0);
                let r_type = (r_info & 0xffff_ffff) as u32;
                let sym_idx = (r_info >> 32) as usize;
                let soff = sym_sec.sh_offset + sym_idx * sym_ent;
                let st_name = elf_u32(obj.bytes, soff).unwrap_or(0) as usize;
                let st_info = *obj.bytes.get(soff + 4).unwrap_or(&0);
                let bind = st_info >> 4;
                let st_shndx = elf_u16(obj.bytes, soff + 6).unwrap_or(0);
                let st_value = elf_u64(obj.bytes, soff + 8).unwrap_or(0);

                let sym_addr = if st_shndx == 0 {
                    let Some(name) = elf_cstr(strtab, st_name) else {
                        return Ok(false);
                    };
                    if let Some(&(stub, _)) = suite.patch_slots.get(name) {
                        stub
                    } else if let Some(&a) = suite.dep_globals.get(name) {
                        a
                    } else if let Some(a) = inproc_sa_builtin(name) {
                        a
                    } else if bind == 2 {
                        0
                    } else {
                        return Ok(false);
                    }
                } else if st_shndx == 0xfff1 {
                    st_value
                } else if bind != 0
                    && let Some(name) = elf_cstr(strtab, st_name)
                    && let Some(&(stub, _)) = suite.patch_slots.get(name)
                {
                    stub
                } else if let Some(&(saddr, _)) = suite.nonfunc_sec_addrs.get(&(st_shndx as usize)) {
                    saddr + st_value
                } else if (st_shndx as usize) == rf.sec_idx && (st_value as usize) >= rf.value && (st_value as usize) < rf.value + rf.size {
                    fn_addr + (st_value as usize - rf.value) as u64
                } else {
                    return Ok(false);
                };

                let p_addr = fn_addr + local_off as u64;
                let dst = unsafe { fn_ptr.add(local_off) };
                match r_type {
                    0 => {}
                    1 => write_u64_unaligned(dst, (sym_addr as i64).wrapping_add(r_addend) as u64),
                    2 | 4 => {
                        let disp = (sym_addr as i128) + (r_addend as i128) - (p_addr as i128);
                        if let Ok(d32) = i32::try_from(disp) {
                            write_i32_unaligned(dst, d32);
                        } else if r_addend == -4 {
                            let veneer = *plt_slots.entry(sym_addr).or_insert_with(|| {
                                let v_off = plt_cur;
                                plt_cur += 16;
                                write_jmp_stub(unsafe { mem.add(v_off) }, sym_addr);
                                base_addr + v_off as u64
                            });
                            let vdisp = (veneer as i128) + (r_addend as i128) - (p_addr as i128);
                            let Ok(d32) = i32::try_from(vdisp) else {
                                return Ok(false);
                            };
                            write_i32_unaligned(dst, d32);
                        } else {
                            return Ok(false);
                        }
                    }
                    9 | 41 | 42 => {
                        let gslot = *got_slots.entry(sym_addr).or_insert_with(|| {
                            let g_off = got_cur;
                            got_cur += 8;
                            write_u64_unaligned(unsafe { mem.add(g_off) }, sym_addr);
                            base_addr + g_off as u64
                        });
                        let gdisp = (gslot as i128) + (r_addend as i128) - (p_addr as i128);
                        let Ok(d32) = i32::try_from(gdisp) else {
                            return Ok(false);
                        };
                        write_i32_unaligned(dst, d32);
                    }
                    10 => {
                        let Ok(v32) = u32::try_from((sym_addr as i128) + (r_addend as i128)) else {
                            return Ok(false);
                        };
                        write_u32_unaligned(dst, v32);
                    }
                    11 => {
                        let Ok(v32) = i32::try_from((sym_addr as i128) + (r_addend as i128)) else {
                            return Ok(false);
                        };
                        write_i32_unaligned(dst, v32);
                    }
                    _ => return Ok(false),
                }
            }
        }
        let &(_, slot_addr) = suite.patch_slots.get(rf.name).ok_or("missing patch slot")?;
        pending_updates.push((slot_addr, fn_addr, rf.name.to_string(), rf.hash));
    }

    if !suite._slabs.iter().any(|s| Rc::ptr_eq(s, &slab)) {
        suite._slabs.push(slab);
    }
    std::sync::atomic::fence(Ordering::Release);
    for (slot_addr, fn_addr, name, hash) in pending_updates {
        write_u64_unaligned(slot_addr as *mut u8, fn_addr);
        suite.func_hashes.insert(name, hash);
    }
    Ok(true)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct ExecOutput {
    exit_code: i32,
    trapped: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn exec_loaded_suites_captured(suites: &[LoadedSuite]) -> ExecOutput {
    struct ExecGuard {
        prev_cap: *mut CaptureBufs,
        prev_alloc: *mut AllocTracker,
        prev_trap: *mut TrapContext,
    }
    impl Drop for ExecGuard {
        fn drop(&mut self) {
            TRAP_CTX_PTR.with(|c| c.set(self.prev_trap));
            CAPTURE_PTR.with(|c| c.set(self.prev_cap));
            ALLOC_TRACKER_PTR.with(|c| c.set(self.prev_alloc));
        }
    }

    let mut cap = CaptureBufs {
        stdout: Vec::with_capacity(512),
        stderr: Vec::with_capacity(128),
    };
    let mut tracker = AllocTracker::new();
    let mut trap = TrapContext {
        jmp: SigJmpBuf { words: [0u64; 32] },
        armed: false,
        code: 0,
    };

    let guard = ExecGuard {
        prev_cap: CAPTURE_PTR.with(|c| c.replace(&mut cap as *mut CaptureBufs)),
        prev_alloc: ALLOC_TRACKER_PTR.with(|c| c.replace(&mut tracker as *mut AllocTracker)),
        prev_trap: TRAP_CTX_PTR.with(|c| c.replace(&mut trap as *mut TrapContext)),
    };

    let mut final_rc = 0i32;
    let mut trapped = false;

    for suite in suites {
        for rw in &suite.rw_snapshots {
            if rw.init.is_empty() {
                unsafe { std::ptr::write_bytes(rw.addr, 0, rw.len) };
            } else {
                unsafe { std::ptr::copy_nonoverlapping(rw.init.as_ptr(), rw.addr, rw.len) };
            }
        }
        trap.armed = true;
        trap.code = 0;
        let jumped = unsafe { __sigsetjmp(&mut trap.jmp as *mut SigJmpBuf, 0) };
        let rc = if jumped == 0 {
            let entry: extern "C" fn() -> i32 = unsafe { std::mem::transmute::<usize, extern "C" fn() -> i32>(suite.main_addr as usize) };
            let r = entry();
            trap.armed = false;
            r
        } else {
            trap.armed = false;
            trapped = true;
            trap.code
        };
        tracker.cleanup_all();
        if trapped || rc != 0 {
            final_rc = rc;
            break;
        }
    }

    drop(guard);
    ExecOutput {
        exit_code: final_rc,
        trapped,
        stdout: cap.stdout,
        stderr: cap.stderr,
    }
}

pub fn default_socket_path() -> PathBuf {
    if let Some(env_sock) = std::env::var_os("NANORUST_JIT_DAEMON_SOCKET")
        && !env_sock.is_empty()
    {
        return PathBuf::from(env_sock);
    }
    if let Some(xdg) = std::env::var_os("XDG_RUNTIME_DIR")
        && !xdg.is_empty()
    {
        let dir = PathBuf::from(xdg);
        if dir.is_dir() {
            let cand = dir.join("nanorust-jit.sock");
            if cand.as_os_str().len() <= UNIX_PATH_BYTES_MAX {
                return cand;
            }
        }
    }
    let home_sock = crate::config::home_dir().join(".nanorust").join("jit-daemon").join("sock");
    if home_sock.as_os_str().len() <= UNIX_PATH_BYTES_MAX {
        return home_sock;
    }
    let uid = unsafe { getuid() };
    PathBuf::from(format!("/tmp/nanorust-jit-{uid}.sock"))
}

fn push_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_i32(buf: &mut Vec<u8>, v: i32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    push_u32(buf, s.len() as u32);
    buf.extend_from_slice(s.as_bytes());
}

fn push_str_list(buf: &mut Vec<u8>, list: &[String]) {
    push_u16(buf, list.len().min(u16::MAX as usize) as u16);
    for item in list.iter().take(u16::MAX as usize) {
        push_str(buf, item);
    }
}

fn read_u16(data: &[u8], pos: &mut usize) -> Option<u16> {
    let s = data.get(*pos..*pos + 2)?;
    *pos += 2;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

fn read_u32(data: &[u8], pos: &mut usize) -> Option<u32> {
    let s = data.get(*pos..*pos + 4)?;
    *pos += 4;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_str(data: &[u8], pos: &mut usize) -> Option<String> {
    let len = read_u32(data, pos)? as usize;
    let s = data.get(*pos..*pos + len)?;
    *pos += len;
    String::from_utf8(s.to_vec()).ok()
}

fn read_str_list(data: &[u8], pos: &mut usize) -> Option<Vec<String>> {
    let n = read_u16(data, pos)? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_str(data, pos)?);
    }
    Some(out)
}

pub struct RunRequest {
    pub flags: u16,
    pub cwd: PathBuf,
    pub manifest_path: Option<PathBuf>,
    pub target_dir: Option<PathBuf>,
    pub packages: Vec<String>,
    pub bins: Vec<String>,
    pub features: Vec<String>,
    pub test_filters: Vec<String>,
    pub run_args: Vec<String>,
}

impl RunRequest {
    fn from_opts(opts: &NativeOpts, cwd: &Path) -> Self {
        let mut flags = 0u16;
        if opts.action == NativeAction::Run {
            flags |= FLAG_ACTION_RUN;
        }
        if opts.release {
            flags |= FLAG_RELEASE;
        }
        if opts.quiet {
            flags |= FLAG_QUIET;
        }
        if opts.test_ignored {
            flags |= FLAG_TEST_IGNORED;
        }
        if opts.test_list {
            flags |= FLAG_TEST_LIST;
        }
        if opts.no_default_features {
            flags |= FLAG_NO_DEFAULT_FEATURES;
        }
        if opts.all_features {
            flags |= FLAG_ALL_FEATURES;
        }
        if opts.lib_only {
            flags |= FLAG_LIB_ONLY;
        }
        Self {
            flags,
            cwd: cwd.to_path_buf(),
            manifest_path: opts.manifest_path.clone(),
            target_dir: opts.target_dir.clone(),
            packages: opts.packages.clone(),
            bins: opts.bins.clone(),
            features: opts.features.clone(),
            test_filters: opts.test_filters.clone(),
            run_args: opts.run_args.clone(),
        }
    }

    fn encode_frame(&self, out: &mut Vec<u8>) {
        out.clear();
        out.extend_from_slice(PROTO_REQ_MAGIC);
        out.push(PROTO_VERSION);
        out.push(OP_RUN);
        push_u16(out, self.flags);
        let len_pos = out.len();
        push_u32(out, 0);
        let payload_start = out.len();
        push_str(out, &self.cwd.to_string_lossy());
        push_str(
            out,
            self.manifest_path.as_ref().map(|p| p.to_string_lossy()).as_deref().unwrap_or(""),
        );
        push_str(out, self.target_dir.as_ref().map(|p| p.to_string_lossy()).as_deref().unwrap_or(""));
        push_str_list(out, &self.packages);
        push_str_list(out, &self.bins);
        push_str_list(out, &self.features);
        push_str_list(out, &self.test_filters);
        push_str_list(out, &self.run_args);
        let payload_len = (out.len() - payload_start) as u32;
        out[len_pos..len_pos + 4].copy_from_slice(&payload_len.to_le_bytes());
    }

    fn decode_payload(flags: u16, payload: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        let cwd_s = read_str(payload, &mut pos)?;
        let manifest_s = read_str(payload, &mut pos)?;
        let target_s = read_str(payload, &mut pos)?;
        let packages = read_str_list(payload, &mut pos)?;
        let bins = read_str_list(payload, &mut pos)?;
        let features = read_str_list(payload, &mut pos)?;
        let test_filters = read_str_list(payload, &mut pos)?;
        let run_args = read_str_list(payload, &mut pos)?;
        Some(Self {
            flags,
            cwd: PathBuf::from(cwd_s),
            manifest_path: (!manifest_s.is_empty()).then(|| PathBuf::from(manifest_s)),
            target_dir: (!target_s.is_empty()).then(|| PathBuf::from(target_s)),
            packages,
            bins,
            features,
            test_filters,
            run_args,
        })
    }

    fn to_native_opts(&self) -> NativeOpts {
        NativeOpts {
            action: if self.flags & FLAG_ACTION_RUN != 0 {
                NativeAction::Run
            } else {
                NativeAction::Test
            },
            manifest_path: self.manifest_path.clone(),
            target_dir: self.target_dir.clone(),
            sysroot: None,
            sysroot_nrx: None,
            packages: self.packages.clone(),
            bins: self.bins.clone(),
            lib_only: self.flags & FLAG_LIB_ONLY != 0,
            release: self.flags & FLAG_RELEASE != 0,
            no_default_features: self.flags & FLAG_NO_DEFAULT_FEATURES != 0,
            all_features: self.flags & FLAG_ALL_FEATURES != 0,
            features: self.features.clone(),
            jobs: 1,
            verbose: false,
            quiet: self.flags & FLAG_QUIET != 0,
            standalone: true,
            jit: true,
            daemon: false,
            socket: None,
            test_list: self.flags & FLAG_TEST_LIST != 0,
            test_ignored: self.flags & FLAG_TEST_IGNORED != 0,
            test_filters: self.test_filters.clone(),
            run_args: self.run_args.clone(),
        }
    }
}

pub struct DaemonResponse {
    pub status: u8,
    pub cache_hit: u8,
    pub exit_code: i32,
    pub compile_us: u64,
    pub exec_us: u64,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

#[allow(clippy::too_many_arguments)]
fn write_response_frame(
    stream: &mut UnixStream,
    buf: &mut Vec<u8>,
    status: u8,
    cache_hit: u8,
    exit_code: i32,
    compile_us: u64,
    exec_us: u64,
    stdout: &[u8],
    stderr: &[u8],
) -> std::io::Result<()> {
    buf.clear();
    buf.reserve(36 + stdout.len() + stderr.len());
    buf.extend_from_slice(PROTO_RESP_MAGIC);
    buf.push(PROTO_VERSION);
    buf.push(status);
    buf.push(cache_hit);
    buf.push(0);
    push_i32(buf, exit_code);
    push_u64(buf, compile_us);
    push_u64(buf, exec_us);
    push_u32(buf, stdout.len() as u32);
    buf.extend_from_slice(stdout);
    push_u32(buf, stderr.len() as u32);
    buf.extend_from_slice(stderr);
    stream.write_all(buf)
}

fn read_response_frame(stream: &mut UnixStream) -> Result<DaemonResponse, String> {
    let mut hdr = [0u8; 32];
    stream
        .read_exact(&mut hdr)
        .map_err(|e| format!("read daemon response header: {e}"))?;
    if &hdr[0..4] != PROTO_RESP_MAGIC || hdr[4] != PROTO_VERSION {
        return Err("invalid daemon response magic".to_string());
    }
    let status = hdr[5];
    let cache_hit = hdr[6];
    let exit_code = i32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
    let compile_us = u64::from_le_bytes([hdr[12], hdr[13], hdr[14], hdr[15], hdr[16], hdr[17], hdr[18], hdr[19]]);
    let exec_us = u64::from_le_bytes([hdr[20], hdr[21], hdr[22], hdr[23], hdr[24], hdr[25], hdr[26], hdr[27]]);
    let stdout_len = u32::from_le_bytes([hdr[28], hdr[29], hdr[30], hdr[31]]) as usize;
    if stdout_len > MAX_CAPTURE_BYTES {
        return Err("daemon stdout too large".to_string());
    }
    let mut stdout = vec![0u8; stdout_len];
    if stdout_len > 0 {
        stream.read_exact(&mut stdout).map_err(|e| format!("read daemon stdout: {e}"))?;
    }
    let mut err_len_b = [0u8; 4];
    stream
        .read_exact(&mut err_len_b)
        .map_err(|e| format!("read daemon stderr len: {e}"))?;
    let stderr_len = u32::from_le_bytes(err_len_b) as usize;
    if stderr_len > MAX_CAPTURE_BYTES {
        return Err("daemon stderr too large".to_string());
    }
    let mut stderr = vec![0u8; stderr_len];
    if stderr_len > 0 {
        stream.read_exact(&mut stderr).map_err(|e| format!("read daemon stderr: {e}"))?;
    }
    Ok(DaemonResponse {
        status,
        cache_hit,
        exit_code,
        compile_us,
        exec_us,
        stdout,
        stderr,
    })
}

fn send_simple_op(socket: &Path, op: u8) -> Result<DaemonResponse, String> {
    let mut stream = UnixStream::connect(socket).map_err(|e| format!("connect {}: {e}", socket.display()))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let mut req = [0u8; 12];
    req[0..4].copy_from_slice(PROTO_REQ_MAGIC);
    req[4] = PROTO_VERSION;
    req[5] = op;
    stream.write_all(&req).map_err(|e| format!("write op {op}: {e}"))?;
    read_response_frame(&mut stream)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct WatchedFile {
    path: PathBuf,
    is_dir: bool,
    len: u64,
    mtime: i64,
    mtime_nsec: i64,
    content_hash: u64,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_watched_files(paths: &[(PathBuf, bool)]) -> Vec<WatchedFile> {
    let mut out = Vec::with_capacity(paths.len());
    for (path, is_dir) in paths {
        let Ok(m) = fs::metadata(path) else {
            continue;
        };
        let content_hash = if *is_dir {
            0
        } else {
            fs::read(path).map(|b| fnv64(&b)).unwrap_or(0)
        };
        out.push(WatchedFile {
            path: path.clone(),
            is_dir: *is_dir,
            len: m.len(),
            mtime: m.mtime(),
            mtime_nsec: m.mtime_nsec(),
            content_hash,
        });
    }
    out
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
enum WatchCheck {
    Unchanged,
    SingleSourceEdited(usize, Vec<u8>),
    FullRecompileNeeded,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn check_watched_files(watched: &mut [WatchedFile], fast_root_file: Option<&Path>) -> WatchCheck {
    let mut changed_file_idx: Option<usize> = None;
    let mut changed_bytes: Option<Vec<u8>> = None;
    for (idx, w) in watched.iter_mut().enumerate() {
        let Ok(m) = fs::metadata(&w.path) else {
            return WatchCheck::FullRecompileNeeded;
        };
        let cmt = m.mtime();
        let cmtn = m.mtime_nsec();
        let clen = m.len();
        if cmt == w.mtime && cmtn == w.mtime_nsec && (w.is_dir || clen == w.len) {
            continue;
        }
        if w.is_dir {
            return WatchCheck::FullRecompileNeeded;
        }
        let Ok(bytes) = fs::read(&w.path) else {
            return WatchCheck::FullRecompileNeeded;
        };
        let ch = fnv64(&bytes);
        if ch == w.content_hash {
            w.len = clen;
            w.mtime = cmt;
            w.mtime_nsec = cmtn;
            continue;
        }
        if fast_root_file == Some(w.path.as_path()) && changed_file_idx.is_none() {
            changed_file_idx = Some(idx);
            changed_bytes = Some(bytes);
        } else {
            return WatchCheck::FullRecompileNeeded;
        }
    }
    match (changed_file_idx, changed_bytes) {
        (Some(idx), Some(bytes)) => WatchCheck::SingleSourceEdited(idx, bytes),
        _ => WatchCheck::Unchanged,
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct CachedEntry {
    watched: Vec<WatchedFile>,
    suites: Vec<LoadedSuite>,
    suites_count: u32,
    tests_count: u32,
    fast_single: Option<FastSingleMeta>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct FastSingleMeta {
    root_file: PathBuf,
    suite_name: String,
    edition: nanorust_syntax::Edition,
    is_bin: bool,
    release: bool,
    test_ignored: bool,
    test_filters: Vec<String>,
    dep_objs: Vec<Vec<u8>>,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
struct DaemonState {
    started: Instant,
    arena: LiveJitArena,
    entries: HashMap<u64, CachedEntry>,
    manifest_cache: HashMap<PathBuf, PathBuf>,
    hits: u64,
    misses: u64,
    hot_patches: u64,
    hot_reloads: u64,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
impl DaemonState {
    fn new() -> Result<Self, String> {
        Ok(Self {
            started: Instant::now(),
            arena: LiveJitArena::new()?,
            entries: HashMap::new(),
            manifest_cache: HashMap::new(),
            hits: 0,
            misses: 0,
            hot_patches: 0,
            hot_reloads: 0,
        })
    }

    fn entry_key(manifest: &Path, req: &RunRequest) -> u64 {
        let mut h = fnv64(manifest.to_string_lossy().as_bytes());
        h = fnv64_extend(h, &req.flags.to_le_bytes());
        if let Some(td) = &req.target_dir {
            h = fnv64_extend(h, b"\x01");
            h = fnv64_extend(h, td.to_string_lossy().as_bytes());
        }
        for list in [&req.packages, &req.bins, &req.features, &req.test_filters] {
            h = fnv64_extend(h, b"\x02");
            for item in list {
                h = fnv64_extend(h, item.as_bytes());
                h = fnv64_extend(h, b"\x00");
            }
        }
        h
    }

    fn resolve_manifest(&mut self, req: &RunRequest) -> Result<PathBuf, String> {
        if let Some(explicit) = &req.manifest_path {
            let p = if explicit.is_absolute() {
                explicit.clone()
            } else {
                req.cwd.join(explicit)
            };
            return Ok(fs::canonicalize(&p).unwrap_or(p));
        }
        if let Some(cached) = self.manifest_cache.get(&req.cwd)
            && cached.is_file()
        {
            return Ok(cached.clone());
        }
        let located = native_build::locate_manifest_pub(None, &req.cwd)?;
        let canon = fs::canonicalize(&located).unwrap_or(located);
        self.manifest_cache.insert(req.cwd.clone(), canon.clone());
        Ok(canon)
    }

    fn handle_run(&mut self, req: &RunRequest) -> (u8, u8, i32, u64, u64, Vec<u8>, Vec<u8>) {
        let t_compile = Instant::now();
        let manifest = match self.resolve_manifest(req) {
            Ok(m) => m,
            Err(err) => {
                return (
                    STATUS_ERROR,
                    CACHE_COLD_MISS,
                    1,
                    t_compile.elapsed().as_micros() as u64,
                    0,
                    Vec::new(),
                    format!("nanorust jit-daemon: {err}\n").into_bytes(),
                );
            }
        };
        let key = Self::entry_key(&manifest, req);

        if let Some(entry) = self.entries.get_mut(&key) {
            let fast_root = entry.fast_single.as_ref().map(|m| m.root_file.as_path());
            match check_watched_files(&mut entry.watched, fast_root) {
                WatchCheck::Unchanged => {
                    self.hits += 1;
                    let compile_us = t_compile.elapsed().as_micros() as u64;
                    let t_exec = Instant::now();
                    let mut out = exec_loaded_suites_captured(&entry.suites);
                    let exec_us = t_exec.elapsed().as_micros() as u64;
                    if req.flags & FLAG_QUIET == 0 && !out.trapped && out.exit_code == 0 {
                        let total_ms = (compile_us + exec_us) as f64 / 1000.0;
                        let line = if req.flags & FLAG_ACTION_RUN != 0 {
                            format!("nanorust-jit-daemon run: hot hit; wall {total_ms:.3}ms\n")
                        } else {
                            format!(
                                "nanorust-jit-daemon test: {} suites, {} tests (hot hit); wall {total_ms:.3}ms\n",
                                entry.suites_count, entry.tests_count
                            )
                        };
                        out.stderr.extend_from_slice(line.as_bytes());
                    }
                    let status = if out.trapped { STATUS_TRAP } else { STATUS_OK };
                    return (
                        status,
                        CACHE_RAM_HOT_HIT,
                        out.exit_code,
                        compile_us,
                        exec_us,
                        out.stdout,
                        out.stderr,
                    );
                }
                WatchCheck::SingleSourceEdited(w_idx, new_bytes) => {
                    if let Some(meta) = entry.fast_single.as_ref()
                        && let Ok(src_text) = std::str::from_utf8(&new_bytes)
                    {
                        let compiled_res = if meta.is_bin {
                            native_build::compile_single_standalone_bin_obj(
                                &meta.suite_name,
                                &meta.root_file,
                                src_text,
                                meta.edition,
                                meta.release,
                            )
                            .map(|obj| (obj, 0usize))
                        } else {
                            native_build::compile_single_standalone_test_obj(
                                &meta.suite_name,
                                &meta.root_file,
                                src_text,
                                meta.edition,
                                meta.release,
                                meta.test_ignored,
                                &meta.test_filters,
                            )
                        };
                        if let Ok((new_obj, new_tests_count)) = compiled_res {
                            let mut cache_kind = CACHE_HOT_RELOADED;
                            let patched = if entry.suites.len() == 1 && meta.dep_objs.is_empty() {
                                try_hot_patch_suite(&mut self.arena, &mut entry.suites[0], &new_obj).unwrap_or(false)
                            } else {
                                false
                            };
                            let ready = if patched {
                                self.hot_patches += 1;
                                cache_kind = CACHE_HOT_PATCHED;
                                Ok(())
                            } else {
                                let mut slices: Vec<&[u8]> = meta.dep_objs.iter().map(Vec::as_slice).collect();
                                slices.push(&new_obj);
                                match load_suite_into_arena(&mut self.arena, &slices) {
                                    Ok(loaded) => {
                                        self.hot_reloads += 1;
                                        entry.suites = vec![loaded];
                                        Ok(())
                                    }
                                    Err(e) => Err(e),
                                }
                            };
                            if ready.is_ok() {
                                entry.tests_count = new_tests_count as u32;
                                if let Ok(m) = fs::metadata(&entry.watched[w_idx].path) {
                                    entry.watched[w_idx].len = m.len();
                                    entry.watched[w_idx].mtime = m.mtime();
                                    entry.watched[w_idx].mtime_nsec = m.mtime_nsec();
                                    entry.watched[w_idx].content_hash = fnv64(&new_bytes);
                                }
                                let compile_us = t_compile.elapsed().as_micros() as u64;
                                let t_exec = Instant::now();
                                let mut out = exec_loaded_suites_captured(&entry.suites);
                                let exec_us = t_exec.elapsed().as_micros() as u64;
                                if req.flags & FLAG_QUIET == 0 && !out.trapped && out.exit_code == 0 {
                                    let total_ms = (compile_us + exec_us) as f64 / 1000.0;
                                    let tag = if cache_kind == CACHE_HOT_PATCHED {
                                        "hot patch"
                                    } else {
                                        "hot reload"
                                    };
                                    let line = if req.flags & FLAG_ACTION_RUN != 0 {
                                        format!("nanorust-jit-daemon run: {tag}; wall {total_ms:.3}ms\n")
                                    } else {
                                        format!(
                                            "nanorust-jit-daemon test: {} suites, {} tests ({tag}); wall {total_ms:.3}ms\n",
                                            entry.suites_count, entry.tests_count
                                        )
                                    };
                                    out.stderr.extend_from_slice(line.as_bytes());
                                }
                                let status = if out.trapped { STATUS_TRAP } else { STATUS_OK };
                                return (status, cache_kind, out.exit_code, compile_us, exec_us, out.stdout, out.stderr);
                            }
                        }
                    }
                }
                WatchCheck::FullRecompileNeeded => {}
            }
        }

        let opts = req.to_native_opts();
        let plan: DaemonCompilePlan = match native_build::compile_standalone_for_daemon(&opts, &manifest, &req.cwd) {
            Ok(p) => p,
            Err(err) => {
                self.entries.remove(&key);
                return (
                    STATUS_ERROR,
                    CACHE_COLD_MISS,
                    1,
                    t_compile.elapsed().as_micros() as u64,
                    0,
                    Vec::new(),
                    format!("nanorust jit-daemon: {err}\n").into_bytes(),
                );
            }
        };

        if let Some(list_out) = plan.list_stdout {
            return (
                STATUS_OK,
                CACHE_COLD_MISS,
                0,
                t_compile.elapsed().as_micros() as u64,
                0,
                list_out.into_bytes(),
                Vec::new(),
            );
        }

        let mut loaded_suites = Vec::with_capacity(plan.suites.len());
        for suite_objs in &plan.suites {
            let slices: Vec<&[u8]> = suite_objs.iter().map(Vec::as_slice).collect();
            match load_suite_into_arena(&mut self.arena, &slices) {
                Ok(s) => loaded_suites.push(s),
                Err(err) => {
                    return (
                        STATUS_ERROR,
                        CACHE_COLD_MISS,
                        1,
                        t_compile.elapsed().as_micros() as u64,
                        0,
                        Vec::new(),
                        format!("nanorust jit-daemon: load ELF: {err}\n").into_bytes(),
                    );
                }
            }
        }

        let watched = build_watched_files(&plan.watched);
        let fast_single = plan.fast_single.map(|fs_meta| FastSingleMeta {
            root_file: fs_meta.root_file,
            suite_name: fs_meta.suite_name,
            edition: fs_meta.edition,
            is_bin: fs_meta.is_bin,
            release: opts.release,
            test_ignored: opts.test_ignored,
            test_filters: opts.test_filters.clone(),
            dep_objs: fs_meta.dep_objs,
        });

        let had_prev = self.entries.contains_key(&key);
        let cache_kind = if had_prev {
            self.hot_reloads += 1;
            CACHE_HOT_RELOADED
        } else {
            self.misses += 1;
            CACHE_COLD_MISS
        };

        let suites_count = plan.suites_count;
        let tests_count = plan.tests_count;
        let compile_us = t_compile.elapsed().as_micros() as u64;
        let t_exec = Instant::now();
        let mut out = exec_loaded_suites_captured(&loaded_suites);
        let exec_us = t_exec.elapsed().as_micros() as u64;

        self.entries.insert(
            key,
            CachedEntry {
                watched,
                suites: loaded_suites,
                suites_count,
                tests_count,
                fast_single,
            },
        );

        if req.flags & FLAG_QUIET == 0 && !out.trapped && out.exit_code == 0 {
            let total_ms = (compile_us + exec_us) as f64 / 1000.0;
            let tag = if cache_kind == CACHE_HOT_RELOADED { "hot reload" } else { "cold" };
            let line = if req.flags & FLAG_ACTION_RUN != 0 {
                format!("nanorust-jit-daemon run: {tag}; wall {total_ms:.3}ms\n")
            } else {
                format!("nanorust-jit-daemon test: {suites_count} suites, {tests_count} tests ({tag}); wall {total_ms:.3}ms\n")
            };
            out.stderr.extend_from_slice(line.as_bytes());
        }
        let status = if out.trapped { STATUS_TRAP } else { STATUS_OK };
        (status, cache_kind, out.exit_code, compile_us, exec_us, out.stdout, out.stderr)
    }

    fn status_line(&self) -> String {
        format!(
            "status=running pid={} uptime_ms={} modules={} hits={} misses={} hot_patches={} hot_reloads={} arena_used={} arena_cap={}\n",
            std::process::id(),
            self.started.elapsed().as_millis(),
            self.entries.len(),
            self.hits,
            self.misses,
            self.hot_patches,
            self.hot_reloads,
            self.arena.used_bytes(),
            self.arena.capacity_bytes(),
        )
    }
}

fn retire_socket(socket: &Path, inode: (u64, u64)) {
    if fs::metadata(socket).is_ok_and(|m| (m.dev(), m.ino()) == inode) {
        let _ = fs::remove_file(socket);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
enum ClientStep {
    KeepOpen,
    Close,
    StopDaemon,
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn handle_one_request(stream: &mut UnixStream, state: &mut DaemonState, req_buf: &mut Vec<u8>, resp_buf: &mut Vec<u8>) -> ClientStep {
    let mut hdr = [0u8; 12];
    if stream.read_exact(&mut hdr).is_err() {
        return ClientStep::Close;
    }
    if &hdr[0..4] != PROTO_REQ_MAGIC || hdr[4] != PROTO_VERSION {
        let _ = write_response_frame(stream, resp_buf, STATUS_BAD_REQ, 0, 2, 0, 0, &[], b"bad protocol header\n");
        return ClientStep::Close;
    }
    let op = hdr[5];
    let flags = u16::from_le_bytes([hdr[6], hdr[7]]);
    let payload_len = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]) as usize;
    if payload_len > MAX_PAYLOAD_BYTES {
        let _ = write_response_frame(stream, resp_buf, STATUS_BAD_REQ, 0, 2, 0, 0, &[], b"payload too large\n");
        return ClientStep::Close;
    }
    req_buf.resize(payload_len, 0);
    if payload_len > 0 && stream.read_exact(req_buf).is_err() {
        return ClientStep::Close;
    }
    match op {
        OP_STATUS => {
            let line = state.status_line();
            if write_response_frame(
                stream,
                resp_buf,
                STATUS_OK,
                CACHE_RAM_HOT_HIT,
                std::process::id() as i32,
                0,
                0,
                line.as_bytes(),
                &[],
            )
            .is_err()
            {
                return ClientStep::Close;
            }
            ClientStep::KeepOpen
        }
        OP_STOP => {
            let _ = write_response_frame(stream, resp_buf, STATUS_OK, 0, 0, 0, 0, b"stopped\n", &[]);
            ClientStep::StopDaemon
        }
        OP_EVICT => {
            state.entries.clear();
            state.manifest_cache.clear();
            if write_response_frame(stream, resp_buf, STATUS_OK, 0, 0, 0, 0, b"evicted\n", &[]).is_err() {
                return ClientStep::Close;
            }
            ClientStep::KeepOpen
        }
        OP_RUN => {
            let Some(req) = RunRequest::decode_payload(flags, req_buf) else {
                let _ = write_response_frame(stream, resp_buf, STATUS_BAD_REQ, 0, 2, 0, 0, &[], b"malformed run payload\n");
                return ClientStep::Close;
            };
            let (status, cache_hit, rc, compile_us, exec_us, stdout, stderr) = state.handle_run(&req);
            if write_response_frame(stream, resp_buf, status, cache_hit, rc, compile_us, exec_us, &stdout, &stderr).is_err() {
                return ClientStep::Close;
            }
            ClientStep::KeepOpen
        }
        _ => {
            let _ = write_response_frame(stream, resp_buf, STATUS_BAD_REQ, 0, 2, 0, 0, &[], b"unknown op\n");
            ClientStep::Close
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn serve(args: &[String]) -> i32 {
    let Some(sock_arg) = args.first() else {
        eprintln!("usage: nanorust __jit-daemon-serve SOCKET [IDLE_SECS]");
        return 2;
    };
    let socket = PathBuf::from(sock_arg);
    let idle_secs = args.get(1).and_then(|s| s.parse::<u64>().ok()).unwrap_or(DEFAULT_IDLE_SECS);
    serve_socket(&socket, idle_secs)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub fn serve(_args: &[String]) -> i32 {
    eprintln!("nanorust jit-daemon: only supported on linux x86_64");
    1
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn serve_socket(socket: &Path, idle_secs: u64) -> i32 {
    if socket.as_os_str().len() > UNIX_PATH_BYTES_MAX {
        eprintln!("nanorust jit-daemon: socket path too long: {}", socket.display());
        return 1;
    }
    if let Some(parent) = socket.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::DirBuilder::new().recursive(true).mode(0o700).create(parent)
    {
        eprintln!("nanorust jit-daemon: cannot create {}: {e}", parent.display());
        return 1;
    }
    let pid = std::process::id();
    let fresh = PathBuf::from(format!("{}.{pid}", socket.display()));
    let _ = fs::remove_file(&fresh);
    let listener = match UnixListener::bind(&fresh) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("nanorust jit-daemon: bind {}: {e}", fresh.display());
            return 1;
        }
    };
    let inode = match fs::set_permissions(&fresh, fs::Permissions::from_mode(0o600))
        .and_then(|()| fs::metadata(&fresh))
        .map(|m| (m.dev(), m.ino()))
        .and_then(|ino| fs::rename(&fresh, socket).map(|()| ino))
    {
        Ok(ino) => ino,
        Err(e) => {
            let _ = fs::remove_file(&fresh);
            eprintln!("nanorust jit-daemon: publish {}: {e}", socket.display());
            return 1;
        }
    };

    struct SocketCleanup<'a>(&'a Path, (u64, u64));
    impl Drop for SocketCleanup<'_> {
        fn drop(&mut self) {
            retire_socket(self.0, self.1);
        }
    }
    let _cleanup = SocketCleanup(socket, inode);

    let _ = listener.set_nonblocking(true);
    STOP_REQUESTED.store(false, Ordering::Relaxed);
    install_daemon_signal_handlers();

    let mut state = match DaemonState::new() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("nanorust jit-daemon: init failed: {e}");
            return 1;
        }
    };

    let mut last_activity = Instant::now();
    let mut req_buf: Vec<u8> = Vec::with_capacity(4096);
    let mut resp_buf: Vec<u8> = Vec::with_capacity(4096);
    let listen_fd = listener.as_raw_fd();
    let mut clients: Vec<UnixStream> = Vec::with_capacity(16);
    let mut pfds: Vec<PollFd> = Vec::with_capacity(17);

    loop {
        if STOP_REQUESTED.load(Ordering::Relaxed) {
            break;
        }
        if idle_secs > 0 && last_activity.elapsed() >= Duration::from_secs(idle_secs) {
            break;
        }
        pfds.clear();
        pfds.push(PollFd {
            fd: listen_fd,
            events: POLLIN,
            revents: 0,
        });
        for c in &clients {
            pfds.push(PollFd {
                fd: c.as_raw_fd(),
                events: POLLIN,
                revents: 0,
            });
        }
        let n = unsafe { poll(pfds.as_mut_ptr(), pfds.len(), 500) };
        if n <= 0 {
            continue;
        }
        let mut ci = clients.len();
        while ci > 0 {
            ci -= 1;
            let rev = pfds[ci + 1].revents;
            if rev & (POLLIN | POLLHUP | POLLERR) == 0 {
                continue;
            }
            last_activity = Instant::now();
            match handle_one_request(&mut clients[ci], &mut state, &mut req_buf, &mut resp_buf) {
                ClientStep::KeepOpen => {}
                ClientStep::Close => {
                    clients.swap_remove(ci);
                }
                ClientStep::StopDaemon => {
                    return 0;
                }
            }
        }
        if pfds[0].revents & POLLIN != 0 {
            loop {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
                        last_activity = Instant::now();
                        match handle_one_request(&mut stream, &mut state, &mut req_buf, &mut resp_buf) {
                            ClientStep::KeepOpen => {
                                if clients.len() < 64 {
                                    clients.push(stream);
                                }
                            }
                            ClientStep::Close => {}
                            ClientStep::StopDaemon => {
                                return 0;
                            }
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
                    Err(_) => break,
                }
            }
        }
    }
    0
}

fn spawn_background(socket: &Path, idle_secs: u64) -> Result<(), String> {
    if let Some(parent) = socket.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::DirBuilder::new().recursive(true).mode(0o700).create(parent);
    }
    let lock_path = PathBuf::from(format!("{}.lock", socket.display()));
    let lock_file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .mode(0o600)
        .open(&lock_path)
        .ok();
    if let Some(ref f) = lock_file {
        let _ = f.lock();
    }
    if send_simple_op(socket, OP_STATUS).is_ok() {
        let _ = fs::remove_file(&lock_path);
        return Ok(());
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let mut cmd = Command::new(exe);
    cmd.arg("__jit-daemon-serve")
        .arg(socket)
        .arg(idle_secs.to_string())
        .current_dir("/")
        .env_remove("NANORUST_WRAPPER")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    unsafe {
        cmd.pre_exec(|| {
            setsid();
            Ok(())
        });
    }
    let mut child = cmd.spawn().map_err(|e| format!("spawn jit-daemon: {e}"))?;
    let deadline = Instant::now() + Duration::from_secs(3);
    while Instant::now() < deadline {
        if send_simple_op(socket, OP_STATUS).is_ok() {
            let _ = fs::remove_file(&lock_path);
            return Ok(());
        }
        if let Ok(Some(st)) = child.try_wait() {
            let _ = fs::remove_file(&lock_path);
            return Err(format!("jit-daemon exited prematurely ({st})"));
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let _ = child.kill();
    let _ = child.wait();
    let _ = fs::remove_file(&lock_path);
    Err("timed out waiting for jit-daemon socket".to_string())
}

pub fn run_via_daemon(opts: &NativeOpts, cwd: &Path) -> Result<i32, String> {
    let socket = opts.socket.clone().unwrap_or_else(default_socket_path);
    let mut stream = match UnixStream::connect(&socket) {
        Ok(s) => s,
        Err(_) => {
            spawn_background(&socket, DEFAULT_IDLE_SECS)?;
            UnixStream::connect(&socket).map_err(|e| format!("connect {}: {e}", socket.display()))?
        }
    };
    let req = RunRequest::from_opts(opts, cwd);
    let mut buf = Vec::with_capacity(256);
    req.encode_frame(&mut buf);
    stream.write_all(&buf).map_err(|e| format!("write request: {e}"))?;
    let resp = read_response_frame(&mut stream)?;
    if !resp.stdout.is_empty() {
        let _ = std::io::stdout().write_all(&resp.stdout);
    }
    if !resp.stderr.is_empty() {
        let _ = std::io::stderr().write_all(&resp.stderr);
    }
    if opts.verbose {
        eprintln!(
            "nanorust-jit-daemon: status={} cache={} compile_us={} exec_us={} exit={}",
            resp.status, resp.cache_hit, resp.compile_us, resp.exec_us, resp.exit_code
        );
    }
    Ok(resp.exit_code)
}

fn parse_socket_flag(args: &[String]) -> (PathBuf, bool, u64, Vec<String>) {
    let mut socket: Option<PathBuf> = None;
    let mut foreground = false;
    let mut idle_secs = DEFAULT_IDLE_SECS;
    let mut rest = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--socket" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    socket = Some(PathBuf::from(v));
                }
            }
            s if s.starts_with("--socket=") => {
                socket = Some(PathBuf::from(&s["--socket=".len()..]));
            }
            "--foreground" => foreground = true,
            "--idle-secs" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<u64>()
                {
                    idle_secs = n;
                }
            }
            s if s.starts_with("--idle-secs=") => {
                if let Ok(n) = s["--idle-secs=".len()..].parse::<u64>() {
                    idle_secs = n;
                }
            }
            other => rest.push(other.to_string()),
        }
        i += 1;
    }
    (socket.unwrap_or_else(default_socket_path), foreground, idle_secs, rest)
}

pub fn run(args: &[String]) -> i32 {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!("usage: nanorust jit-daemon <start|stop|status|run|evict> [--socket PATH]");
        return 2;
    };
    let tail = &args[1..];
    let (socket, foreground, idle_secs, rest) = parse_socket_flag(tail);
    match sub {
        "start" => {
            if foreground {
                #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
                {
                    return serve_socket(&socket, idle_secs);
                }
                #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
                {
                    eprintln!("nanorust jit-daemon: only supported on linux x86_64");
                    return 1;
                }
            }
            if let Ok(resp) = send_simple_op(&socket, OP_STATUS) {
                println!("already running pid={} socket={}", resp.exit_code, socket.display());
                return 0;
            }
            match spawn_background(&socket, idle_secs) {
                Ok(()) => {
                    let pid = send_simple_op(&socket, OP_STATUS).map(|r| r.exit_code).unwrap_or(0);
                    println!("started pid={pid} socket={}", socket.display());
                    0
                }
                Err(e) => {
                    eprintln!("nanorust jit-daemon start: {e}");
                    1
                }
            }
        }
        "stop" => {
            if !socket.exists() {
                return 0;
            }
            match send_simple_op(&socket, OP_STOP) {
                Ok(_) => {
                    let deadline = Instant::now() + Duration::from_secs(2);
                    while Instant::now() < deadline && socket.exists() {
                        if UnixStream::connect(&socket).is_err() && !socket.exists() {
                            break;
                        }
                        std::thread::sleep(Duration::from_millis(2));
                    }
                    0
                }
                Err(_) => {
                    let _ = fs::remove_file(&socket);
                    0
                }
            }
        }
        "status" => match send_simple_op(&socket, OP_STATUS) {
            Ok(resp) => {
                let _ = std::io::stdout().write_all(&resp.stdout);
                0
            }
            Err(_) => {
                println!("status=stopped socket={}", socket.display());
                1
            }
        },
        "evict" => match send_simple_op(&socket, OP_EVICT) {
            Ok(_) => {
                println!("evicted socket={}", socket.display());
                0
            }
            Err(e) => {
                eprintln!("nanorust jit-daemon evict: {e}");
                1
            }
        },
        "run" => {
            let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
            let (action_str, forward_args): (&str, Vec<String>) = match rest.first().map(String::as_str) {
                Some("run" | "r") => ("run", rest.clone()),
                Some("test" | "t") => ("test", rest.clone()),
                _ => {
                    let mut v = Vec::with_capacity(rest.len() + 1);
                    v.push("test".to_string());
                    v.extend(rest);
                    ("test", v)
                }
            };
            let mut full = forward_args;
            full.push("--standalone".to_string());
            full.push("--jit".to_string());
            full.push("--daemon".to_string());
            full.push("--socket".to_string());
            full.push(socket.to_string_lossy().into_owned());
            native_build::run(action_str, &full, &cwd, true, true)
        }
        other => {
            eprintln!("nanorust jit-daemon: unknown subcommand '{other}' (expected start, stop, status, run, evict)");
            2
        }
    }
}
