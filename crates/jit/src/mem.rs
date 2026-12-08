use std::fs::File;
use std::os::fd::AsRawFd;
use std::path::Path;
use std::ptr::null_mut;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering, fence};

use crate::JitError;

pub const ARENA_BYTES_DEFAULT: usize = 256 * 1024 * 1024;
pub const PAGE_BYTES_FALLBACK: usize = 4096;

static CACHED_PAGE_BYTES: AtomicUsize = AtomicUsize::new(0);

const PROT_NONE: i32 = 0x0;
const PROT_READ: i32 = 0x1;
const PROT_WRITE: i32 = 0x2;
const PROT_EXEC: i32 = 0x4;
const MAP_SHARED: i32 = 0x01;
const MAP_PRIVATE: i32 = 0x02;
const MAP_FIXED: i32 = 0x10;
const MAP_ANONYMOUS: i32 = 0x20;
const MAP_POPULATE: i32 = 0x08000;
const RECYCLE_POOL_MAX: usize = 4;
const RECYCLE_ARENA_MAX_BYTES: usize = 4 * 1024 * 1024;
const RECYCLE_SLAB_MAX_BYTES: usize = 4 * 1024 * 1024;

static RECYCLED_ARENAS: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new());
static RECYCLED_SLABS: Mutex<Vec<(usize, usize, usize)>> = Mutex::new(Vec::new());
const SC_PAGESIZE: i32 = 30;
const SYS_MEMFD_CREATE: i64 = 319;
const MFD_CLOEXEC: u32 = 1;
const INITIAL_CODE_SLAB_BYTES: usize = 64 * 1024;
const CODE_SLAB_BYTES: usize = 256 * 1024;
const RW_BUMP_CHUNK_BYTES: usize = 64 * 1024;

unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: isize) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut u8, len: usize) -> i32;
    fn ftruncate(fd: i32, length: i64) -> i32;
    fn close(fd: i32) -> i32;
    fn syscall(num: i64, ...) -> i64;
    fn sysconf(name: i32) -> isize;
}

pub fn page_bytes() -> usize {
    let cached = CACHED_PAGE_BYTES.load(Ordering::Relaxed);
    if cached != 0 {
        return cached;
    }
    let raw = unsafe { sysconf(SC_PAGESIZE) };
    let val = if raw > 0 && (raw as usize).is_power_of_two() {
        raw as usize
    } else {
        PAGE_BYTES_FALLBACK
    };
    CACHED_PAGE_BYTES.store(val, Ordering::Relaxed);
    val
}

fn align_up(value: usize, align: usize) -> usize {
    debug_assert!(align.is_power_of_two());
    (value + align - 1) & !(align - 1)
}

pub struct MappedFile {
    ptr: *mut u8,
    len: usize,
}

unsafe impl Send for MappedFile {}
unsafe impl Sync for MappedFile {}

impl MappedFile {
    pub fn open(path: &Path) -> std::io::Result<MappedFile> {
        let file = File::open(path)?;
        let len = file.metadata()?.len() as usize;
        if len == 0 {
            return Ok(MappedFile { ptr: null_mut(), len: 0 });
        }
        let ptr = unsafe { mmap(null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
        if ptr.is_null() || ptr as usize == usize::MAX {
            return Err(std::io::Error::last_os_error());
        }
        Ok(MappedFile { ptr, len })
    }

    pub fn as_bytes(&self) -> &[u8] {
        if self.len == 0 {
            &[]
        } else {
            unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
        }
    }
}

impl Drop for MappedFile {
    fn drop(&mut self) {
        if !self.ptr.is_null() && self.len > 0 {
            unsafe {
                let _ = munmap(self.ptr, self.len);
            }
        }
    }
}

pub struct CodeReservation {
    pub rw_ptr: *mut u8,
    pub rx_addr: usize,
    aligned_fallback: usize,
    prev_used: usize,
    dual: bool,
}

struct DualSlab {
    rw_base: *mut u8,
    rx_base: usize,
    len: usize,
    used: usize,
}

pub struct Arena {
    base: *mut u8,
    capacity_bytes: usize,
    used_bytes: usize,
    page_bytes: usize,
    already_rw: bool,
    dual_disabled: bool,
    slabs: Vec<DualSlab>,
    rw_bump_ptr: *mut u8,
    rw_bump_used: usize,
    rw_bump_cap: usize,
}

unsafe impl Send for Arena {}

impl Arena {
    pub fn reserve(capacity_bytes: usize) -> Result<Arena, JitError> {
        let page = page_bytes();
        let capacity = capacity_bytes.max(page).next_multiple_of(page);
        let base = unsafe { mmap(null_mut(), capacity, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) };
        if base.is_null() || base as usize == usize::MAX {
            return Err(JitError::MmapFailed { bytes: capacity });
        }
        Ok(Arena {
            base,
            capacity_bytes: capacity,
            used_bytes: 0,
            page_bytes: page,
            already_rw: false,
            dual_disabled: false,
            slabs: Vec::new(),
            rw_bump_ptr: null_mut(),
            rw_bump_used: 0,
            rw_bump_cap: 0,
        })
    }

    pub fn reserve_rw(capacity_bytes: usize) -> Result<Arena, JitError> {
        let page = page_bytes();
        let capacity = capacity_bytes.max(page).next_multiple_of(page);
        if capacity <= RECYCLE_ARENA_MAX_BYTES
            && let Ok(mut pool) = RECYCLED_ARENAS.lock()
            && let Some(pos) = pool
                .iter()
                .position(|&(_, cap)| cap >= capacity && cap <= capacity.saturating_mul(4).max(256 * 1024))
        {
            let (addr, cap) = pool.swap_remove(pos);
            return Ok(Arena {
                base: addr as *mut u8,
                capacity_bytes: cap,
                used_bytes: 0,
                page_bytes: page,
                already_rw: true,
                dual_disabled: false,
                slabs: Vec::new(),
                rw_bump_ptr: null_mut(),
                rw_bump_used: 0,
                rw_bump_cap: 0,
            });
        }
        let mut flags = MAP_PRIVATE | MAP_ANONYMOUS;
        if capacity <= 512 * 1024 {
            flags |= MAP_POPULATE;
        }
        let base = unsafe { mmap(null_mut(), capacity, PROT_READ | PROT_WRITE, flags, -1, 0) };
        if base.is_null() || base as usize == usize::MAX {
            return Err(JitError::MmapFailed { bytes: capacity });
        }
        Ok(Arena {
            base,
            capacity_bytes: capacity,
            used_bytes: 0,
            page_bytes: page,
            already_rw: true,
            dual_disabled: false,
            slabs: Vec::new(),
            rw_bump_ptr: null_mut(),
            rw_bump_used: 0,
            rw_bump_cap: 0,
        })
    }

    pub fn from_dual_slab(bytes: usize) -> Result<(Arena, *mut u8, usize), JitError> {
        let page = page_bytes();
        let slab_len = bytes.max(CODE_SLAB_BYTES).next_multiple_of(page);
        if slab_len <= RECYCLE_SLAB_MAX_BYTES
            && let Ok(mut pool) = RECYCLED_SLABS.lock()
            && let Some(pos) = pool
                .iter()
                .position(|&(_, _, cap)| cap >= slab_len && cap <= slab_len.saturating_mul(4).max(256 * 1024))
        {
            let (rw_addr, rx_addr, cap) = pool.swap_remove(pos);
            let arena = Arena {
                base: null_mut(),
                capacity_bytes: 0,
                used_bytes: 0,
                page_bytes: page,
                already_rw: false,
                dual_disabled: false,
                slabs: vec![DualSlab {
                    rw_base: rw_addr as *mut u8,
                    rx_base: rx_addr,
                    len: cap,
                    used: bytes,
                }],
                rw_bump_ptr: null_mut(),
                rw_bump_used: 0,
                rw_bump_cap: 0,
            };
            return Ok((arena, rw_addr as *mut u8, rx_addr));
        }
        let fd = unsafe { syscall(SYS_MEMFD_CREATE, c"nanorust-elf".as_ptr(), MFD_CLOEXEC) as i32 };
        if fd < 0 {
            return Err(JitError::MmapFailed { bytes: slab_len });
        }
        if unsafe { ftruncate(fd, slab_len as i64) } != 0 {
            unsafe { close(fd) };
            return Err(JitError::MmapFailed { bytes: slab_len });
        }
        let rw_flags = MAP_SHARED;
        let total_va = slab_len.saturating_mul(2);
        let pair_base = if slab_len <= 512 * 1024 * 1024 {
            unsafe { mmap(null_mut(), total_va, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) }
        } else {
            null_mut()
        };
        let (rw, rx_addr) = if !pair_base.is_null() && pair_base as usize != usize::MAX {
            let rx_target = pair_base;
            let rw_target = unsafe { pair_base.add(slab_len) };
            let rx = unsafe { mmap(rx_target, slab_len, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED, fd, 0) };
            let rw = if rx == rx_target {
                unsafe { mmap(rw_target, slab_len, PROT_READ | PROT_WRITE, rw_flags | MAP_FIXED, fd, 0) }
            } else {
                null_mut()
            };
            unsafe { close(fd) };
            if rx != rx_target || rw != rw_target {
                let _ = unsafe { munmap(pair_base, total_va) };
                return Err(JitError::MmapFailed { bytes: slab_len });
            }
            (rw, rx as usize)
        } else {
            let rw = unsafe { mmap(null_mut(), slab_len, PROT_READ | PROT_WRITE, rw_flags, fd, 0) };
            if rw.is_null() || rw as usize == usize::MAX {
                unsafe { close(fd) };
                return Err(JitError::MmapFailed { bytes: slab_len });
            }
            let rx = unsafe { mmap(null_mut(), slab_len, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0) };
            unsafe { close(fd) };
            if rx.is_null() || rx as usize == usize::MAX {
                unsafe { munmap(rw, slab_len) };
                return Err(JitError::MmapFailed { bytes: slab_len });
            }
            (rw, rx as usize)
        };
        let arena = Arena {
            base: null_mut(),
            capacity_bytes: 0,
            used_bytes: 0,
            page_bytes: page,
            already_rw: false,
            dual_disabled: false,
            slabs: vec![DualSlab {
                rw_base: rw,
                rx_base: rx_addr,
                len: slab_len,
                used: bytes,
            }],
            rw_bump_ptr: null_mut(),
            rw_bump_used: 0,
            rw_bump_cap: 0,
        };
        Ok((arena, rw, rx_addr))
    }

    pub fn prewarm_patch_slab(&mut self) -> Result<(), JitError> {
        if !self.dual_disabled && self.slabs.is_empty() {
            let _ = self.alloc_dual_slab(64 * 1024)?;
        }
        if self.rw_bump_cap == 0 {
            let ptr = self.alloc_rw_bump(8, 8)?;
            unsafe {
                ptr.write_volatile(0);
            }
            self.rw_bump_used = 0;
        }
        Ok(())
    }

    pub fn used_bytes(&self) -> usize {
        self.used_bytes
    }

    pub fn capacity_bytes(&self) -> usize {
        self.capacity_bytes
    }

    pub fn alloc_rw(&mut self, bytes: usize) -> Result<(*mut u8, usize), JitError> {
        let aligned = bytes.max(1).next_multiple_of(self.page_bytes);
        if self.used_bytes + aligned > self.capacity_bytes {
            return Err(JitError::ArenaExhausted {
                requested: aligned,
                available: self.capacity_bytes - self.used_bytes,
            });
        }
        let ptr = unsafe { self.base.add(self.used_bytes) };
        if !self.already_rw {
            let status = unsafe { mprotect(ptr, aligned, PROT_READ | PROT_WRITE) };
            if status != 0 {
                return Err(JitError::MprotectFailed { bytes: aligned });
            }
        }
        self.used_bytes += aligned;
        Ok((ptr, aligned))
    }

    pub fn alloc_rw_bump(&mut self, bytes: usize, align: usize) -> Result<*mut u8, JitError> {
        let align = align.max(8);
        let need = bytes.max(1);
        let aligned = align_up(self.rw_bump_used, align);
        if aligned.checked_add(need).is_some_and(|end| end <= self.rw_bump_cap) {
            self.rw_bump_used = aligned + need;
            return Ok(unsafe { self.rw_bump_ptr.add(aligned) });
        }
        let chunk = need.max(RW_BUMP_CHUNK_BYTES);
        let (ptr, cap) = self.alloc_rw(chunk)?;
        self.rw_bump_ptr = ptr;
        self.rw_bump_used = need;
        self.rw_bump_cap = cap;
        Ok(ptr)
    }

    fn alloc_dual_slab(&mut self, min_bytes: usize) -> Result<bool, JitError> {
        let page = self.page_bytes;
        let min_slab = if self.slabs.is_empty() {
            INITIAL_CODE_SLAB_BYTES
        } else {
            CODE_SLAB_BYTES
        };
        let slab_len = min_bytes.max(min_slab).next_multiple_of(page);
        let start = self.used_bytes.next_multiple_of(page);
        if start.checked_add(slab_len).is_none_or(|end| end > self.capacity_bytes) {
            return Err(JitError::ArenaExhausted {
                requested: slab_len,
                available: self.capacity_bytes.saturating_sub(start),
            });
        }
        let fd = unsafe { syscall(SYS_MEMFD_CREATE, c"jit-code".as_ptr(), MFD_CLOEXEC) };
        if fd < 0 {
            self.dual_disabled = true;
            return Ok(false);
        }
        let fd = fd as i32;
        if unsafe { ftruncate(fd, slab_len as i64) } != 0 {
            unsafe { close(fd) };
            self.dual_disabled = true;
            return Ok(false);
        }
        let rx_ptr = unsafe { self.base.add(start) };
        let rx = unsafe { mmap(rx_ptr, slab_len, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED, fd, 0) };
        if rx as usize == usize::MAX || rx != rx_ptr {
            unsafe { close(fd) };
            self.dual_disabled = true;
            return Ok(false);
        }
        let rw = unsafe { mmap(null_mut(), slab_len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0) };
        unsafe { close(fd) };
        if rw.is_null() || rw as usize == usize::MAX {
            self.dual_disabled = true;
            return Ok(false);
        }
        unsafe {
            rw.write_volatile(0);
            if slab_len > page {
                rw.add(page).write_volatile(0);
            }
        }
        self.used_bytes = start + slab_len;
        self.slabs.push(DualSlab {
            rw_base: rw,
            rx_base: rx_ptr as usize,
            len: slab_len,
            used: 0,
        });
        Ok(true)
    }

    pub fn reserve_code(&mut self, bytes: usize, align: usize) -> Result<CodeReservation, JitError> {
        let align = align.max(16);
        let len = bytes.max(1);
        if !self.dual_disabled {
            let need_new = self
                .slabs
                .last()
                .is_none_or(|slab| align_up(slab.used, align).checked_add(len).is_none_or(|end| end > slab.len));
            let ready = if need_new { self.alloc_dual_slab(len)? } else { true };
            if ready {
                let slab = self.slabs.last_mut().expect("dual slab exists");
                let prev_used = slab.used;
                let off = align_up(prev_used, align);
                slab.used = off + len;
                let rw_ptr = unsafe { slab.rw_base.add(off) };
                let rx_addr = slab.rx_base + off;
                return Ok(CodeReservation {
                    rw_ptr,
                    rx_addr,
                    aligned_fallback: 0,
                    prev_used,
                    dual: true,
                });
            }
        }
        let (ptr, aligned) = self.alloc_rw(len)?;
        Ok(CodeReservation {
            rw_ptr: ptr,
            rx_addr: ptr as usize,
            aligned_fallback: aligned,
            prev_used: 0,
            dual: false,
        })
    }

    pub fn commit_code(&self, res: CodeReservation) -> Result<(), JitError> {
        if res.dual {
            fence(Ordering::Release);
            Ok(())
        } else {
            self.seal_rx(res.rw_ptr, res.aligned_fallback)
        }
    }

    pub fn rollback_code(&mut self, res: CodeReservation) {
        if res.dual
            && let Some(slab) = self.slabs.last_mut()
        {
            slab.used = res.prev_used;
        }
    }

    pub fn emit_code<F, E>(&mut self, bytes: usize, align: usize, write: F) -> Result<usize, E>
    where
        F: FnOnce(&mut [u8], usize) -> Result<(), E>,
        E: From<JitError>,
    {
        let res = self.reserve_code(bytes, align)?;
        let slice = unsafe { std::slice::from_raw_parts_mut(res.rw_ptr, bytes) };
        if let Err(err) = write(slice, res.rx_addr) {
            self.rollback_code(res);
            return Err(err);
        }
        let rx_addr = res.rx_addr;
        self.commit_code(res)?;
        Ok(rx_addr)
    }

    pub fn seal_rx(&self, ptr: *mut u8, aligned_bytes: usize) -> Result<(), JitError> {
        assert!(aligned_bytes.is_multiple_of(self.page_bytes), "rx region must be page-aligned");
        let start = ptr as usize;
        let base = self.base as usize;
        assert!(
            start >= base && start + aligned_bytes <= base + self.used_bytes,
            "rx region outside arena"
        );
        let status = unsafe { mprotect(ptr, aligned_bytes, PROT_READ | PROT_EXEC) };
        if status != 0 {
            return Err(JitError::MprotectFailed { bytes: aligned_bytes });
        }
        Ok(())
    }

    pub fn seal_ro(&self, ptr: *mut u8, aligned_bytes: usize) -> Result<(), JitError> {
        assert!(aligned_bytes.is_multiple_of(self.page_bytes), "ro region must be page-aligned");
        let start = ptr as usize;
        let base = self.base as usize;
        assert!(
            start >= base && start + aligned_bytes <= base + self.used_bytes,
            "ro region outside arena"
        );
        let status = unsafe { mprotect(ptr, aligned_bytes, PROT_READ) };
        if status != 0 {
            return Err(JitError::MprotectFailed { bytes: aligned_bytes });
        }
        Ok(())
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        if self.base.is_null() && self.slabs.len() == 1 {
            let slab = &self.slabs[0];
            if !slab.rw_base.is_null()
                && slab.rx_base != 0
                && slab.len > 0
                && slab.len <= RECYCLE_SLAB_MAX_BYTES
                && let Ok(mut pool) = RECYCLED_SLABS.lock()
                && pool.len() < RECYCLE_POOL_MAX
            {
                pool.push((slab.rw_base as usize, slab.rx_base, slab.len));
                self.slabs.clear();
                return;
            }
            if !slab.rw_base.is_null() && slab.len > 0 {
                let _ = unsafe { munmap(slab.rw_base, slab.len) };
            }
            if slab.rx_base != 0 && slab.len > 0 {
                let _ = unsafe { munmap(slab.rx_base as *mut u8, slab.len) };
            }
            self.slabs.clear();
            return;
        }
        if self.already_rw
            && self.slabs.is_empty()
            && !self.base.is_null()
            && self.capacity_bytes <= RECYCLE_ARENA_MAX_BYTES
            && let Ok(mut pool) = RECYCLED_ARENAS.lock()
            && pool.len() < RECYCLE_POOL_MAX
        {
            let reset_ok = if self.used_bytes > 0 {
                unsafe { mprotect(self.base, self.used_bytes, PROT_READ | PROT_WRITE) == 0 }
            } else {
                true
            };
            if reset_ok {
                pool.push((self.base as usize, self.capacity_bytes));
                self.base = null_mut();
                return;
            }
        }
        for slab in &self.slabs {
            if !slab.rw_base.is_null() && slab.len > 0 {
                let _ = unsafe { munmap(slab.rw_base, slab.len) };
            }
        }
        if !self.base.is_null() {
            let _ = unsafe { munmap(self.base, self.capacity_bytes) };
        }
    }
}

pub struct NearAllocation {
    base: *mut u8,
    len: usize,
}

unsafe impl Send for NearAllocation {}
unsafe impl Sync for NearAllocation {}

impl NearAllocation {
    pub fn alloc_near(target: usize, bytes: usize) -> Result<NearAllocation, JitError> {
        let page = page_bytes();
        let len = bytes.max(page).next_multiple_of(page);
        let step: usize = 16 * 1024 * 1024;
        let max_steps: usize = 96;
        for step_idx in 1..=max_steps {
            let dist = step_idx * step;
            let candidates = [
                target.checked_sub(dist).map(|a| a & !(page - 1)),
                target.checked_add(dist).map(|a| a & !(page - 1)),
            ];
            for hint in candidates.into_iter().flatten() {
                if hint == 0 {
                    continue;
                }
                let ptr = unsafe { mmap(hint as *mut u8, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) };
                if ptr.is_null() || ptr as usize == usize::MAX {
                    continue;
                }
                let start_delta = (ptr as usize as i64).wrapping_sub(target as i64);
                let end_delta = ((ptr as usize).wrapping_add(len) as i64).wrapping_sub(target as i64);
                if i32::try_from(start_delta).is_ok() && i32::try_from(end_delta).is_ok() {
                    return Ok(NearAllocation { base: ptr, len });
                }
                let _ = unsafe { munmap(ptr, len) };
            }
        }
        Err(JitError::MmapFailed { bytes: len })
    }

    pub fn as_addr(&self) -> usize {
        self.base as usize
    }
}

impl Drop for NearAllocation {
    fn drop(&mut self) {
        if !self.base.is_null() {
            let _ = unsafe { munmap(self.base, self.len) };
        }
    }
}
