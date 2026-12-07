use std::fs::File;
use std::os::fd::AsRawFd;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::JitError;

pub const ARENA_BYTES_DEFAULT: usize = 256 * 1024 * 1024;
pub const PAGE_BYTES_FALLBACK: usize = 4096;

static CACHED_PAGE_BYTES: AtomicUsize = AtomicUsize::new(0);

const PROT_NONE: i32 = 0x0;
const PROT_READ: i32 = 0x1;
const PROT_WRITE: i32 = 0x2;
const PROT_EXEC: i32 = 0x4;
const MAP_PRIVATE: i32 = 0x02;
const MAP_ANONYMOUS: i32 = 0x20;
const SC_PAGESIZE: i32 = 30;

unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: isize) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut u8, len: usize) -> i32;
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
            return Ok(MappedFile {
                ptr: std::ptr::null_mut(),
                len: 0,
            });
        }
        let ptr = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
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

pub struct Arena {
    base: *mut u8,
    capacity_bytes: usize,
    used_bytes: usize,
    page_bytes: usize,
    already_rw: bool,
}

unsafe impl Send for Arena {}

impl Arena {
    pub fn reserve(capacity_bytes: usize) -> Result<Arena, JitError> {
        let page = page_bytes();
        let capacity = capacity_bytes.max(page).next_multiple_of(page);
        let base = unsafe { mmap(std::ptr::null_mut(), capacity, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) };
        if base.is_null() || base as usize == usize::MAX {
            return Err(JitError::MmapFailed { bytes: capacity });
        }
        Ok(Arena {
            base,
            capacity_bytes: capacity,
            used_bytes: 0,
            page_bytes: page,
            already_rw: false,
        })
    }

    pub fn reserve_rw(capacity_bytes: usize) -> Result<Arena, JitError> {
        let page = page_bytes();
        let capacity = capacity_bytes.max(page).next_multiple_of(page);
        let base = unsafe {
            mmap(
                std::ptr::null_mut(),
                capacity,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if base.is_null() || base as usize == usize::MAX {
            return Err(JitError::MmapFailed { bytes: capacity });
        }
        Ok(Arena {
            base,
            capacity_bytes: capacity,
            used_bytes: 0,
            page_bytes: page,
            already_rw: true,
        })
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
