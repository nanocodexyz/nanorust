use crate::JitError;

pub const ARENA_BYTES_DEFAULT: usize = 256 * 1024 * 1024;
pub const PAGE_BYTES_FALLBACK: usize = 4096;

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
    let raw = unsafe { sysconf(SC_PAGESIZE) };
    if raw > 0 && (raw as usize).is_power_of_two() {
        raw as usize
    } else {
        PAGE_BYTES_FALLBACK
    }
}

pub struct Arena {
    base: *mut u8,
    capacity_bytes: usize,
    used_bytes: usize,
    page_bytes: usize,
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
        let status = unsafe { mprotect(ptr, aligned, PROT_READ | PROT_WRITE) };
        if status != 0 {
            return Err(JitError::MprotectFailed { bytes: aligned });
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
