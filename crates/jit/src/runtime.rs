use nanorust_sys::{RTLD_DEFAULT, RTLD_LOCAL, RTLD_NOW, dlclose, dlerror, dlopen, dlsym, mmap, munmap, write};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ffi::{CStr, CString, c_void};
use std::sync::{Mutex, OnceLock};

static DSO_HANDLE: usize = 0;

fn dlsym_with_handle(handle: *mut c_void, name: &str) -> Option<usize> {
    let bytes = name.as_bytes();
    if bytes.contains(&0) {
        return None;
    }
    if bytes.len() < 256 {
        let mut buf = [0u8; 256];
        buf[..bytes.len()].copy_from_slice(bytes);
        let ptr = unsafe { dlsym(handle, buf.as_ptr().cast()) };
        return if ptr.is_null() { None } else { Some(ptr as usize) };
    }
    let c_name = CString::new(name).ok()?;
    let ptr = unsafe { dlsym(handle, c_name.as_ptr()) };
    if ptr.is_null() { None } else { Some(ptr as usize) }
}

fn shared_lib_cache() -> &'static Mutex<BTreeMap<String, usize>> {
    static CACHE: OnceLock<Mutex<BTreeMap<String, usize>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

pub struct SharedLib {
    handle: *mut c_void,
    cached: bool,
}

unsafe impl Send for SharedLib {}
unsafe impl Sync for SharedLib {}

impl SharedLib {
    pub fn open(path: &str) -> Result<SharedLib, String> {
        if let Some(&cached) = shared_lib_cache().lock().expect("shared lib cache lock").get(path) {
            return Ok(SharedLib {
                handle: cached as *mut c_void,
                cached: true,
            });
        }
        let c_path = CString::new(path).map_err(|_| format!("invalid library path: {path}"))?;
        let handle = unsafe { dlopen(c_path.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
        if handle.is_null() {
            let err = unsafe { dlerror() };
            let msg = if err.is_null() {
                "dlopen failed".to_string()
            } else {
                unsafe { CStr::from_ptr(err) }.to_string_lossy().into_owned()
            };
            return Err(format!("dlopen({path}): {msg}"));
        }
        shared_lib_cache()
            .lock()
            .expect("shared lib cache lock")
            .insert(path.to_string(), handle as usize);
        Ok(SharedLib { handle, cached: true })
    }

    pub fn handle(&self) -> *mut c_void {
        self.handle
    }

    pub fn dlsym(&self, name: &str) -> Option<usize> {
        dlsym_with_handle(self.handle, name)
    }
}

impl Drop for SharedLib {
    fn drop(&mut self) {
        if !self.cached && !self.handle.is_null() {
            let _ = unsafe { dlclose(self.handle) };
        }
    }
}

#[repr(C)]
pub struct Pair {
    pub lo: u64,
    pub hi: u64,
}

fn to_u128(lo: u64, hi: u64) -> u128 {
    u128::from(lo) | (u128::from(hi) << 64)
}

fn from_u128(value: u128) -> Pair {
    Pair {
        lo: value as u64,
        hi: (value >> 64) as u64,
    }
}

extern "C" fn jit_udivti3(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> Pair {
    from_u128(to_u128(a_lo, a_hi) / to_u128(b_lo, b_hi))
}

extern "C" fn jit_divti3(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> Pair {
    from_u128((to_u128(a_lo, a_hi) as i128 / to_u128(b_lo, b_hi) as i128) as u128)
}

extern "C" fn jit_umodti3(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> Pair {
    from_u128(to_u128(a_lo, a_hi) % to_u128(b_lo, b_hi))
}

extern "C" fn jit_modti3(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> Pair {
    from_u128((to_u128(a_lo, a_hi) as i128 % to_u128(b_lo, b_hi) as i128) as u128)
}

extern "C" fn jit_floattidf(lo: u64, hi: u64) -> f64 {
    to_u128(lo, hi) as i128 as f64
}

extern "C" fn jit_floattisf(lo: u64, hi: u64) -> f32 {
    to_u128(lo, hi) as i128 as f32
}

extern "C" fn jit_floatuntidf(lo: u64, hi: u64) -> f64 {
    to_u128(lo, hi) as f64
}

extern "C" fn jit_floatuntisf(lo: u64, hi: u64) -> f32 {
    to_u128(lo, hi) as f32
}

extern "C" fn jit_fixdfti(value: f64) -> Pair {
    from_u128(value as i128 as u128)
}

extern "C" fn jit_fixunsdfti(value: f64) -> Pair {
    from_u128(value as u128)
}

extern "C" fn jit_floor(x: f64) -> f64 {
    x.floor()
}

extern "C" fn jit_floorf(x: f32) -> f32 {
    x.floor()
}

extern "C" fn jit_ceil(x: f64) -> f64 {
    x.ceil()
}

extern "C" fn jit_ceilf(x: f32) -> f32 {
    x.ceil()
}

extern "C" fn jit_trunc(x: f64) -> f64 {
    x.trunc()
}

extern "C" fn jit_truncf(x: f32) -> f32 {
    x.trunc()
}

extern "C" fn jit_roundeven(x: f64) -> f64 {
    x.round_ties_even()
}

extern "C" fn jit_roundevenf(x: f32) -> f32 {
    x.round_ties_even()
}

extern "C" fn jit_fmod(x: f64, y: f64) -> f64 {
    x % y
}

extern "C" fn jit_fmodf(x: f32, y: f32) -> f32 {
    x % y
}

extern "C" fn jit_fma(a: f64, b: f64, c: f64) -> f64 {
    a.mul_add(b, c)
}

extern "C" fn jit_fmaf(a: f32, b: f32, c: f32) -> f32 {
    a.mul_add(b, c)
}

extern "C" fn jit_memcpy(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy_nonoverlapping(src, dst, len) };
    }
    dst
}

extern "C" fn jit_memmove(dst: *mut u8, src: *const u8, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::copy(src, dst, len) };
    }
    dst
}

extern "C" fn jit_memset(dst: *mut u8, value: i32, len: usize) -> *mut u8 {
    if len > 0 {
        unsafe { std::ptr::write_bytes(dst, value as u8, len) };
    }
    dst
}

extern "C" fn jit_memcmp(a: *const u8, b: *const u8, len: usize) -> i32 {
    if len == 0 {
        return 0;
    }
    let sa = unsafe { std::slice::from_raw_parts(a, len) };
    let sb = unsafe { std::slice::from_raw_parts(b, len) };
    for (&x, &y) in sa.iter().zip(sb.iter()) {
        if x != y {
            return i32::from(x) - i32::from(y);
        }
    }
    0
}

extern "C" fn jit_strlen(s: *const u8) -> usize {
    let mut n = 0usize;
    unsafe {
        while *s.add(n) != 0 {
            n += 1;
        }
    }
    n
}

extern "C" fn jit_standalone_alloc(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::alloc(layout) }
}

extern "C" fn jit_standalone_alloc_zeroed(size: usize, align: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if size == 0 {
        return align as *mut u8;
    }
    let Ok(layout) = std::alloc::Layout::from_size_align(size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::alloc_zeroed(layout) }
}

extern "C" fn jit_standalone_dealloc(ptr: *mut u8, size: usize, align: usize) {
    if size == 0 || (ptr as usize) < 4096 {
        return;
    }
    let align = align.max(1).next_power_of_two();
    if let Ok(layout) = std::alloc::Layout::from_size_align(size, align) {
        unsafe { std::alloc::dealloc(ptr, layout) };
    }
}

extern "C" fn jit_standalone_realloc(ptr: *mut u8, old_size: usize, align: usize, new_size: usize) -> *mut u8 {
    let align = align.max(1).next_power_of_two();
    if old_size == 0 || (ptr as usize) < 4096 {
        return jit_standalone_alloc(new_size, align);
    }
    if new_size == 0 {
        jit_standalone_dealloc(ptr, old_size, align);
        return align as *mut u8;
    }
    let Ok(old_layout) = std::alloc::Layout::from_size_align(old_size, align) else {
        return std::ptr::null_mut();
    };
    unsafe { std::alloc::realloc(ptr, old_layout, new_size) }
}

extern "C" fn jit_standalone_write_fd(fd: usize, ptr: *const u8, len: usize) -> isize {
    if len == 0 || ptr.is_null() {
        return 0;
    }
    unsafe { write(fd as i32, ptr.cast::<std::ffi::c_void>(), len) }
}

extern "C" fn jit_standalone_write_stdout(ptr: *const u8, len: usize) -> isize {
    jit_standalone_write_fd(1, ptr, len)
}

extern "C" fn jit_standalone_write_stderr(ptr: *const u8, len: usize) -> isize {
    jit_standalone_write_fd(2, ptr, len)
}

extern "C" fn jit_standalone_mmap(len: usize) -> *mut u8 {
    unsafe { mmap(std::ptr::null_mut(), len, 3, 0x22, -1, 0) }
}

extern "C" fn jit_standalone_munmap(ptr: *mut u8, len: usize) -> isize {
    unsafe { munmap(ptr, len) as isize }
}

pub const TLS_KIND_LOCAL: u32 = 0;
pub const TLS_KIND_EXTERNAL_DLSYM: u32 = 1;
pub const TLS_KIND_EXTERNAL_TPOFF: u32 = 2;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TlsDesc {
    pub engine_id: u64,
    pub data_id: u32,
    pub kind: u32,
    pub init_len: u32,
    pub init_ptr: *const u8,
    pub handle: *mut u8,
}

type TlsMap = BTreeMap<(u64, u32), Box<[u8]>>;
type ExtTlsMap = BTreeMap<(u64, u32), usize>;

thread_local! {
    static TLS_STORAGE: RefCell<TlsMap> = const { RefCell::new(BTreeMap::new()) };
    static EXT_TLS_CACHE: RefCell<ExtTlsMap> = const { RefCell::new(BTreeMap::new()) };
}

pub extern "C" fn jit_tls_get_addr(desc: *const TlsDesc) -> *mut u8 {
    let desc = unsafe { *desc };
    if desc.kind == TLS_KIND_EXTERNAL_TPOFF {
        let tpoff = desc.init_ptr as isize;
        return nanorust_sys::thread_pointer().wrapping_add_signed(tpoff) as *mut u8;
    }
    if desc.kind == TLS_KIND_EXTERNAL_DLSYM {
        return EXT_TLS_CACHE.with(|cache| {
            let key = (desc.engine_id, desc.data_id);
            if let Some(&addr) = cache.borrow().get(&key) {
                return addr as *mut u8;
            }
            let ptr = unsafe { dlsym(desc.handle.cast(), desc.init_ptr as *const i8) }.cast::<u8>();
            assert!(!ptr.is_null(), "external TLS symbol lookup returned null");
            cache.borrow_mut().insert(key, ptr as usize);
            ptr
        });
    }
    TLS_STORAGE.with(|storage| {
        let mut map = storage.borrow_mut();
        let entry = map.entry((desc.engine_id, desc.data_id)).or_insert_with(|| {
            let len = (desc.init_len as usize).max(1);
            let mut buf = vec![0u8; len].into_boxed_slice();
            if desc.init_len > 0 && !desc.init_ptr.is_null() {
                unsafe {
                    std::ptr::copy_nonoverlapping(desc.init_ptr, buf.as_mut_ptr(), desc.init_len as usize);
                }
            }
            buf
        });
        entry.as_mut_ptr()
    })
}

pub fn cleanup_tls_for_engine(engine_id: u64) {
    TLS_STORAGE.with(|storage| {
        storage.borrow_mut().retain(|&(id, _), _| id != engine_id);
    });
    EXT_TLS_CACHE.with(|cache| {
        cache.borrow_mut().retain(|&(id, _), _| id != engine_id);
    });
}

pub fn builtin_symbol(name: &str) -> Option<usize> {
    let addr = match name {
        "__udivti3" => jit_udivti3 as *const () as usize,
        "__divti3" => jit_divti3 as *const () as usize,
        "__umodti3" => jit_umodti3 as *const () as usize,
        "__modti3" => jit_modti3 as *const () as usize,
        "__floattidf" => jit_floattidf as *const () as usize,
        "__floattisf" => jit_floattisf as *const () as usize,
        "__floatuntidf" => jit_floatuntidf as *const () as usize,
        "__floatuntisf" => jit_floatuntisf as *const () as usize,
        "__fixdfti" => jit_fixdfti as *const () as usize,
        "__fixunsdfti" => jit_fixunsdfti as *const () as usize,
        "floor" => jit_floor as *const () as usize,
        "floorf" => jit_floorf as *const () as usize,
        "ceil" => jit_ceil as *const () as usize,
        "ceilf" => jit_ceilf as *const () as usize,
        "trunc" => jit_trunc as *const () as usize,
        "truncf" => jit_truncf as *const () as usize,
        "roundeven" => jit_roundeven as *const () as usize,
        "roundevenf" => jit_roundevenf as *const () as usize,
        "fmod" => jit_fmod as *const () as usize,
        "fmodf" => jit_fmodf as *const () as usize,
        "fma" => jit_fma as *const () as usize,
        "fmaf" => jit_fmaf as *const () as usize,
        "memcpy" => jit_memcpy as *const () as usize,
        "memmove" => jit_memmove as *const () as usize,
        "memset" => jit_memset as *const () as usize,
        "memcmp" => jit_memcmp as *const () as usize,
        "strlen" => jit_strlen as *const () as usize,
        "__nanorust_alloc" => jit_standalone_alloc as *const () as usize,
        "__nanorust_alloc_zeroed" => jit_standalone_alloc_zeroed as *const () as usize,
        "__nanorust_dealloc" => jit_standalone_dealloc as *const () as usize,
        "__nanorust_realloc" => jit_standalone_realloc as *const () as usize,
        "__nanorust_write_stdout" => jit_standalone_write_stdout as *const () as usize,
        "__nanorust_write_stderr" => jit_standalone_write_stderr as *const () as usize,
        "__nanorust_mmap" => jit_standalone_mmap as *const () as usize,
        "__nanorust_munmap" => jit_standalone_munmap as *const () as usize,
        "__nanorust_panic" => crate::eh::jit_standalone_panic_hook as *const () as usize,
        "__nanorust_panic_abort"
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
        | "panic_misaligned_pointer_dereference" => crate::eh::jit_standalone_abort_hook as *const () as usize,
        "__tls_get_addr" => jit_tls_get_addr as *const () as usize,
        "__dso_handle" => &raw const DSO_HANDLE as usize,
        "__nanorust_jit_panic" => crate::eh::jit_panic_hook as *const () as usize,
        "__nanorust_jit_abort" => crate::eh::jit_abort_hook as *const () as usize,
        "__nanorust_jit_unwind" => crate::eh::jit_unwind_hook as *const () as usize,
        "rust_eh_personality" => return dlsym_default(name).or_else(|| dlsym_default("__gcc_personality_v0")),
        _ => return None,
    };
    Some(addr)
}

fn libm_handle() -> Option<usize> {
    static HANDLE: OnceLock<Option<usize>> = OnceLock::new();
    *HANDLE.get_or_init(|| {
        for candidate in ["libm.so.6", "libm.so"] {
            let Ok(c_name) = CString::new(candidate) else {
                continue;
            };
            let handle = unsafe { dlopen(c_name.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
            if !handle.is_null() {
                return Some(handle as usize);
            }
        }
        None
    })
}

pub fn dlsym_default_handle(name: &str) -> Option<(usize, *mut c_void)> {
    if let Some(addr) = dlsym_with_handle(RTLD_DEFAULT, name) {
        return Some((addr, RTLD_DEFAULT));
    }
    libm_handle().and_then(|handle| {
        let ptr = handle as *mut c_void;
        dlsym_with_handle(ptr, name).map(|addr| (addr, ptr))
    })
}

pub fn dlsym_default(name: &str) -> Option<usize> {
    dlsym_default_handle(name).map(|(addr, _)| addr)
}
