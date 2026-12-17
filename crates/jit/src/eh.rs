use crate::mem::{Arena, MappedFile};
use crate::runtime::{self, SharedLib};
use nanorust_sys::{SA_NODEFER, SIGBUS, SIGFPE, SIGILL, SIGSEGV, SigAction, sigaction, siglongjmp, sigsetjmp};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::BTreeMap;
use std::ffi::c_void;
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::sync::{Mutex, Once, OnceLock};

const TRAP_SIGNALS: [i32; 4] = [SIGILL, SIGBUS, SIGFPE, SIGSEGV];
const PANIC_MESSAGE_BYTES_MAX: usize = 4096;
const EH_TERMINATOR_BYTES: usize = 4;
const RUST_EXCEPTION_CLASS: u64 = 0x5453_5552_005a_4f4d;
const UA_SEARCH_PHASE: i32 = 1;
const UA_HANDLER_FRAME: i32 = 4;
const URC_HANDLER_FOUND: i32 = 6;
const URC_INSTALL_CONTEXT: i32 = 7;
const URC_CONTINUE_UNWIND: i32 = 8;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CallOutcome {
    Ok,
    ReturnedErr(String),
    Panicked(String),
}

#[derive(Clone, Copy, Debug)]
pub struct ForeignStdEh {
    pub fbase: usize,
    pub panic_cleanup: usize,
    pub payload_as_str: usize,
    pub panic_count_get: usize,
    pub panic_count_decrease: usize,
    pub dealloc: usize,
}

#[repr(C)]
struct DlInfo {
    dli_fname: *const i8,
    dli_fbase: *mut c_void,
    dli_sname: *const i8,
    dli_saddr: *mut c_void,
}

#[repr(C, align(16))]
struct JmpBuf {
    words: [u64; 32],
}

unsafe extern "C" {
    fn _Unwind_SetGR(context: *mut c_void, index: i32, value: usize);
    fn _Unwind_SetIP(context: *mut c_void, value: usize);
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> i32;
}

struct TrapState {
    active: Cell<bool>,
    signal: Cell<i32>,
    buf: UnsafeCell<JmpBuf>,
    message: RefCell<String>,
}

thread_local! {
    static TRAP_STATE: TrapState = const {
        TrapState {
            active: Cell::new(false),
            signal: Cell::new(0),
            buf: UnsafeCell::new(JmpBuf { words: [0; 32] }),
            message: RefCell::new(String::new()),
        }
    };
    static ACTIVE_FOREIGN_EH: Cell<Option<ForeignStdEh>> = const { Cell::new(None) };
    static LANDING_PAD_ADDR: Cell<usize> = const { Cell::new(0) };
    static CACHED_CANARY_BASE: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

static INSTALL_SIGNAL_ONCE: Once = Once::new();
static PREVIOUS_ACTIONS: OnceLock<[SigAction; TRAP_SIGNALS.len()]> = OnceLock::new();

fn signal_label(sig: i32) -> &'static str {
    match sig {
        SIGILL => "trap (SIGILL)",
        SIGFPE => "arithmetic fault (SIGFPE)",
        SIGSEGV => "memory fault (SIGSEGV)",
        SIGBUS => "bus fault (SIGBUS)",
        _ => "fatal signal",
    }
}

extern "C" fn jit_signal_handler(sig: i32) {
    let buf = TRAP_STATE.with(|state| {
        if state.active.replace(false) {
            state.signal.set(sig);
            Some(state.buf.get() as *mut u8)
        } else {
            None
        }
    });
    if let Some(buf) = buf {
        unsafe { siglongjmp(buf, sig.max(1)) };
    }
    let previous = PREVIOUS_ACTIONS
        .get()
        .and_then(|actions| TRAP_SIGNALS.iter().position(|&s| s == sig).map(|at| actions[at]))
        .unwrap_or(SigAction::DEFAULT);
    unsafe {
        sigaction(sig, &previous, std::ptr::null_mut());
    }
}

fn ensure_signal_handlers() {
    INSTALL_SIGNAL_ONCE.call_once(|| {
        let mut previous = [SigAction::DEFAULT; TRAP_SIGNALS.len()];
        for (slot, &sig) in previous.iter_mut().zip(&TRAP_SIGNALS) {
            unsafe {
                sigaction(sig, std::ptr::null(), slot);
            }
        }
        let _ = PREVIOUS_ACTIONS.set(previous);
        let act = SigAction::new(jit_signal_handler as *const () as usize, SA_NODEFER);
        for &sig in &TRAP_SIGNALS {
            unsafe {
                sigaction(sig, &act, std::ptr::null_mut());
            }
        }
    });
}

fn read_message(msg_ptr: *const u8, msg_len: usize, fallback: &str) -> String {
    if msg_ptr.is_null() || msg_len == 0 {
        return fallback.to_string();
    }
    let len = msg_len.min(PANIC_MESSAGE_BYTES_MAX);
    let bytes = unsafe { std::slice::from_raw_parts(msg_ptr, len) };
    String::from_utf8_lossy(bytes).into_owned()
}

pub extern "C" fn jit_panic_hook(msg_ptr: *const u8, msg_len: usize) -> ! {
    let msg = read_message(msg_ptr, msg_len, "panic");
    let buf = TRAP_STATE.with(|state| {
        if state.active.replace(false) {
            *state.message.borrow_mut() = msg.clone();
            Some(state.buf.get() as *mut u8)
        } else {
            None
        }
    });
    match buf {
        Some(buf) => unsafe { siglongjmp(buf, 1) },
        None => {
            eprintln!("jit code panicked outside a guarded call: {msg}");
            std::process::abort()
        }
    }
}

pub extern "C" fn jit_abort_hook() -> ! {
    let msg = b"abort";
    jit_panic_hook(msg.as_ptr(), msg.len())
}

pub extern "C" fn jit_standalone_panic_hook(msg_ptr: *const u8, msg_len: usize) -> ! {
    let msg = read_message(msg_ptr, msg_len, "standalone panic");
    let buf = TRAP_STATE.with(|state| {
        if state.active.replace(false) {
            *state.message.borrow_mut() = msg.clone();
            Some(state.buf.get() as *mut u8)
        } else {
            None
        }
    });
    match buf {
        Some(buf) => unsafe { siglongjmp(buf, 1) },
        None => std::process::exit(101),
    }
}

pub extern "C" fn jit_standalone_abort_hook() -> ! {
    let msg = b"standalone panic";
    jit_standalone_panic_hook(msg.as_ptr(), msg.len())
}

pub extern "C-unwind" fn jit_unwind_hook(msg_ptr: *const u8, msg_len: usize) -> ! {
    std::panic::resume_unwind(Box::new(read_message(msg_ptr, msg_len, "panic")))
}

struct ActiveTrapGuard;

impl Drop for ActiveTrapGuard {
    fn drop(&mut self) {
        TRAP_STATE.with(|state| state.active.set(false));
    }
}

#[inline(never)]
fn guarded(body: &mut dyn FnMut()) -> i32 {
    let buf = TRAP_STATE.with(|state| state.buf.get() as *mut u8);
    let jumped = unsafe { sigsetjmp(buf, 1) };
    if jumped == 0 {
        TRAP_STATE.with(|state| state.active.set(true));
        let _guard = ActiveTrapGuard;
        body();
    }
    jumped
}

fn payload_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "panic with a non-string payload".to_string()
    }
}

fn dladdr_fbase(addr: usize) -> Option<usize> {
    if addr == 0 {
        return None;
    }
    let mut info = DlInfo {
        dli_fname: std::ptr::null(),
        dli_fbase: std::ptr::null_mut(),
        dli_sname: std::ptr::null(),
        dli_saddr: std::ptr::null_mut(),
    };
    let ok = unsafe { dladdr(addr as *const c_void, &mut info) };
    if ok != 0 && !info.dli_fbase.is_null() {
        Some(info.dli_fbase as usize)
    } else {
        None
    }
}

unsafe extern "C" fn jit_foreign_catch_personality(
    _version: i32,
    actions: i32,
    exception_class: u64,
    exception_object: *mut u8,
    context: *mut c_void,
) -> i32 {
    if exception_class != RUST_EXCEPTION_CLASS || exception_object.is_null() {
        return URC_CONTINUE_UNWIND;
    }
    let Some(feh) = ACTIVE_FOREIGN_EH.with(Cell::get) else {
        return URC_CONTINUE_UNWIND;
    };
    let canary_ptr = unsafe { *(exception_object.add(0x20) as *const usize) };
    if CACHED_CANARY_BASE.with(Cell::get) != (canary_ptr, feh.fbase) {
        let Some(canary_base) = dladdr_fbase(canary_ptr) else {
            return URC_CONTINUE_UNWIND;
        };
        if canary_base != feh.fbase {
            return URC_CONTINUE_UNWIND;
        }
        CACHED_CANARY_BASE.with(|c| c.set((canary_ptr, feh.fbase)));
    }
    if (actions & UA_SEARCH_PHASE) != 0 {
        return URC_HANDLER_FOUND;
    }
    if (actions & UA_HANDLER_FRAME) != 0 {
        let lp = LANDING_PAD_ADDR.with(Cell::get);
        if lp != 0 {
            unsafe {
                _Unwind_SetGR(context, 0, exception_object as usize);
                _Unwind_SetIP(context, lp);
            }
            return URC_INSTALL_CONTEXT;
        }
    }
    URC_CONTINUE_UNWIND
}

type TrampolineFn = unsafe extern "C" fn(unsafe extern "C-unwind" fn(*mut c_void), *mut c_void, *mut *mut u8) -> u64;

struct CatchTrampoline {
    _eh: RegisteredEhFrames,
    _eh_bytes: Box<[u8]>,
    _arena: Arena,
    entry: TrampolineFn,
    landing_pad: usize,
}

unsafe impl Send for CatchTrampoline {}
unsafe impl Sync for CatchTrampoline {}

fn catch_trampoline() -> &'static CatchTrampoline {
    static TRAMPOLINE: OnceLock<CatchTrampoline> = OnceLock::new();
    TRAMPOLINE.get_or_init(|| {
        let mut arena = Arena::reserve(65536).expect("catch trampoline arena");
        let code: [u8; 45] = [
            0x55, 0x48, 0x89, 0xe5, 0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x89, 0xd3, 0x48, 0x89, 0xf8, 0x48, 0x89, 0xf7, 0xff, 0xd0, 0x31,
            0xc0, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x48, 0x89, 0x03, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x65, 0xf8, 0x5b,
            0x5d, 0xc3, 0x90,
        ];
        let code_addr = arena
            .emit_code(code.len(), 16, |dst, _| {
                dst.copy_from_slice(&code);
                Ok::<(), crate::JitError>(())
            })
            .expect("emit catch trampoline");
        let landing_pad = code_addr + 0x1d;
        let eh_bytes =
            build_trampoline_eh_frame(code_addr, code.len(), jit_foreign_catch_personality as *const () as usize).into_boxed_slice();
        let eh_addr = eh_bytes.as_ptr() as usize;
        let eh = RegisteredEhFrames::register_sections(&[(eh_addr, eh_bytes.len())]);
        let entry: TrampolineFn = unsafe { std::mem::transmute(code_addr) };
        CatchTrampoline {
            _arena: arena,
            _eh_bytes: eh_bytes,
            _eh: eh,
            entry,
            landing_pad,
        }
    })
}

fn build_trampoline_eh_frame(code_addr: usize, code_len: usize, personality_addr: usize) -> Vec<u8> {
    let mut cie_body = Vec::new();
    cie_body.extend_from_slice(&0u32.to_le_bytes());
    cie_body.push(1);
    cie_body.extend_from_slice(b"zP ");
    cie_body.push(1);
    cie_body.push(0x78);
    cie_body.push(16);
    cie_body.push(9);
    cie_body.push(0x00);
    cie_body.extend_from_slice(&(personality_addr as u64).to_le_bytes());
    cie_body.extend_from_slice(&[0x0c, 7, 8, 0x90, 1]);
    while (cie_body.len() + 4) % 8 != 0 {
        cie_body.push(0);
    }
    let cie_len = cie_body.len() as u32;
    let fde_offset = 4 + cie_body.len();
    let cie_pointer = (fde_offset + 4) as u32;

    let mut fde_body = Vec::new();
    fde_body.extend_from_slice(&cie_pointer.to_le_bytes());
    fde_body.extend_from_slice(&(code_addr as u64).to_le_bytes());
    fde_body.extend_from_slice(&(code_len as u64).to_le_bytes());
    fde_body.push(0);
    fde_body.extend_from_slice(&[0x41, 0x0e, 16, 0x86, 2]);
    fde_body.extend_from_slice(&[0x43, 0x0d, 6]);
    fde_body.extend_from_slice(&[0x41, 0x83, 3]);
    while (fde_body.len() + 4) % 8 != 0 {
        fde_body.push(0);
    }
    let fde_len = fde_body.len() as u32;

    let mut out = Vec::with_capacity(4 + cie_body.len() + 4 + fde_body.len() + 4);
    out.extend_from_slice(&cie_len.to_le_bytes());
    out.extend_from_slice(&cie_body);
    out.extend_from_slice(&fde_len.to_le_bytes());
    out.extend_from_slice(&fde_body);
    out.extend_from_slice(&0u32.to_le_bytes());
    out
}

#[repr(C)]
struct FatPtr {
    data: *mut u8,
    vtable: *const usize,
}

#[repr(C)]
struct StrParts {
    ptr: *const u8,
    len: usize,
}

fn decode_foreign_panic(feh: ForeignStdEh, ex_ptr: *mut u8) -> String {
    let cleanup: unsafe extern "C" fn(*mut u8) -> FatPtr = unsafe { std::mem::transmute(feh.panic_cleanup) };
    let payload = unsafe { cleanup(ex_ptr) };
    let msg = if feh.payload_as_str != 0 && !payload.data.is_null() && !payload.vtable.is_null() {
        let as_str: unsafe extern "C" fn(*const u8, *const usize) -> StrParts = unsafe { std::mem::transmute(feh.payload_as_str) };
        let parts = unsafe { as_str(payload.data, payload.vtable) };
        if !parts.ptr.is_null() && parts.len < 65536 {
            let slice = unsafe { std::slice::from_raw_parts(parts.ptr, parts.len) };
            String::from_utf8_lossy(slice).into_owned()
        } else {
            "panic (foreign libstd payload)".to_string()
        }
    } else {
        "panic (foreign libstd payload)".to_string()
    };
    if !payload.data.is_null() && !payload.vtable.is_null() {
        let drop_fn: Option<unsafe extern "C" fn(*mut u8)> = unsafe { std::mem::transmute(*payload.vtable) };
        let size = unsafe { *payload.vtable.add(1) };
        let align = unsafe { *payload.vtable.add(2) };
        if let Some(drop_in_place) = drop_fn {
            unsafe { drop_in_place(payload.data) };
        }
        if size > 0 && feh.dealloc != 0 {
            let dealloc: unsafe extern "C" fn(*mut u8, usize, usize) = unsafe { std::mem::transmute(feh.dealloc) };
            unsafe { dealloc(payload.data, size, align) };
        }
    }
    if feh.panic_count_decrease != 0 {
        let dec: unsafe extern "C" fn() = unsafe { std::mem::transmute(feh.panic_count_decrease) };
        unsafe { dec() };
    }
    msg
}

pub fn discover_foreign_std_eh(path: &Path, lib: &SharedLib) -> Option<ForeignStdEh> {
    let name = path.file_name()?.to_str()?;
    if !name.contains("libstd") {
        return None;
    }
    let key = path.to_string_lossy().into_owned();
    static CACHE: OnceLock<Mutex<BTreeMap<String, Option<ForeignStdEh>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock()
        && let Some(&cached) = guard.get(&key)
    {
        return cached;
    }
    let found = scan_libstd_dynsym(path, lib);
    if let Ok(mut guard) = cache.lock() {
        guard.insert(key, found);
    }
    found
}

fn scan_libstd_dynsym(path: &Path, lib: &SharedLib) -> Option<ForeignStdEh> {
    let mapped = MappedFile::open(path).ok()?;
    let bytes = mapped.as_bytes();
    if bytes.len() < 64 || &bytes[..4] != b"ELF" || bytes[4] != 2 || bytes[5] != 1 {
        return None;
    }
    let shoff = u64::from_le_bytes(bytes[40..48].try_into().ok()?) as usize;
    let shentsize = u16::from_le_bytes(bytes[58..60].try_into().ok()?) as usize;
    let shnum = u16::from_le_bytes(bytes[60..62].try_into().ok()?) as usize;
    let mut dynsym_off = 0usize;
    let mut dynsym_size = 0usize;
    let mut dynsym_entsize = 24usize;
    let mut dynsym_link = 0usize;
    let mut sec_ranges: Vec<(usize, usize)> = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let base = shoff.checked_add(i.checked_mul(shentsize)?)?;
        if base + 64 > bytes.len() {
            return None;
        }
        let sh_type = u32::from_le_bytes(bytes[base + 4..base + 8].try_into().ok()?);
        let sh_offset = u64::from_le_bytes(bytes[base + 24..base + 32].try_into().ok()?) as usize;
        let sh_size = u64::from_le_bytes(bytes[base + 32..base + 40].try_into().ok()?) as usize;
        let sh_link = u32::from_le_bytes(bytes[base + 40..base + 44].try_into().ok()?) as usize;
        let sh_entsize = u64::from_le_bytes(bytes[base + 56..base + 64].try_into().ok()?) as usize;
        sec_ranges.push((sh_offset, sh_size));
        if sh_type == 11 {
            dynsym_off = sh_offset;
            dynsym_size = sh_size;
            dynsym_entsize = sh_entsize.max(24);
            dynsym_link = sh_link;
        }
    }
    if dynsym_size == 0 || dynsym_link >= sec_ranges.len() {
        return None;
    }
    let (dynstr_off, dynstr_size) = sec_ranges[dynsym_link];
    let dynstr = bytes.get(dynstr_off..dynstr_off.checked_add(dynstr_size)?)?;
    let sym_count = dynsym_size / dynsym_entsize;
    let mut sym_cleanup: Option<&str> = None;
    let mut sym_payload: Option<&str> = None;
    let mut sym_get: Option<&str> = None;
    let mut sym_dec: Option<&str> = None;
    let mut sym_dealloc: Option<&str> = None;
    for i in 0..sym_count {
        let off = dynsym_off + i * dynsym_entsize;
        if off + 24 > bytes.len() {
            break;
        }
        let st_name = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?) as usize;
        if st_name == 0 || st_name >= dynstr.len() {
            continue;
        }
        let mut end = st_name;
        while end < dynstr.len() && dynstr[end] != 0 {
            end += 1;
        }
        let Ok(sym) = std::str::from_utf8(&dynstr[st_name..end]) else {
            continue;
        };
        if sym_cleanup.is_none() && (sym == "__rust_panic_cleanup" || sym.ends_with("___rust_panic_cleanup")) {
            sym_cleanup = Some(sym);
        } else if sym_payload.is_none() && sym.contains("panicking") && sym.contains("payload_as_str") {
            sym_payload = Some(sym);
        } else if sym_get.is_none() && sym.contains("panic_count") && sym.contains("9get_count") {
            sym_get = Some(sym);
        } else if sym_dec.is_none() && sym.contains("panic_count") && sym.contains("8decrease") {
            sym_dec = Some(sym);
        } else if sym_dealloc.is_none() && (sym == "__rust_dealloc" || sym.ends_with("___rust_dealloc")) {
            sym_dealloc = Some(sym);
        }
    }
    let panic_cleanup = lib.dlsym(sym_cleanup?)?;
    let fbase = dladdr_fbase(panic_cleanup)?;
    let payload_as_str = sym_payload.and_then(|s| lib.dlsym(s)).unwrap_or(0);
    let panic_count_get = sym_get.and_then(|s| lib.dlsym(s)).unwrap_or(0);
    let panic_count_decrease = sym_dec.and_then(|s| lib.dlsym(s)).unwrap_or(0);
    let dealloc = sym_dealloc.and_then(|s| lib.dlsym(s)).unwrap_or(0);
    Some(ForeignStdEh {
        fbase,
        panic_cleanup,
        payload_as_str,
        panic_count_get,
        panic_count_decrease,
        dealloc,
    })
}

pub fn catch_jit_call_result_with_eh<F>(foreign_eh: Option<ForeignStdEh>, f: F) -> CallOutcome
where
    F: FnOnce() -> Result<(), String>,
{
    match catch_jit_call_with_eh(foreign_eh, f) {
        Ok(Ok(())) => CallOutcome::Ok,
        Ok(Err(msg)) => CallOutcome::ReturnedErr(msg),
        Err(msg) => CallOutcome::Panicked(msg),
    }
}

pub fn catch_jit_call_with_eh<T, F>(foreign_eh: Option<ForeignStdEh>, f: F) -> Result<T, String>
where
    F: FnOnce() -> T,
{
    let Some(feh) = foreign_eh else {
        return catch_jit_call(f);
    };
    struct State<F, T> {
        func: Option<F>,
        result: Option<T>,
    }
    unsafe extern "C-unwind" fn invoke<F: FnOnce() -> T, T>(ptr: *mut c_void) {
        let state = unsafe { &mut *(ptr as *mut State<F, T>) };
        if let Some(func) = state.func.take() {
            state.result = Some(func());
        }
    }
    let tramp = catch_trampoline();
    let mut state = State {
        func: Some(f),
        result: None,
    };
    let count_before = if feh.panic_count_get != 0 {
        let get_count: unsafe extern "C" fn() -> usize = unsafe { std::mem::transmute(feh.panic_count_get) };
        unsafe { get_count() }
    } else {
        0
    };
    let mut caught_ex: *mut u8 = std::ptr::null_mut();
    let prev_eh = ACTIVE_FOREIGN_EH.with(|c| c.replace(Some(feh)));
    let prev_lp = LANDING_PAD_ADDR.with(|c| c.replace(tramp.landing_pad));
    let res =
        catch_jit_call(|| unsafe { (tramp.entry)(invoke::<F, T>, (&mut state as *mut State<F, T>).cast::<c_void>(), &mut caught_ex) });
    ACTIVE_FOREIGN_EH.with(|c| c.set(prev_eh));
    LANDING_PAD_ADDR.with(|c| c.set(prev_lp));
    match res {
        Ok(0) => state.result.ok_or_else(|| "guarded call returned without a value".to_string()),
        Ok(_) => Err(decode_foreign_panic(feh, caught_ex)),
        Err(msg) => {
            if feh.panic_count_get != 0 && feh.panic_count_decrease != 0 {
                let get_count: unsafe extern "C" fn() -> usize = unsafe { std::mem::transmute(feh.panic_count_get) };
                let dec: unsafe extern "C" fn() = unsafe { std::mem::transmute(feh.panic_count_decrease) };
                let count_after = unsafe { get_count() };
                for _ in count_before..count_after {
                    unsafe { dec() };
                }
            }
            Err(msg)
        }
    }
}

pub fn catch_jit_call<T, F>(f: F) -> Result<T, String>
where
    F: FnOnce() -> T,
{
    ensure_signal_handlers();
    let already = TRAP_STATE.with(|state| state.active.get());
    assert!(!already, "guarded jit calls do not nest");
    TRAP_STATE.with(|state| {
        state.signal.set(0);
        state.message.borrow_mut().clear();
    });
    let mut f = Some(f);
    let mut value: Option<T> = None;
    let unwind_result = std::panic::catch_unwind(AssertUnwindSafe(|| {
        guarded(&mut || {
            if let Some(f) = f.take() {
                value = Some(f());
            }
        })
    }));
    let (signal, message) = TRAP_STATE.with(|state| {
        state.active.set(false);
        (state.signal.replace(0), std::mem::take(&mut *state.message.borrow_mut()))
    });
    match unwind_result {
        Ok(0) => value.ok_or_else(|| "guarded call returned without a value".to_string()),
        Ok(_) if signal != 0 => Err(signal_label(signal).to_string()),
        Ok(code) if message.is_empty() => Err(format!("trap code {code}")),
        Ok(_) => Err(message),
        Err(payload) => Err(payload_message(payload.as_ref())),
    }
}

type FrameFn = unsafe extern "C" fn(*const u8);

static EH_FRAME_FNS: std::sync::OnceLock<(Option<FrameFn>, Option<FrameFn>)> = std::sync::OnceLock::new();
static EH_LOCK: Mutex<()> = Mutex::new(());

fn eh_frame_fns() -> (Option<FrameFn>, Option<FrameFn>) {
    *EH_FRAME_FNS.get_or_init(|| {
        let reg = runtime::dlsym_default("__register_frame").map(|addr| unsafe { std::mem::transmute::<usize, FrameFn>(addr) });
        let dereg = runtime::dlsym_default("__deregister_frame").map(|addr| unsafe { std::mem::transmute::<usize, FrameFn>(addr) });
        (reg, dereg)
    })
}

pub struct RegisteredEhFrames {
    ptrs: Vec<usize>,
    deregister: Option<FrameFn>,
}

impl RegisteredEhFrames {
    pub fn empty() -> Self {
        Self {
            ptrs: Vec::new(),
            deregister: None,
        }
    }

    pub fn register_sections(sections: &[(usize, usize)]) -> Self {
        if sections.is_empty() {
            return Self::empty();
        }
        let (Some(reg_fn), dereg_fn) = eh_frame_fns() else {
            return Self::empty();
        };
        let _lock = EH_LOCK.lock();
        let mut ptrs = Vec::with_capacity(sections.len());
        for &(addr, len) in sections {
            if addr != 0 && len > EH_TERMINATOR_BYTES {
                unsafe { reg_fn(addr as *const u8) };
                ptrs.push(addr);
            }
        }
        Self {
            ptrs,
            deregister: dereg_fn,
        }
    }

    pub fn count(&self) -> usize {
        self.ptrs.len()
    }
}

impl Drop for RegisteredEhFrames {
    fn drop(&mut self) {
        if let Some(dereg) = self.deregister {
            let _lock = EH_LOCK.lock();
            for &addr in &self.ptrs {
                unsafe { dereg(addr as *const u8) };
            }
        }
    }
}
