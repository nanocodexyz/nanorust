use crate::runtime;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::panic::AssertUnwindSafe;
use std::sync::{Once, OnceLock};

const SIGILL: i32 = 4;
const SIGBUS: i32 = 7;
const SIGFPE: i32 = 8;
const SIGSEGV: i32 = 11;
const TRAP_SIGNALS: [i32; 4] = [SIGILL, SIGBUS, SIGFPE, SIGSEGV];
const SA_NODEFER: i32 = 0x4000_0000;
const PANIC_MESSAGE_BYTES_MAX: usize = 4096;
const EH_TERMINATOR_BYTES: usize = 4;

#[repr(C)]
#[derive(Clone, Copy)]
struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

const SIG_ACTION_DEFAULT: SigAction = SigAction {
    handler: 0,
    mask: [0; 16],
    flags: 0,
    restorer: 0,
};

#[repr(C, align(16))]
struct JmpBuf {
    words: [u64; 32],
}

unsafe extern "C" {
    fn __sigsetjmp(env: *mut u8, savemask: i32) -> i32;
    fn siglongjmp(env: *mut u8, val: i32) -> !;
    fn sigaction(signum: i32, act: *const SigAction, oldact: *mut SigAction) -> i32;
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
        if state.active.get() {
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
        .unwrap_or(SIG_ACTION_DEFAULT);
    unsafe {
        sigaction(sig, &previous, std::ptr::null_mut());
    }
}

fn ensure_signal_handlers() {
    INSTALL_SIGNAL_ONCE.call_once(|| {
        let mut previous = [SIG_ACTION_DEFAULT; TRAP_SIGNALS.len()];
        for (slot, &sig) in previous.iter_mut().zip(&TRAP_SIGNALS) {
            unsafe {
                sigaction(sig, std::ptr::null(), slot);
            }
        }
        let _ = PREVIOUS_ACTIONS.set(previous);
        let act = SigAction {
            handler: jit_signal_handler as *const () as usize,
            mask: [0; 16],
            flags: SA_NODEFER,
            restorer: 0,
        };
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
        if state.active.get() {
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

pub extern "C-unwind" fn jit_unwind_hook(msg_ptr: *const u8, msg_len: usize) -> ! {
    std::panic::resume_unwind(Box::new(read_message(msg_ptr, msg_len, "panic")))
}

#[inline(never)]
fn guarded(body: &mut dyn FnMut()) -> i32 {
    let buf = TRAP_STATE.with(|state| state.buf.get() as *mut u8);
    let jumped = unsafe { __sigsetjmp(buf, 1) };
    if jumped == 0 {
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

pub fn catch_jit_call<T, F>(f: F) -> Result<T, String>
where
    F: FnOnce() -> T,
{
    ensure_signal_handlers();
    let already = TRAP_STATE.with(|state| state.active.replace(true));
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
            for &addr in &self.ptrs {
                unsafe { dereg(addr as *const u8) };
            }
        }
    }
}
