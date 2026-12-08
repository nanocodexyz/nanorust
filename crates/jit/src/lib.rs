pub mod archive;
pub mod eh;
pub mod elf;
mod mem;
mod runtime;
pub(crate) mod table;
pub mod testing;
mod trampoline;

use mem::Arena;
use nanorust_ir::{
    Body, CallConv, DataId, DataInit, FuncId, Module, ParamKind, Signature, SymbolRef, Type, VerifyError, decode_module, parse_module,
    verify_decls, verify_function,
};
use nanorust_opt::{Pass, noalias_params, run_function_pass};
use nanorust_x86_64::{CodeReloc, Compiler as X86Compiler, RelocKind, RelocTarget};
use runtime::{TlsDesc, builtin_symbol, cleanup_tls_for_engine, dlsym_default};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::Path;
use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};
use trampoline::{
    CallFrame, ENTRY_STUB_BYTES, LAZY_STUB_BYTES, PLT_STUB_BYTES, TIER_GATE_STUB_BYTES, cached_invoke_trampoline,
    common_lazy_trampoline_len, write_common_lazy_trampoline, write_entry_stub, write_lazy_stub, write_plt_stub, write_tier_gate_stub,
};

pub use elf::{ElfModule, ElfStats, ElfSymbolInfo, PatchReport, is_relocatable_object, is_shared_object};
pub use mem::{ARENA_BYTES_DEFAULT, MappedFile};

pub const DEFAULT_TIER_UP_THRESHOLD: u64 = 64;
const IR_BINARY_MAGIC: &[u8; 8] = b"NRIRBIN1";

const GOT_PLT_CHUNK_ENTRIES: usize = 512;
const INT_ARG_REGS: usize = 6;
const FLOAT_ARG_REGS: usize = 8;
const RETURNS_MAX: usize = 2;

static NEXT_ENGINE_ID: AtomicU64 = AtomicU64::new(1);

thread_local! {
    static LAST_JIT_ERROR: RefCell<Option<JitError>> = const { RefCell::new(None) };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JitConfig {
    pub arena_bytes: usize,
    pub auto_tier_up_threshold: Option<u64>,
}

impl Default for JitConfig {
    fn default() -> JitConfig {
        JitConfig {
            arena_bytes: ARENA_BYTES_DEFAULT,
            auto_tier_up_threshold: Some(DEFAULT_TIER_UP_THRESHOLD),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Tier {
    Uncompiled,
    Template,
    Full,
    Optimized,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stats {
    pub defined_functions: usize,
    pub compiled_functions: usize,
    pub template_hits: usize,
    pub full_fallbacks: usize,
    pub tiered_up: usize,
    pub auto_tier_ups: usize,
    pub hot_patches: usize,
    pub arena_used_bytes: usize,
    pub arena_capacity_bytes: usize,
    pub total_calls: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum JitError {
    Verify(VerifyError),
    MmapFailed { bytes: usize },
    MprotectFailed { bytes: usize },
    ArenaExhausted { requested: usize, available: usize },
    MissingFunction { name: String },
    FunctionHasNoBody { func: FuncId },
    ArgCountMismatch { expected: usize, got: usize },
    UnsupportedSignature { what: String },
    CompileFailed { symbol: String, what: String },
    UnresolvedSymbol { name: String },
    RelocOutOfRange { offset: u32, delta: i64 },
    InvalidReloc { offset: u32, what: String },
    ElfInvalid { reason: String },
    IrLoadFailed { reason: String },
}

impl fmt::Display for JitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            JitError::Verify(error) => write!(f, "invalid IR: {error}"),
            JitError::MmapFailed { bytes } => write!(f, "mmap failed for {bytes} bytes"),
            JitError::MprotectFailed { bytes } => write!(f, "mprotect failed for {bytes} bytes"),
            JitError::ArenaExhausted { requested, available } => {
                write!(f, "jit arena exhausted: requested {requested} bytes, {available} available")
            }
            JitError::MissingFunction { name } => write!(f, "no function named {name}"),
            JitError::FunctionHasNoBody { func } => write!(f, "function f{} has no body", func.index()),
            JitError::ArgCountMismatch { expected, got } => write!(f, "expected {expected} arguments, got {got}"),
            JitError::UnsupportedSignature { what } => write!(f, "unsupported signature: {what}"),
            JitError::CompileFailed { symbol, what } => write!(f, "compile failed for {symbol}: {what}"),
            JitError::UnresolvedSymbol { name } => write!(f, "unresolved external symbol: {name}"),
            JitError::RelocOutOfRange { offset, delta } => write!(f, "relocation at {offset} out of i32 range: {delta}"),
            JitError::InvalidReloc { offset, what } => write!(f, "invalid relocation at {offset}: {what}"),
            JitError::ElfInvalid { reason } => write!(f, "invalid ELF object: {reason}"),
            JitError::IrLoadFailed { reason } => write!(f, "failed to load IR module: {reason}"),
        }
    }
}

impl std::error::Error for JitError {}

#[derive(Clone, Copy)]
enum GotKeyRef<'a> {
    Func(FuncId),
    Data(DataId),
    Extern(&'a str),
}

struct GotPltChunk {
    got_base: *mut usize,
    plt_base: usize,
    used: usize,
    cap: usize,
}

unsafe impl Send for GotPltChunk {}

struct EngineState {
    module: Module,
    arena: Arena,
    x86: Option<X86Compiler>,
    scratch_code: Vec<u8>,
    scratch_relocs: Vec<CodeReloc>,
    custom_symbols: BTreeMap<String, usize>,
    tiers: Vec<Tier>,
    data_addrs: Vec<usize>,
    tls_desc_addrs: Vec<usize>,
    got_chunks: Vec<GotPltChunk>,
    got_funcs: crate::table::IntMap<(usize, usize)>,
    got_datas: crate::table::IntMap<(usize, usize)>,
    got_externs: crate::table::OwnedSymTable<(usize, usize)>,
    template_hits: usize,
    full_fallbacks: usize,
    tiered_up: usize,
    auto_tier_ups: usize,
    hot_patches: usize,
}

struct WorkerQueue {
    queued: BTreeSet<usize>,
    in_flight: Option<usize>,
    shutdown: bool,
}

struct GlobalTierQueue {
    jobs: VecDeque<(usize, usize, u64)>,
    in_flight_inner: usize,
}

struct GlobalTierWorker {
    queue: Mutex<GlobalTierQueue>,
    work_cv: Condvar,
    done_cv: Condvar,
}

static GLOBAL_TIER_WORKER: OnceLock<GlobalTierWorker> = OnceLock::new();

fn global_tier_worker() -> &'static GlobalTierWorker {
    GLOBAL_TIER_WORKER.get_or_init(|| {
        let _ = std::thread::Builder::new()
            .name("nanorust-jit-tier".to_string())
            .spawn(global_background_worker_loop)
            .expect("spawn jit tier-up worker");
        GlobalTierWorker {
            queue: Mutex::new(GlobalTierQueue {
                jobs: VecDeque::new(),
                in_flight_inner: 0,
            }),
            work_cv: Condvar::new(),
            done_cv: Condvar::new(),
        }
    })
}

struct EngineInner {
    id: u64,
    stub_addrs: Vec<usize>,
    tier_gate_stub_addrs: Vec<usize>,
    slot_table: *mut AtomicUsize,
    impl_slot_table: *mut AtomicUsize,
    heat_table: *mut AtomicU64,
    countdown_table: *mut AtomicI64,
    generations: Vec<AtomicU64>,
    auto_tier_up_threshold: AtomicU64,
    funcs_len: usize,
    invoke_fn: extern "C" fn(*mut CallFrame),
    error_stub: usize,
    state: Mutex<EngineState>,
    worker_queue: Mutex<WorkerQueue>,
    done_cv: Condvar,
}

unsafe impl Send for EngineInner {}
unsafe impl Sync for EngineInner {}

pub struct Engine {
    inner: *mut EngineInner,
}

unsafe impl Send for Engine {}
unsafe impl Sync for Engine {}

impl Drop for Engine {
    fn drop(&mut self) {
        if !self.inner.is_null() {
            let inner_addr = self.inner as usize;
            {
                let inner = unsafe { &*self.inner };
                let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
                queue.shutdown = true;
            }
            if let Some(worker) = GLOBAL_TIER_WORKER.get() {
                let mut gq = worker.queue.lock().expect("global jit worker lock");
                gq.jobs.retain(|&(addr, _, _)| addr != inner_addr);
                while gq.in_flight_inner == inner_addr {
                    gq = worker.done_cv.wait(gq).expect("global jit worker done cv");
                }
            }
            let boxed = unsafe { Box::from_raw(self.inner) };
            cleanup_tls_for_engine(boxed.id);
            drop(boxed);
            self.inner = std::ptr::null_mut();
        }
    }
}

fn enqueue_background_job(inner: &EngineInner, func_index: usize, generation: u64) {
    let inserted = {
        let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
        if queue.shutdown {
            return;
        }
        queue.queued.insert(func_index)
    };
    if inserted {
        let worker = global_tier_worker();
        let mut gq = worker.queue.lock().expect("global jit worker lock");
        gq.jobs.push_back((std::ptr::from_ref(inner) as usize, func_index, generation));
        worker.work_cv.notify_one();
    }
}

extern "C" fn jit_enqueue_tier_up(engine_ptr: *mut EngineInner, func_index: usize) -> usize {
    let inner = unsafe { &*engine_ptr };
    let code_addr = unsafe { (*inner.impl_slot_table.add(func_index)).load(Ordering::Acquire) };
    let gate_addr = inner.tier_gate_stub_addrs[func_index];
    if gate_addr != 0 && code_addr != 0 {
        let _ = unsafe { (*inner.slot_table.add(func_index)).compare_exchange(gate_addr, code_addr, Ordering::AcqRel, Ordering::Acquire) };
    }
    let generation = inner.generations[func_index].load(Ordering::Acquire);
    enqueue_background_job(inner, func_index, generation);
    code_addr
}

extern "C" fn jit_resolve(engine_ptr: *mut EngineInner, func_index: usize) -> usize {
    let inner = unsafe { &*engine_ptr };
    let func = FuncId::new(func_index);
    let (addr, enqueue_gen) = {
        let mut state = inner.state.lock().expect("jit engine lock");
        if state.tiers[func_index] != Tier::Uncompiled {
            let impl_addr = unsafe { (*inner.impl_slot_table.add(func_index)).load(Ordering::Acquire) };
            if impl_addr != 0 {
                return impl_addr;
            }
            return unsafe { (*inner.slot_table.add(func_index)).load(Ordering::Acquire) };
        }
        match compile_and_install(&mut state, inner, func, CompileMode::Lazy, true) {
            Ok((addr, _, enqueue_gen)) => (addr, enqueue_gen),
            Err(error) => {
                LAST_JIT_ERROR.with(|slot| *slot.borrow_mut() = Some(error));
                return inner.error_stub;
            }
        }
    };
    if let Some(generation) = enqueue_gen {
        enqueue_background_job(inner, func_index, generation);
    }
    addr
}

fn clone_single_func_module(module: &Module, target: FuncId) -> (Module, Body) {
    let mut funcs = Vec::with_capacity(module.funcs.len());
    let mut target_body = Body::default();
    for (idx, f) in module.funcs.iter().enumerate() {
        let body = if idx == target.index() {
            target_body = f.body.clone().expect("checked body");
            None
        } else {
            f.body.as_ref().map(|_| Body::default())
        };
        funcs.push(nanorust_ir::Function {
            name: f.name.clone(),
            sig: f.sig.clone(),
            linkage: f.linkage,
            visibility: f.visibility,
            target_features: f.target_features,
            inline: f.inline,
            cold: f.cold,
            body,
        });
    }
    let datas = module
        .datas
        .iter()
        .map(|d| nanorust_ir::Data {
            name: d.name.clone(),
            linkage: d.linkage,
            visibility: d.visibility,
            mutable: d.mutable,
            tls: d.tls,
            section: d.section.clone(),
            align: d.align,
            init: d.init.as_ref().map(|_| DataInit::Zeros(0)),
        })
        .collect();
    (
        Module {
            sigs: module.sigs.clone(),
            funcs,
            datas,
        },
        target_body,
    )
}

fn global_background_worker_loop() {
    let mut worker_x86 = X86Compiler::new();
    let worker = loop {
        if let Some(w) = GLOBAL_TIER_WORKER.get() {
            break w;
        }
        std::thread::yield_now();
    };
    loop {
        let (inner_addr, func_index, expected_gen) = {
            let mut gq = worker.queue.lock().expect("global jit worker lock");
            while gq.jobs.is_empty() {
                gq = worker.work_cv.wait(gq).expect("global jit worker condvar");
            }
            let next = gq.jobs.pop_front().expect("non-empty global jobs");
            gq.in_flight_inner = next.0;
            next
        };
        let inner = unsafe { &*(inner_addr as *const EngineInner) };
        let run_job = {
            let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
            if queue.shutdown {
                queue.queued.remove(&func_index);
                false
            } else {
                queue.in_flight = Some(func_index);
                true
            }
        };
        if run_job {
            let func = FuncId::new(func_index);
            let snapshot = {
                let state = inner.state.lock().expect("jit engine lock");
                let current_gen = inner.generations[func_index].load(Ordering::Acquire);
                if current_gen != expected_gen
                    || state.tiers[func_index] == Tier::Optimized
                    || state.module.funcs[func_index].body.is_none()
                {
                    None
                } else {
                    Some(clone_single_func_module(&state.module, func))
                }
            };
            if let Some((mut work_module, mut body)) = snapshot {
                optimize_body(&work_module, func, &mut body);
                work_module.funcs[func_index].body = Some(body);
                if verify_function(&work_module, func).is_ok()
                    && let Ok(compiled) = worker_x86.compile_function(&work_module, func)
                {
                    let mut state = inner.state.lock().expect("jit engine lock");
                    if inner.generations[func_index].load(Ordering::Acquire) == expected_gen
                        && state.tiers[func_index] != Tier::Optimized
                        && let Ok(code_addr) = emit_relocated_slice(&mut state, &inner.stub_addrs, &compiled.code, &compiled.relocs)
                    {
                        unsafe {
                            (*inner.impl_slot_table.add(func_index)).store(code_addr, Ordering::Release);
                            (*inner.slot_table.add(func_index)).store(code_addr, Ordering::Release);
                        }
                        state.tiers[func_index] = Tier::Optimized;
                        state.tiered_up += 1;
                        state.auto_tier_ups += 1;
                    }
                }
            }
            let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
            queue.in_flight = None;
            queue.queued.remove(&func_index);
            inner.done_cv.notify_all();
        }
        let mut gq = worker.queue.lock().expect("global jit worker lock");
        gq.in_flight_inner = 0;
        worker.done_cv.notify_all();
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CompileMode {
    Lazy,
    Patch,
    Optimize,
}

fn compile_and_install(
    state: &mut EngineState,
    inner: &EngineInner,
    func: FuncId,
    mode: CompileMode,
    from_call: bool,
) -> Result<(usize, Tier, Option<u64>), JitError> {
    let index = func.index();
    if index >= state.module.funcs.len() || state.module.funcs[index].body.is_none() {
        return Err(JitError::FunctionHasNoBody { func });
    }
    verify_function(&state.module, func).map_err(JitError::Verify)?;
    let (code_addr, tier) = match mode {
        CompileMode::Lazy | CompileMode::Patch => {
            let mut direct_addr: Option<Result<usize, JitError>> = None;
            let hit = {
                let EngineState {
                    module,
                    arena,
                    scratch_code,
                    scratch_relocs,
                    ..
                } = state;
                nanorust_template::compile_function_borrowed(module, func, |code, relocs| {
                    if relocs.is_empty() {
                        let res = arena.emit_code(code.len(), 16, |dst, _| {
                            dst.copy_from_slice(code);
                            Ok::<(), JitError>(())
                        });
                        direct_addr = Some(res);
                    } else {
                        scratch_code.clear();
                        scratch_code.extend_from_slice(code);
                        scratch_relocs.clear();
                        scratch_relocs.extend_from_slice(relocs);
                    }
                })
                .is_ok()
            };
            if hit {
                state.template_hits += 1;
                if let Some(addr_res) = direct_addr {
                    (addr_res?, Tier::Template)
                } else {
                    let scratch_code = std::mem::take(&mut state.scratch_code);
                    let scratch_relocs = std::mem::take(&mut state.scratch_relocs);
                    let addr_res = emit_relocated_slice(state, &inner.stub_addrs, &scratch_code, &scratch_relocs);
                    state.scratch_code = scratch_code;
                    state.scratch_relocs = scratch_relocs;
                    (addr_res?, Tier::Template)
                }
            } else {
                let code = state
                    .x86
                    .get_or_insert_with(X86Compiler::new)
                    .compile_function(&state.module, func)
                    .map_err(|error| JitError::CompileFailed {
                        symbol: state.module.funcs[index].name.clone(),
                        what: error.what,
                    })?;
                state.full_fallbacks += 1;
                (
                    emit_relocated_slice(state, &inner.stub_addrs, &code.code, &code.relocs)?,
                    Tier::Full,
                )
            }
        }

        CompileMode::Optimize => {
            let mut body = state.module.funcs[index].body.clone().expect("checked body");
            optimize_body(&state.module, func, &mut body);
            let saved = state.module.funcs[index].body.replace(body);
            let verified = verify_function(&state.module, func).map_err(JitError::Verify);
            let compiled = verified.and_then(|()| {
                state
                    .x86
                    .get_or_insert_with(X86Compiler::new)
                    .compile_function(&state.module, func)
                    .map_err(|error| JitError::CompileFailed {
                        symbol: state.module.funcs[index].name.clone(),
                        what: error.what,
                    })
            });
            state.module.funcs[index].body = saved;
            let compiled = compiled?;
            (
                emit_relocated_slice(state, &inner.stub_addrs, &compiled.code, &compiled.relocs)?,
                Tier::Optimized,
            )
        }
    };
    let generation = inner.generations[index].load(Ordering::Acquire);
    let threshold = inner.auto_tier_up_threshold.load(Ordering::Relaxed);
    let mut enqueue_gen = None;
    unsafe {
        (*inner.impl_slot_table.add(index)).store(code_addr, Ordering::Release);
    }
    if mode != CompileMode::Optimize && threshold > 0 && inner.tier_gate_stub_addrs[index] != 0 {
        if from_call && threshold == 1 {
            unsafe {
                (*inner.slot_table.add(index)).store(code_addr, Ordering::Release);
            }
            enqueue_gen = Some(generation);
        } else {
            let remaining = if from_call { threshold - 1 } else { threshold };
            unsafe {
                (*inner.countdown_table.add(index)).store(remaining as i64, Ordering::Release);
                (*inner.slot_table.add(index)).store(inner.tier_gate_stub_addrs[index], Ordering::Release);
            }
        }
    } else {
        unsafe {
            (*inner.slot_table.add(index)).store(code_addr, Ordering::Release);
        }
    }
    state.tiers[index] = tier;
    match mode {
        CompileMode::Lazy => {}
        CompileMode::Patch => state.hot_patches += 1,
        CompileMode::Optimize => state.tiered_up += 1,
    }
    Ok((code_addr, tier, enqueue_gen))
}

fn optimize_body(module: &Module, func: FuncId, body: &mut Body) {
    let noalias = noalias_params(module, func);
    run_function_pass(module, body, Pass::Cfg, &noalias);
    let mut dirty = run_function_pass(module, body, Pass::Fold, &noalias);
    if !body.slots.is_empty() && run_function_pass(module, body, Pass::Sroa, &noalias) {
        dirty |= run_function_pass(module, body, Pass::Fold, &noalias);
    }
    dirty |= run_function_pass(module, body, Pass::Gvn, &noalias);
    dirty |= run_function_pass(module, body, Pass::Dce, &noalias);
    if dirty {
        run_function_pass(module, body, Pass::Cfg, &noalias);
    }
    if body.layout.len() > 1 {
        let mut need_cleanup = run_function_pass(module, body, Pass::Cond, &noalias);
        if run_function_pass(module, body, Pass::Thread, &noalias) {
            for pass in [Pass::Cfg, Pass::Fold, Pass::Gvn, Pass::Dce, Pass::Cfg] {
                run_function_pass(module, body, pass, &noalias);
            }
            need_cleanup = run_function_pass(module, body, Pass::Cond, &noalias);
        }
        let hoisted = run_function_pass(module, body, Pass::Licm, &noalias);
        if hoisted {
            need_cleanup = true;
            if !body.slots.is_empty() {
                run_function_pass(module, body, Pass::Sroa, &noalias);
            }
        }
        if run_function_pass(module, body, Pass::Unroll, &noalias) {
            for pass in [Pass::Fold, Pass::Gvn, Pass::Dce, Pass::Cfg] {
                run_function_pass(module, body, pass, &noalias);
            }
            need_cleanup = run_function_pass(module, body, Pass::Cond, &noalias);
        }
        let has_store = body.insts.iter().any(|inst| matches!(inst, nanorust_ir::InstData::Store { .. }));
        if has_store {
            need_cleanup |= run_function_pass(module, body, Pass::Fill, &noalias);
        }
        if need_cleanup {
            for pass in [Pass::Fold, Pass::Gvn, Pass::Dce, Pass::Cfg] {
                run_function_pass(module, body, pass, &noalias);
            }
        }
    }
    run_function_pass(module, body, Pass::Compact, &noalias);
}

fn emit_relocated_slice(state: &mut EngineState, stub_addrs: &[usize], code: &[u8], relocs: &[CodeReloc]) -> Result<usize, JitError> {
    let mut resolved = [0usize; 32];
    let mut resolved_extra: Vec<usize> = Vec::new();
    let use_stack = relocs.len() <= resolved.len();
    if !use_stack {
        resolved_extra.reserve(relocs.len());
    }
    for (idx, reloc) in relocs.iter().enumerate() {
        let target_addr = resolve_code_reloc_target(state, stub_addrs, reloc)?;
        if use_stack {
            resolved[idx] = target_addr;
        } else {
            resolved_extra.push(target_addr);
        }
    }
    let targets: &[usize] = if use_stack { &resolved[..relocs.len()] } else { &resolved_extra };
    state.arena.emit_code(code.len(), 16, |slice, code_base| {
        slice.copy_from_slice(code);
        for (reloc, &target_addr) in relocs.iter().zip(targets.iter()) {
            patch_code_reloc(slice, code_base, reloc, target_addr)?;
        }
        Ok(())
    })
}

fn resolve_code_reloc_target(state: &mut EngineState, stub_addrs: &[usize], reloc: &CodeReloc) -> Result<usize, JitError> {
    let target_addr = match reloc.kind {
        RelocKind::Pc32 | RelocKind::Plt32 => match reloc.target {
            RelocTarget::Symbol(SymbolRef::Func(f)) => {
                if stub_addrs[f.index()] != 0 {
                    stub_addrs[f.index()]
                } else {
                    let addr = resolve_external(&state.custom_symbols, &state.module.funcs[f.index()].name)?;
                    let (_, plt) = alloc_got_plt(state, GotKeyRef::Func(f), addr)?;
                    plt
                }
            }
            RelocTarget::Symbol(SymbolRef::Data(d)) => {
                if state.data_addrs[d.index()] != 0 {
                    state.data_addrs[d.index()]
                } else {
                    resolve_external(&state.custom_symbols, &state.module.datas[d.index()].name)?
                }
            }
            RelocTarget::Extern(name) => {
                let addr = resolve_external(&state.custom_symbols, name)?;
                let (_, plt) = alloc_got_plt(state, GotKeyRef::Extern(name), addr)?;
                plt
            }
        },
        RelocKind::GotPcRel | RelocKind::GotPcRelX | RelocKind::RexGotPcRelX => match reloc.target {
            RelocTarget::Symbol(SymbolRef::Func(f)) => {
                let addr = if stub_addrs[f.index()] != 0 {
                    stub_addrs[f.index()]
                } else {
                    resolve_external(&state.custom_symbols, &state.module.funcs[f.index()].name)?
                };
                let (got, _) = alloc_got_plt(state, GotKeyRef::Func(f), addr)?;
                got
            }
            RelocTarget::Symbol(SymbolRef::Data(d)) => {
                let addr = if state.data_addrs[d.index()] != 0 {
                    state.data_addrs[d.index()]
                } else {
                    resolve_external(&state.custom_symbols, &state.module.datas[d.index()].name)?
                };
                let (got, _) = alloc_got_plt(state, GotKeyRef::Data(d), addr)?;
                got
            }
            RelocTarget::Extern(name) => {
                let addr = resolve_external(&state.custom_symbols, name)?;
                let (got, _) = alloc_got_plt(state, GotKeyRef::Extern(name), addr)?;
                got
            }
        },
        RelocKind::TlsGd => match reloc.target {
            RelocTarget::Symbol(SymbolRef::Data(d)) => {
                let addr = state.tls_desc_addrs[d.index()];
                if addr == 0 {
                    return Err(JitError::InvalidReloc {
                        offset: reloc.offset,
                        what: format!("missing TLS descriptor for d{}", d.index()),
                    });
                }
                addr
            }
            _ => {
                return Err(JitError::InvalidReloc {
                    offset: reloc.offset,
                    what: "TlsGd target is not a data symbol".to_string(),
                });
            }
        },
    };
    Ok(target_addr)
}

fn patch_code_reloc(code: &mut [u8], code_base: usize, reloc: &CodeReloc, target_addr: usize) -> Result<(), JitError> {
    let off = reloc.offset as usize;
    if off + 4 > code.len() {
        return Err(JitError::InvalidReloc {
            offset: reloc.offset,
            what: "relocation past end of function code".to_string(),
        });
    }
    let place = code_base + off;
    let delta = (target_addr as i64).wrapping_add(reloc.addend) - (place as i64);
    let disp = i32::try_from(delta).map_err(|_| JitError::RelocOutOfRange {
        offset: reloc.offset,
        delta,
    })?;
    code[off..off + 4].copy_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn resolve_external(custom_symbols: &BTreeMap<String, usize>, name: &str) -> Result<usize, JitError> {
    if let Some(&addr) = custom_symbols.get(name) {
        return Ok(addr);
    }
    if let Some(addr) = builtin_symbol(name) {
        return Ok(addr);
    }
    if let Some(addr) = dlsym_default(name) {
        return Ok(addr);
    }
    Err(JitError::UnresolvedSymbol { name: name.to_string() })
}

fn alloc_got_plt(state: &mut EngineState, key: GotKeyRef<'_>, target_addr: usize) -> Result<(usize, usize), JitError> {
    let hit = match key {
        GotKeyRef::Func(f) => state.got_funcs.get(f.index() as u64).copied(),
        GotKeyRef::Data(d) => state.got_datas.get(d.index() as u64).copied(),
        GotKeyRef::Extern(name) => state.got_externs.get(name).copied(),
    };
    if let Some(entry) = hit {
        return Ok(entry);
    }
    let need_chunk = state.got_chunks.last().is_none_or(|chunk| chunk.used >= chunk.cap);
    if need_chunk {
        let got_bytes = GOT_PLT_CHUNK_ENTRIES * std::mem::size_of::<usize>();
        let plt_bytes = GOT_PLT_CHUNK_ENTRIES * PLT_STUB_BYTES;
        let got_ptr = state.arena.alloc_rw_bump(got_bytes, 8)?;
        let got_base = got_ptr as *mut usize;
        let plt_base: usize = state.arena.emit_code(plt_bytes, 16, |plt_slice, base| {
            for idx in 0..GOT_PLT_CHUNK_ENTRIES {
                let slot_addr = unsafe { got_base.add(idx) } as usize;
                let stub_addr = base + idx * PLT_STUB_BYTES;
                write_plt_stub(
                    &mut plt_slice[idx * PLT_STUB_BYTES..(idx + 1) * PLT_STUB_BYTES],
                    stub_addr,
                    slot_addr,
                );
            }
            Ok::<(), JitError>(())
        })?;
        state.got_chunks.push(GotPltChunk {
            got_base,
            plt_base,
            used: 0,
            cap: GOT_PLT_CHUNK_ENTRIES,
        });
    }
    let chunk = state.got_chunks.last_mut().expect("chunk exists");
    let idx = chunk.used;
    chunk.used += 1;
    let slot_ptr = unsafe { chunk.got_base.add(idx) };
    unsafe {
        slot_ptr.write(target_addr);
    }
    let entry = (slot_ptr as usize, chunk.plt_base + idx * PLT_STUB_BYTES);
    match key {
        GotKeyRef::Func(f) => {
            state.got_funcs.insert(f.index() as u64, entry);
        }
        GotKeyRef::Data(d) => {
            state.got_datas.insert(d.index() as u64, entry);
        }
        GotKeyRef::Extern(name) => {
            state.got_externs.insert(name, entry);
        }
    }
    Ok(entry)
}

fn materialize_datas(
    module: &Module,
    arena: &mut Arena,
    stub_addrs: &[usize],
    custom_symbols: &BTreeMap<String, usize>,
    engine_id: u64,
) -> Result<(Vec<usize>, Vec<usize>), JitError> {
    let count = module.datas.len();
    let mut data_addrs = vec![0usize; count];
    let mut tls_desc_addrs = vec![0usize; count];
    let mut ro_offsets: Vec<(usize, usize, usize)> = Vec::new();
    let mut rw_offsets: Vec<(usize, usize, usize)> = Vec::new();
    let mut tls_init_offsets: Vec<(usize, usize, usize)> = Vec::new();
    let mut ro_cursor = 0usize;
    let mut rw_cursor = 0usize;
    for (idx, data) in module.datas.iter().enumerate() {
        let Some(init) = &data.init else {
            continue;
        };
        let align = (data.align.max(1) as usize).next_power_of_two();
        let size = (init.size() as usize).max(1);
        if data.tls {
            ro_cursor = ro_cursor.next_multiple_of(align);
            tls_init_offsets.push((idx, ro_cursor, init.size() as usize));
            ro_cursor += size;
        } else if data.mutable {
            rw_cursor = rw_cursor.next_multiple_of(align);
            rw_offsets.push((idx, rw_cursor, init.size() as usize));
            rw_cursor += size;
        } else {
            ro_cursor = ro_cursor.next_multiple_of(align);
            ro_offsets.push((idx, ro_cursor, init.size() as usize));
            ro_cursor += size;
        }
    }
    let mut tls_desc_offsets: Vec<(usize, usize)> = Vec::new();
    if !tls_init_offsets.is_empty() {
        let desc_align = std::mem::align_of::<TlsDesc>();
        let desc_size = std::mem::size_of::<TlsDesc>();
        for &(idx, _, _) in &tls_init_offsets {
            ro_cursor = ro_cursor.next_multiple_of(desc_align);
            tls_desc_offsets.push((idx, ro_cursor));
            ro_cursor += desc_size;
        }
    }
    let ro_alloc = if ro_cursor > 0 { Some(arena.alloc_rw(ro_cursor)?) } else { None };
    let rw_alloc = if rw_cursor > 0 { Some(arena.alloc_rw(rw_cursor)?) } else { None };
    let ro_base = ro_alloc.map_or(0, |(ptr, _)| ptr as usize);
    let rw_base = rw_alloc.map_or(0, |(ptr, _)| ptr as usize);
    for &(idx, off, _) in &ro_offsets {
        data_addrs[idx] = ro_base + off;
    }
    for &(idx, off, _) in &rw_offsets {
        data_addrs[idx] = rw_base + off;
    }
    for &(idx, off) in &tls_desc_offsets {
        tls_desc_addrs[idx] = ro_base + off;
    }
    let copy_and_reloc = |base: usize, idx: usize, off: usize| -> Result<(), JitError> {
        let Some(init) = &module.datas[idx].init else {
            return Ok(());
        };
        if let DataInit::Bytes { bytes, relocs } = init {
            let dst = (base + off) as *mut u8;
            if !bytes.is_empty() {
                unsafe {
                    std::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
                }
            }
            for reloc in relocs {
                let rel_off = reloc.offset as usize;
                if rel_off + 8 > bytes.len() {
                    return Err(JitError::InvalidReloc {
                        offset: reloc.offset,
                        what: "data relocation past end of data bytes".to_string(),
                    });
                }
                let target_addr = match reloc.target {
                    SymbolRef::Func(f) => {
                        if stub_addrs[f.index()] != 0 {
                            stub_addrs[f.index()]
                        } else {
                            resolve_external(custom_symbols, &module.funcs[f.index()].name)?
                        }
                    }
                    SymbolRef::Data(d) => {
                        if data_addrs[d.index()] != 0 {
                            data_addrs[d.index()]
                        } else {
                            resolve_external(custom_symbols, &module.datas[d.index()].name)?
                        }
                    }
                };
                let value = (target_addr as i64).wrapping_add(reloc.addend) as u64;
                unsafe {
                    std::ptr::copy_nonoverlapping(value.to_le_bytes().as_ptr(), dst.add(rel_off), 8);
                }
            }
        }
        Ok(())
    };
    for &(idx, off, _) in &ro_offsets {
        copy_and_reloc(ro_base, idx, off)?;
    }
    for &(idx, off, _) in &rw_offsets {
        copy_and_reloc(rw_base, idx, off)?;
    }
    for (&(idx, init_off, init_len), &(_, desc_off)) in tls_init_offsets.iter().zip(&tls_desc_offsets) {
        copy_and_reloc(ro_base, idx, init_off)?;
        let desc = TlsDesc {
            engine_id,
            data_id: idx as u32,
            init_len: init_len as u32,
            init_ptr: (ro_base + init_off) as *const u8,
        };
        unsafe {
            ((ro_base + desc_off) as *mut TlsDesc).write(desc);
        }
    }
    if let Some((ptr, aligned)) = ro_alloc {
        arena.seal_ro(ptr, aligned)?;
    }
    Ok((data_addrs, tls_desc_addrs))
}

pub(crate) fn check_call_signature(sig: &Signature) -> Result<(), JitError> {
    if !matches!(sig.call_conv, CallConv::C | CallConv::PreserveMost) || sig.variadic.is_some() {
        return Err(JitError::UnsupportedSignature {
            what: "variadic or non-C calling convention".to_string(),
        });
    }
    for param in &sig.params {
        if matches!(param.kind, ParamKind::ByVal { .. }) || (param.kind == ParamKind::Vector && param.ty != Type::V128) {
            return Err(JitError::UnsupportedSignature {
                what: "byval or vector ABI parameter".to_string(),
            });
        }
    }
    let (mut r_ints, mut r_floats) = (0usize, 0usize);
    for ret in &sig.returns {
        if matches!(ret.kind, ParamKind::ByVal { .. }) || (ret.kind == ParamKind::Vector && ret.ty != Type::V128) {
            return Err(JitError::UnsupportedSignature {
                what: "byval or vector ABI return".to_string(),
            });
        }
        match ret.ty {
            Type::F32 | Type::F64 | Type::V128 => r_floats += 1,
            Type::I128 => {
                if r_ints != 0 {
                    return Err(JitError::UnsupportedSignature {
                        what: "i128 return after integer return".to_string(),
                    });
                }
                r_ints = 2;
            }
            _ => r_ints += 1,
        }
        if r_ints > RETURNS_MAX || r_floats > RETURNS_MAX {
            return Err(JitError::UnsupportedSignature {
                what: "more return values than System V registers".to_string(),
            });
        }
    }
    Ok(())
}

pub(crate) fn pack_call_frame(sig: &Signature, args: &[u128], frame: &mut CallFrame) -> Vec<u64> {
    let mut stack: Vec<u64> = Vec::new();
    let (mut ints, mut floats) = (0usize, 0usize);
    for (&arg, param) in args.iter().zip(&sig.params) {
        match param.ty {
            Type::F32 | Type::F64 => {
                let bits = arg & param.ty.mask();
                if floats < FLOAT_ARG_REGS {
                    frame.xmms[floats] = bits;
                    floats += 1;
                } else {
                    stack.push(bits as u64);
                }
            }
            Type::V128 => {
                if floats < FLOAT_ARG_REGS {
                    frame.xmms[floats] = arg;
                    floats += 1;
                } else {
                    if !stack.len().is_multiple_of(2) {
                        stack.push(0);
                    }
                    stack.push(arg as u64);
                    stack.push((arg >> 64) as u64);
                }
            }
            Type::I128 => {
                if ints + 2 <= INT_ARG_REGS {
                    frame.gprs[ints] = arg as u64;
                    frame.gprs[ints + 1] = (arg >> 64) as u64;
                    ints += 2;
                } else {
                    if !stack.len().is_multiple_of(2) {
                        stack.push(0);
                    }
                    stack.push(arg as u64);
                    stack.push((arg >> 64) as u64);
                }
            }
            _ => {
                let word = match param.kind {
                    ParamKind::Sext => param.ty.sign_extend(arg) as i64 as u64,
                    _ => (arg & param.ty.mask()) as u64,
                };
                if ints < INT_ARG_REGS {
                    frame.gprs[ints] = word;
                    ints += 1;
                } else {
                    stack.push(word);
                }
            }
        }
    }
    if !stack.len().is_multiple_of(2) {
        stack.push(0);
    }
    stack
}

pub(crate) fn unpack_call_frame(sig: &Signature, frame: &CallFrame) -> Vec<u128> {
    let mut tys = [Type::I64; 4];
    for (slot, ret) in sig.returns.iter().enumerate() {
        tys[slot] = ret.ty;
    }
    unpack_call_frame_types(&tys[..sig.returns.len()], frame)
}

fn unpack_call_frame_types(return_tys: &[Type], frame: &CallFrame) -> Vec<u128> {
    let mut results = Vec::with_capacity(return_tys.len());
    let (mut r_ints, mut r_floats) = (0usize, 0usize);
    for &ty in return_tys {
        let value = match ty {
            Type::F32 | Type::F64 => {
                let bits = frame.ret_xmms[r_floats] & ty.mask();
                r_floats += 1;
                bits
            }
            Type::V128 => {
                let bits = frame.ret_xmms[r_floats];
                r_floats += 1;
                bits
            }
            Type::I128 => {
                r_ints = 2;
                u128::from(frame.ret_gprs[0]) | (u128::from(frame.ret_gprs[1]) << 64)
            }
            _ => {
                let bits = u128::from(frame.ret_gprs[r_ints]) & ty.mask();
                r_ints += 1;
                bits
            }
        };
        results.push(value);
    }
    results
}

pub fn load_ir_bytes(bytes: &[u8]) -> Result<Module, JitError> {
    if bytes.starts_with(IR_BINARY_MAGIC) {
        decode_module(bytes).map_err(|err| JitError::IrLoadFailed { reason: err.to_string() })
    } else {
        let text = std::str::from_utf8(bytes).map_err(|err| JitError::IrLoadFailed { reason: err.to_string() })?;
        parse_module(text).map_err(|err| JitError::IrLoadFailed { reason: err.to_string() })
    }
}

impl Engine {
    pub fn new(module: Module) -> Result<Engine, JitError> {
        Engine::with_config(module, BTreeMap::new(), JitConfig::default())
    }

    pub fn with_symbols(module: Module, symbols: BTreeMap<String, usize>) -> Result<Engine, JitError> {
        Engine::with_config(module, symbols, JitConfig::default())
    }

    pub fn with_capacity(module: Module, custom_symbols: BTreeMap<String, usize>, arena_bytes: usize) -> Result<Engine, JitError> {
        Engine::with_config(
            module,
            custom_symbols,
            JitConfig {
                arena_bytes,
                ..JitConfig::default()
            },
        )
    }

    pub fn from_ir_bytes(bytes: &[u8]) -> Result<Engine, JitError> {
        let module = load_ir_bytes(bytes)?;
        Engine::new(module)
    }

    pub fn from_ir_bytes_with_config(bytes: &[u8], config: JitConfig) -> Result<Engine, JitError> {
        let module = load_ir_bytes(bytes)?;
        Engine::with_config(module, BTreeMap::new(), config)
    }

    pub fn from_ir_file(path: &Path) -> Result<Engine, JitError> {
        let bytes = std::fs::read(path).map_err(|err| JitError::IrLoadFailed {
            reason: format!("read {}: {err}", path.display()),
        })?;
        Engine::from_ir_bytes(&bytes)
    }

    pub fn from_ir_file_with_config(path: &Path, config: JitConfig) -> Result<Engine, JitError> {
        let bytes = std::fs::read(path).map_err(|err| JitError::IrLoadFailed {
            reason: format!("read {}: {err}", path.display()),
        })?;
        Engine::from_ir_bytes_with_config(&bytes, config)
    }

    pub fn with_config(module: Module, custom_symbols: BTreeMap<String, usize>, config: JitConfig) -> Result<Engine, JitError> {
        verify_decls(&module).map_err(JitError::Verify)?;
        let engine_id = NEXT_ENGINE_ID.fetch_add(1, Ordering::Relaxed);
        let funcs_len = module.funcs.len();
        let mut arena = Arena::reserve(config.arena_bytes)?;
        let tables_count = funcs_len.max(1);
        let slot_bytes = tables_count * std::mem::size_of::<AtomicUsize>();
        let impl_slot_off = slot_bytes.next_multiple_of(8);
        let heat_off = (impl_slot_off + slot_bytes).next_multiple_of(8);
        let heat_bytes = tables_count * std::mem::size_of::<AtomicU64>();
        let countdown_off = (heat_off + heat_bytes).next_multiple_of(8);
        let countdown_bytes = tables_count * std::mem::size_of::<AtomicI64>();
        let (tables_ptr, _) = arena.alloc_rw(countdown_off + countdown_bytes)?;
        let slot_table = tables_ptr as *mut AtomicUsize;
        let impl_slot_table = unsafe { tables_ptr.add(impl_slot_off) } as *mut AtomicUsize;
        let heat_table = unsafe { tables_ptr.add(heat_off) } as *mut AtomicU64;
        let countdown_table = unsafe { tables_ptr.add(countdown_off) } as *mut AtomicI64;

        let stub_count = funcs_len.max(1);
        let invoke_code = cached_invoke_trampoline();
        let error_code: [u8; 5] = [0x31, 0xc0, 0x31, 0xd2, 0xc3];
        let error_off = invoke_code.len().next_multiple_of(16);
        let entry_off = (error_off + error_code.len()).next_multiple_of(16);
        let entry_bytes = stub_count * ENTRY_STUB_BYTES;
        let common_stub_reserve = 256usize;
        let lazy_off = (entry_off + entry_bytes).next_multiple_of(16);
        let lazy_region_bytes = common_stub_reserve + stub_count * LAZY_STUB_BYTES;
        let gate_off = (lazy_off + lazy_region_bytes).next_multiple_of(16);
        let gate_region_reserve = common_stub_reserve + stub_count * TIER_GATE_STUB_BYTES;
        let stubs_total = gate_off + gate_region_reserve;
        let stubs_res = arena.reserve_code(stubs_total, 16)?;
        let stubs_ptr = stubs_res.rw_ptr;
        let stubs_base = stubs_res.rx_addr;
        let entry_base = stubs_base + entry_off;
        let lazy_base = stubs_base + lazy_off;
        let gate_base = stubs_base + gate_off;
        let mut stub_addrs = vec![0usize; funcs_len];
        let mut tier_gate_stub_addrs = vec![0usize; funcs_len];
        for (idx, func) in module.funcs.iter().enumerate() {
            if func.body.is_some() {
                stub_addrs[idx] = entry_base + idx * ENTRY_STUB_BYTES;
                tier_gate_stub_addrs[idx] = gate_base + common_stub_reserve + idx * TIER_GATE_STUB_BYTES;
            }
        }
        let invoke_fn: extern "C" fn(*mut CallFrame) = unsafe { std::mem::transmute(stubs_base) };
        let error_stub = stubs_base + error_off;
        let (data_addrs, tls_desc_addrs) = materialize_datas(&module, &mut arena, &stub_addrs, &custom_symbols, engine_id)?;
        let generations = (0..funcs_len).map(|_| AtomicU64::new(0)).collect();
        let threshold = config.auto_tier_up_threshold.unwrap_or(0);
        let inner = Box::into_raw(Box::new(EngineInner {
            id: engine_id,
            stub_addrs,
            tier_gate_stub_addrs,
            slot_table,
            impl_slot_table,
            heat_table,
            countdown_table,
            generations,
            auto_tier_up_threshold: AtomicU64::new(threshold),
            funcs_len,
            invoke_fn,
            error_stub,
            state: Mutex::new(EngineState {
                module,
                arena,
                x86: None,
                scratch_code: Vec::with_capacity(4096),
                scratch_relocs: Vec::with_capacity(64),
                custom_symbols,
                tiers: vec![Tier::Uncompiled; funcs_len],
                data_addrs,
                tls_desc_addrs,
                got_chunks: Vec::new(),
                got_funcs: crate::table::IntMap::new(),
                got_datas: crate::table::IntMap::new(),
                got_externs: crate::table::OwnedSymTable::with_capacity(16, 256),
                template_hits: 0,
                full_fallbacks: 0,
                tiered_up: 0,
                auto_tier_ups: 0,
                hot_patches: 0,
            }),
            worker_queue: Mutex::new(WorkerQueue {
                queued: BTreeSet::new(),
                in_flight: None,
                shutdown: false,
            }),
            done_cv: Condvar::new(),
        }));
        let engine = Engine { inner };
        {
            let inner_ref = unsafe { &*engine.inner };
            let state = inner_ref.state.lock().expect("jit engine lock");
            let common_len = common_lazy_trampoline_len();
            assert!(common_len <= common_stub_reserve, "lazy trampoline fits reserve");
            let stubs_slice = unsafe { std::slice::from_raw_parts_mut(stubs_ptr, stubs_total) };
            stubs_slice[..invoke_code.len()].copy_from_slice(invoke_code);
            stubs_slice[error_off..error_off + error_code.len()].copy_from_slice(&error_code);
            write_common_lazy_trampoline(
                &mut stubs_slice[lazy_off..lazy_off + common_len],
                engine.inner as usize,
                jit_resolve as *const () as usize,
            );
            write_common_lazy_trampoline(
                &mut stubs_slice[gate_off..gate_off + common_len],
                engine.inner as usize,
                jit_enqueue_tier_up as *const () as usize,
            );
            for idx in 0..funcs_len {
                if inner_ref.stub_addrs[idx] == 0 {
                    continue;
                }
                let local_lazy_off = common_stub_reserve + idx * LAZY_STUB_BYTES;
                let lazy_addr = lazy_base + local_lazy_off;
                write_lazy_stub(
                    &mut stubs_slice[lazy_off + local_lazy_off..lazy_off + local_lazy_off + LAZY_STUB_BYTES],
                    lazy_addr,
                    idx as u32,
                    lazy_base,
                );
                let slot_addr = unsafe { slot_table.add(idx) } as usize;
                let impl_slot_addr = unsafe { impl_slot_table.add(idx) } as usize;
                let heat_addr = unsafe { heat_table.add(idx) } as usize;
                let countdown_addr = unsafe { countdown_table.add(idx) } as usize;
                unsafe {
                    (*slot_table.add(idx)).store(lazy_addr, Ordering::Relaxed);
                    (*impl_slot_table.add(idx)).store(0, Ordering::Relaxed);
                    (*heat_table.add(idx)).store(0, Ordering::Relaxed);
                    (*countdown_table.add(idx)).store(0, Ordering::Relaxed);
                }
                write_entry_stub(
                    &mut stubs_slice[entry_off + idx * ENTRY_STUB_BYTES..entry_off + (idx + 1) * ENTRY_STUB_BYTES],
                    inner_ref.stub_addrs[idx],
                    heat_addr,
                    slot_addr,
                );
                let local_gate_off = common_stub_reserve + idx * TIER_GATE_STUB_BYTES;
                write_tier_gate_stub(
                    &mut stubs_slice[gate_off + local_gate_off..gate_off + local_gate_off + TIER_GATE_STUB_BYTES],
                    inner_ref.tier_gate_stub_addrs[idx],
                    countdown_addr,
                    impl_slot_addr,
                    gate_base,
                    idx as u32,
                );
            }
            state.arena.commit_code(stubs_res)?;
        }
        if config.auto_tier_up_threshold.is_some_and(|v| v > 0) {
            let _ = global_tier_worker();
        }
        Ok(engine)
    }

    pub fn set_tier_up_threshold(&self, threshold: Option<u64>) {
        let inner = unsafe { &*self.inner };
        if threshold.is_some_and(|v| v > 0) {
            let _ = global_tier_worker();
        }
        inner.auto_tier_up_threshold.store(threshold.unwrap_or(0), Ordering::Relaxed);
    }

    pub fn tier_up_threshold(&self) -> Option<u64> {
        let inner = unsafe { &*self.inner };
        let v = inner.auto_tier_up_threshold.load(Ordering::Relaxed);
        (v > 0).then_some(v)
    }

    pub fn pending_tier_ups(&self) -> usize {
        let inner = unsafe { &*self.inner };
        let queue = inner.worker_queue.lock().expect("jit worker queue lock");
        queue.queued.len() + usize::from(queue.in_flight.is_some())
    }

    pub fn wait_for_tier_up(&self, func: FuncId) {
        let inner = unsafe { &*self.inner };
        let target = func.index();
        let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
        while queue.queued.contains(&target) || queue.in_flight == Some(target) {
            queue = inner.done_cv.wait(queue).expect("jit done condvar");
        }
    }

    pub fn wait_for_all_tier_ups(&self) {
        let inner = unsafe { &*self.inner };
        let mut queue = inner.worker_queue.lock().expect("jit worker queue lock");
        while !queue.queued.is_empty() || queue.in_flight.is_some() {
            queue = inner.done_cv.wait(queue).expect("jit done condvar");
        }
    }

    pub fn func_id(&self, name: &str) -> Option<FuncId> {
        let inner = unsafe { &*self.inner };
        let state = inner.state.lock().expect("jit engine lock");
        state.module.func_by_name(name)
    }

    pub fn entry_ptr(&self, func: FuncId) -> Result<*const u8, JitError> {
        let inner = unsafe { &*self.inner };
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        Ok(inner.stub_addrs[idx] as *const u8)
    }

    pub fn data_ptr(&self, data: DataId) -> Option<*const u8> {
        let inner = unsafe { &*self.inner };
        let state = inner.state.lock().expect("jit engine lock");
        let addr = *state.data_addrs.get(data.index())?;
        if addr == 0 { None } else { Some(addr as *const u8) }
    }

    pub fn call_by_name(&self, name: &str, args: &[u128]) -> Result<Vec<u128>, JitError> {
        let func = self
            .func_id(name)
            .ok_or_else(|| JitError::MissingFunction { name: name.to_string() })?;
        self.call(func, args)
    }

    pub fn call(&self, func: FuncId, args: &[u128]) -> Result<Vec<u128>, JitError> {
        let inner = unsafe { &*self.inner };
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        LAST_JIT_ERROR.with(|slot| *slot.borrow_mut() = None);
        let mut frame = CallFrame {
            target: inner.stub_addrs[idx],
            gprs: [0; 6],
            xmms: [0; 8],
            stack_ptr: std::ptr::null(),
            stack_words: 0,
            ret_gprs: [0; 2],
            ret_xmms: [0; 2],
        };
        let mut ret_tys = [Type::I64; 4];
        let ret_len;
        let stack = {
            let state = inner.state.lock().expect("jit engine lock");
            let sig = &state.module.funcs[idx].sig;
            check_call_signature(sig)?;
            if args.len() != sig.params.len() {
                return Err(JitError::ArgCountMismatch {
                    expected: sig.params.len(),
                    got: args.len(),
                });
            }
            ret_len = sig.returns.len();
            for (slot, ret) in sig.returns.iter().enumerate() {
                ret_tys[slot] = ret.ty;
            }
            pack_call_frame(sig, args, &mut frame)
        };
        if !stack.is_empty() {
            frame.stack_ptr = stack.as_ptr();
            frame.stack_words = stack.len();
        }
        (inner.invoke_fn)(&mut frame);
        if let Some(error) = LAST_JIT_ERROR.with(|slot| slot.borrow_mut().take()) {
            return Err(error);
        }
        Ok(unpack_call_frame_types(&ret_tys[..ret_len], &frame))
    }

    pub fn compile_now(&self, func: FuncId) -> Result<Tier, JitError> {
        let inner = unsafe { &*self.inner };
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        let (tier, enqueue_gen) = {
            let mut state = inner.state.lock().expect("jit engine lock");
            if state.tiers[idx] != Tier::Uncompiled {
                return Ok(state.tiers[idx]);
            }
            let (_, tier, enqueue_gen) = compile_and_install(&mut state, inner, func, CompileMode::Lazy, false)?;
            (tier, enqueue_gen)
        };
        if let Some(generation) = enqueue_gen {
            enqueue_background_job(inner, idx, generation);
        }
        Ok(tier)
    }

    pub fn patch_function(&self, func: FuncId, new_body: Body) -> Result<Tier, JitError> {
        let inner = unsafe { &*self.inner };
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        let (tier, enqueue_gen) = {
            let mut state = inner.state.lock().expect("jit engine lock");
            inner.generations[idx].fetch_add(1, Ordering::AcqRel);
            let old_body = state.module.funcs[idx].body.replace(new_body);
            match compile_and_install(&mut state, inner, func, CompileMode::Patch, false) {
                Ok((_, tier, enqueue_gen)) => (tier, enqueue_gen),
                Err(error) => {
                    state.module.funcs[idx].body = old_body;
                    return Err(error);
                }
            }
        };
        if let Some(generation) = enqueue_gen {
            enqueue_background_job(inner, idx, generation);
        }
        Ok(tier)
    }

    pub fn tier_up(&self, func: FuncId) -> Result<(), JitError> {
        let inner = unsafe { &*self.inner };
        let mut state = inner.state.lock().expect("jit engine lock");
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        let _ = compile_and_install(&mut state, inner, func, CompileMode::Optimize, false)?;
        Ok(())
    }

    pub fn tier_up_hot(&self, threshold: u64) -> Result<Vec<FuncId>, JitError> {
        let inner = unsafe { &*self.inner };
        let mut state = inner.state.lock().expect("jit engine lock");
        let mut promoted = Vec::new();
        for idx in 0..inner.funcs_len {
            if inner.stub_addrs[idx] == 0 || state.tiers[idx] == Tier::Optimized {
                continue;
            }
            let calls = unsafe { (*inner.heat_table.add(idx)).load(Ordering::Relaxed) };
            if calls >= threshold {
                let func = FuncId::new(idx);
                let _ = compile_and_install(&mut state, inner, func, CompileMode::Optimize, false)?;
                promoted.push(func);
            }
        }
        Ok(promoted)
    }

    pub fn call_count(&self, func: FuncId) -> u64 {
        let inner = unsafe { &*self.inner };
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return 0;
        }
        unsafe { (*inner.heat_table.add(idx)).load(Ordering::Relaxed) }
    }

    pub fn tier(&self, func: FuncId) -> Tier {
        let inner = unsafe { &*self.inner };
        let state = inner.state.lock().expect("jit engine lock");
        state.tiers.get(func.index()).copied().unwrap_or(Tier::Uncompiled)
    }

    pub fn stats(&self) -> Stats {
        let inner = unsafe { &*self.inner };
        let state = inner.state.lock().expect("jit engine lock");
        let defined_functions = inner.stub_addrs.iter().filter(|&&addr| addr != 0).count();
        let compiled_functions = state.tiers.iter().filter(|&&tier| tier != Tier::Uncompiled).count();
        let mut total_calls = 0u64;
        for idx in 0..inner.funcs_len {
            if inner.stub_addrs[idx] != 0 {
                total_calls += unsafe { (*inner.heat_table.add(idx)).load(Ordering::Relaxed) };
            }
        }
        Stats {
            defined_functions,
            compiled_functions,
            template_hits: state.template_hits,
            full_fallbacks: state.full_fallbacks,
            tiered_up: state.tiered_up,
            auto_tier_ups: state.auto_tier_ups,
            hot_patches: state.hot_patches,
            arena_used_bytes: state.arena.used_bytes(),
            arena_capacity_bytes: state.arena.capacity_bytes(),
            total_calls,
        }
    }
}
