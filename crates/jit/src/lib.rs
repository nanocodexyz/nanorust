mod mem;
mod runtime;
mod trampoline;

use mem::Arena;
use nanorust_ir::{
    Body, CallConv, DataId, DataInit, FuncId, Module, ParamKind, Signature, SymbolRef, Type, VerifyError, verify_decls, verify_function,
};
use nanorust_opt::{Pass, noalias_params, run_function_pass};
use nanorust_x86_64::{CodeReloc, CompiledCode, Compiler as X86Compiler, RelocKind, RelocTarget};
use runtime::{TlsDesc, builtin_symbol, cleanup_tls_for_engine, dlsym_default};
use std::collections::BTreeMap;
use std::fmt;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use trampoline::{
    CallFrame, ENTRY_STUB_BYTES, LAZY_STUB_BYTES, PLT_STUB_BYTES, build_common_lazy_trampoline, build_invoke_trampoline, write_entry_stub,
    write_lazy_stub, write_plt_stub,
};

pub use mem::ARENA_BYTES_DEFAULT;

const GOT_PLT_CHUNK_ENTRIES: usize = 512;
const INT_ARG_REGS: usize = 6;
const FLOAT_ARG_REGS: usize = 8;
const RETURNS_MAX: usize = 2;

static NEXT_ENGINE_ID: AtomicU64 = AtomicU64::new(1);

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
        }
    }
}

impl std::error::Error for JitError {}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum GotKey {
    Func(FuncId),
    Data(DataId),
    Extern(String),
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
    x86: X86Compiler,
    custom_symbols: BTreeMap<String, usize>,
    tiers: Vec<Tier>,
    data_addrs: Vec<usize>,
    tls_desc_addrs: Vec<usize>,
    got_chunks: Vec<GotPltChunk>,
    got_cache: BTreeMap<GotKey, (usize, usize)>,
    template_hits: usize,
    full_fallbacks: usize,
    tiered_up: usize,
    hot_patches: usize,
    last_error: Option<JitError>,
}

struct EngineInner {
    id: u64,
    stub_addrs: Vec<usize>,
    slot_table: *mut AtomicUsize,
    heat_table: *mut AtomicU64,
    funcs_len: usize,
    invoke_fn: extern "C" fn(*mut CallFrame),
    error_stub: usize,
    state: Mutex<EngineState>,
}

unsafe impl Send for EngineInner {}

pub struct Engine {
    inner: *mut EngineInner,
}

unsafe impl Send for Engine {}

impl Drop for Engine {
    fn drop(&mut self) {
        if !self.inner.is_null() {
            let boxed = unsafe { Box::from_raw(self.inner) };
            cleanup_tls_for_engine(boxed.id);
            drop(boxed);
            self.inner = std::ptr::null_mut();
        }
    }
}

extern "C" fn jit_resolve(engine_ptr: *mut EngineInner, func_index: usize) -> usize {
    let inner = unsafe { &*engine_ptr };
    let func = FuncId::new(func_index);
    let mut state = inner.state.lock().expect("jit engine lock");
    let current = unsafe { (*inner.slot_table.add(func_index)).load(Ordering::Acquire) };
    if state.tiers[func_index] != Tier::Uncompiled {
        return current;
    }
    match compile_and_install(&mut state, &inner.stub_addrs, inner.slot_table, func, CompileMode::Lazy) {
        Ok((addr, _)) => addr,
        Err(error) => {
            state.last_error = Some(error);
            inner.error_stub
        }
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
    stub_addrs: &[usize],
    slot_table: *mut AtomicUsize,
    func: FuncId,
    mode: CompileMode,
) -> Result<(usize, Tier), JitError> {
    let index = func.index();
    if index >= state.module.funcs.len() || state.module.funcs[index].body.is_none() {
        return Err(JitError::FunctionHasNoBody { func });
    }
    verify_function(&state.module, func).map_err(JitError::Verify)?;
    let (compiled, tier) = match mode {
        CompileMode::Lazy | CompileMode::Patch => match nanorust_template::compile_function(&state.module, func) {
            Ok(code) => {
                state.template_hits += 1;
                (code, Tier::Template)
            }
            Err(_) => {
                let code = state
                    .x86
                    .compile_function(&state.module, func)
                    .map_err(|error| JitError::CompileFailed {
                        symbol: state.module.funcs[index].name.clone(),
                        what: error.what,
                    })?;
                state.full_fallbacks += 1;
                (code, Tier::Full)
            }
        },
        CompileMode::Optimize => {
            let mut body = state.module.funcs[index].body.clone().expect("checked body");
            optimize_body(&state.module, func, &mut body);
            let saved = state.module.funcs[index].body.replace(body);
            let verified = verify_function(&state.module, func).map_err(JitError::Verify);
            let compiled = verified.and_then(|()| {
                state
                    .x86
                    .compile_function(&state.module, func)
                    .map_err(|error| JitError::CompileFailed {
                        symbol: state.module.funcs[index].name.clone(),
                        what: error.what,
                    })
            });
            state.module.funcs[index].body = saved;
            (compiled?, Tier::Optimized)
        }
    };
    let code_addr = emit_relocated_code(state, stub_addrs, &compiled)?;
    unsafe {
        (*slot_table.add(index)).store(code_addr, Ordering::Release);
    }
    state.tiers[index] = tier;
    match mode {
        CompileMode::Lazy => {}
        CompileMode::Patch => state.hot_patches += 1,
        CompileMode::Optimize => state.tiered_up += 1,
    }
    Ok((code_addr, tier))
}

fn optimize_body(module: &Module, func: FuncId, body: &mut Body) {
    let noalias = noalias_params(module, func);
    let early_passes = [
        Pass::Cfg,
        Pass::Fold,
        Pass::Sroa,
        Pass::Fold,
        Pass::Gvn,
        Pass::Dce,
        Pass::Cfg,
        Pass::Compact,
    ];
    for pass in early_passes {
        run_function_pass(module, body, pass, &noalias);
    }
    if body.layout.len() > 1 {
        let mut changed = run_function_pass(module, body, Pass::Cond, &noalias);
        if run_function_pass(module, body, Pass::Thread, &noalias) {
            for pass in early_passes {
                run_function_pass(module, body, pass, &noalias);
            }
            run_function_pass(module, body, Pass::Cond, &noalias);
            changed = true;
        }
        if run_function_pass(module, body, Pass::Unroll, &noalias) {
            for pass in early_passes {
                run_function_pass(module, body, pass, &noalias);
            }
            changed |= run_function_pass(module, body, Pass::Cond, &noalias);
        }
        let hoisted = run_function_pass(module, body, Pass::Licm, &noalias);
        changed |= hoisted;
        changed |= run_function_pass(module, body, Pass::Fill, &noalias);
        if hoisted {
            run_function_pass(module, body, Pass::Sroa, &noalias);
        }
        if changed {
            for pass in [Pass::Fold, Pass::Gvn, Pass::Dce, Pass::Cfg, Pass::Compact] {
                run_function_pass(module, body, pass, &noalias);
            }
        }
    }
}

fn emit_relocated_code(state: &mut EngineState, stub_addrs: &[usize], compiled: &CompiledCode) -> Result<usize, JitError> {
    let len = compiled.code.len().max(1);
    let (ptr, aligned) = state.arena.alloc_rw(len)?;
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, compiled.code.len()) };
    slice.copy_from_slice(&compiled.code);
    let code_base = ptr as usize;
    for reloc in &compiled.relocs {
        apply_code_reloc(state, stub_addrs, slice, code_base, reloc)?;
    }
    state.arena.seal_rx(ptr, aligned)?;
    Ok(code_base)
}

fn apply_code_reloc(
    state: &mut EngineState,
    stub_addrs: &[usize],
    code: &mut [u8],
    code_base: usize,
    reloc: &CodeReloc,
) -> Result<(), JitError> {
    let off = reloc.offset as usize;
    if off + 4 > code.len() {
        return Err(JitError::InvalidReloc {
            offset: reloc.offset,
            what: "relocation past end of function code".to_string(),
        });
    }
    let place = code_base + off;
    let target_addr = match reloc.kind {
        RelocKind::Pc32 | RelocKind::Plt32 => match reloc.target {
            RelocTarget::Symbol(SymbolRef::Func(f)) => {
                if stub_addrs[f.index()] != 0 {
                    stub_addrs[f.index()]
                } else {
                    let name = state.module.funcs[f.index()].name.clone();
                    let addr = resolve_external(&state.custom_symbols, &name)?;
                    let (_, plt) = alloc_got_plt(state, GotKey::Func(f), addr)?;
                    plt
                }
            }
            RelocTarget::Symbol(SymbolRef::Data(d)) => {
                if state.data_addrs[d.index()] != 0 {
                    state.data_addrs[d.index()]
                } else {
                    let name = state.module.datas[d.index()].name.clone();
                    resolve_external(&state.custom_symbols, &name)?
                }
            }
            RelocTarget::Extern(name) => {
                let addr = resolve_external(&state.custom_symbols, name)?;
                let (_, plt) = alloc_got_plt(state, GotKey::Extern(name.to_string()), addr)?;
                plt
            }
        },
        RelocKind::GotPcRel | RelocKind::GotPcRelX | RelocKind::RexGotPcRelX => match reloc.target {
            RelocTarget::Symbol(SymbolRef::Func(f)) => {
                let addr = if stub_addrs[f.index()] != 0 {
                    stub_addrs[f.index()]
                } else {
                    let name = state.module.funcs[f.index()].name.clone();
                    resolve_external(&state.custom_symbols, &name)?
                };
                let (got, _) = alloc_got_plt(state, GotKey::Func(f), addr)?;
                got
            }
            RelocTarget::Symbol(SymbolRef::Data(d)) => {
                let addr = if state.data_addrs[d.index()] != 0 {
                    state.data_addrs[d.index()]
                } else {
                    let name = state.module.datas[d.index()].name.clone();
                    resolve_external(&state.custom_symbols, &name)?
                };
                let (got, _) = alloc_got_plt(state, GotKey::Data(d), addr)?;
                got
            }
            RelocTarget::Extern(name) => {
                let addr = resolve_external(&state.custom_symbols, name)?;
                let (got, _) = alloc_got_plt(state, GotKey::Extern(name.to_string()), addr)?;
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

fn alloc_got_plt(state: &mut EngineState, key: GotKey, target_addr: usize) -> Result<(usize, usize), JitError> {
    if let Some(&entry) = state.got_cache.get(&key) {
        return Ok(entry);
    }
    let need_chunk = state.got_chunks.last().is_none_or(|chunk| chunk.used >= chunk.cap);
    if need_chunk {
        let got_bytes = GOT_PLT_CHUNK_ENTRIES * std::mem::size_of::<usize>();
        let plt_bytes = GOT_PLT_CHUNK_ENTRIES * PLT_STUB_BYTES;
        let (got_ptr, _) = state.arena.alloc_rw(got_bytes)?;
        let (plt_ptr, plt_aligned) = state.arena.alloc_rw(plt_bytes)?;
        let plt_slice = unsafe { std::slice::from_raw_parts_mut(plt_ptr, plt_bytes) };
        let got_base = got_ptr as *mut usize;
        let plt_base = plt_ptr as usize;
        for idx in 0..GOT_PLT_CHUNK_ENTRIES {
            let slot_addr = unsafe { got_base.add(idx) } as usize;
            let stub_addr = plt_base + idx * PLT_STUB_BYTES;
            write_plt_stub(
                &mut plt_slice[idx * PLT_STUB_BYTES..(idx + 1) * PLT_STUB_BYTES],
                stub_addr,
                slot_addr,
            );
        }
        state.arena.seal_rx(plt_ptr, plt_aligned)?;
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
    state.got_cache.insert(key, entry);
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

fn check_call_signature(sig: &Signature) -> Result<(), JitError> {
    if sig.call_conv != CallConv::C || sig.variadic.is_some() {
        return Err(JitError::UnsupportedSignature {
            what: "variadic or non-C calling convention".to_string(),
        });
    }
    for param in &sig.params {
        if matches!(param.kind, ParamKind::ByVal { .. } | ParamKind::Vector) {
            return Err(JitError::UnsupportedSignature {
                what: "byval or vector ABI parameter".to_string(),
            });
        }
    }
    let (mut r_ints, mut r_floats) = (0usize, 0usize);
    for ret in &sig.returns {
        if matches!(ret.kind, ParamKind::ByVal { .. } | ParamKind::Vector) {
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

impl Engine {
    pub fn new(module: Module) -> Result<Engine, JitError> {
        Engine::with_capacity(module, BTreeMap::new(), ARENA_BYTES_DEFAULT)
    }

    pub fn with_symbols(module: Module, symbols: BTreeMap<String, usize>) -> Result<Engine, JitError> {
        Engine::with_capacity(module, symbols, ARENA_BYTES_DEFAULT)
    }

    pub fn with_capacity(module: Module, custom_symbols: BTreeMap<String, usize>, arena_bytes: usize) -> Result<Engine, JitError> {
        verify_decls(&module).map_err(JitError::Verify)?;
        let engine_id = NEXT_ENGINE_ID.fetch_add(1, Ordering::Relaxed);
        let funcs_len = module.funcs.len();
        let mut arena = Arena::reserve(arena_bytes)?;
        let tables_count = funcs_len.max(1);
        let (slot_ptr, _) = arena.alloc_rw(tables_count * std::mem::size_of::<AtomicUsize>())?;
        let (heat_ptr, _) = arena.alloc_rw(tables_count * std::mem::size_of::<AtomicU64>())?;
        let slot_table = slot_ptr as *mut AtomicUsize;
        let heat_table = heat_ptr as *mut AtomicU64;
        let stub_count = funcs_len.max(1);
        let entry_bytes = stub_count * ENTRY_STUB_BYTES;
        let (entry_ptr, entry_aligned) = arena.alloc_rw(entry_bytes)?;
        let entry_base = entry_ptr as usize;
        let mut stub_addrs = vec![0usize; funcs_len];
        for (idx, func) in module.funcs.iter().enumerate() {
            if func.body.is_some() {
                stub_addrs[idx] = entry_base + idx * ENTRY_STUB_BYTES;
            }
        }
        let invoke_code = build_invoke_trampoline();
        let error_code: [u8; 5] = [0x31, 0xc0, 0x31, 0xd2, 0xc3];
        let (util_ptr, util_aligned) = arena.alloc_rw(invoke_code.len() + 16 + error_code.len())?;
        let util_slice = unsafe { std::slice::from_raw_parts_mut(util_ptr, invoke_code.len() + 16 + error_code.len()) };
        util_slice[..invoke_code.len()].copy_from_slice(&invoke_code);
        let error_off = invoke_code.len().next_multiple_of(16);
        util_slice[error_off..error_off + error_code.len()].copy_from_slice(&error_code);
        arena.seal_rx(util_ptr, util_aligned)?;
        let invoke_fn: extern "C" fn(*mut CallFrame) = unsafe { std::mem::transmute(util_ptr as usize) };
        let error_stub = util_ptr as usize + error_off;
        let (data_addrs, tls_desc_addrs) = materialize_datas(&module, &mut arena, &stub_addrs, &custom_symbols, engine_id)?;
        let inner = Box::into_raw(Box::new(EngineInner {
            id: engine_id,
            stub_addrs: stub_addrs.clone(),
            slot_table,
            heat_table,
            funcs_len,
            invoke_fn,
            error_stub,
            state: Mutex::new(EngineState {
                module,
                arena,
                x86: X86Compiler::new(),
                custom_symbols,
                tiers: vec![Tier::Uncompiled; funcs_len],
                data_addrs,
                tls_desc_addrs,
                got_chunks: Vec::new(),
                got_cache: BTreeMap::new(),
                template_hits: 0,
                full_fallbacks: 0,
                tiered_up: 0,
                hot_patches: 0,
                last_error: None,
            }),
        }));
        let engine = Engine { inner };
        {
            let inner_ref = unsafe { &*engine.inner };
            let mut state = inner_ref.state.lock().expect("jit engine lock");
            let common_code = build_common_lazy_trampoline(engine.inner as usize, jit_resolve as *const () as usize);
            let lazy_region_bytes = common_code.len().next_multiple_of(16) + stub_count * LAZY_STUB_BYTES;
            let (lazy_ptr, lazy_aligned) = state.arena.alloc_rw(lazy_region_bytes)?;
            let lazy_base = lazy_ptr as usize;
            let lazy_stubs_off = common_code.len().next_multiple_of(16);
            let lazy_slice = unsafe { std::slice::from_raw_parts_mut(lazy_ptr, lazy_region_bytes) };
            lazy_slice[..common_code.len()].copy_from_slice(&common_code);
            let entry_slice = unsafe { std::slice::from_raw_parts_mut(entry_ptr, entry_bytes) };
            for idx in 0..funcs_len {
                if inner_ref.stub_addrs[idx] == 0 {
                    continue;
                }
                let lazy_off = lazy_stubs_off + idx * LAZY_STUB_BYTES;
                let lazy_addr = lazy_base + lazy_off;
                write_lazy_stub(
                    &mut lazy_slice[lazy_off..lazy_off + LAZY_STUB_BYTES],
                    lazy_addr,
                    idx as u32,
                    lazy_base,
                );
                let slot_addr = unsafe { slot_table.add(idx) } as usize;
                let heat_addr = unsafe { heat_table.add(idx) } as usize;
                unsafe {
                    (*slot_table.add(idx)).store(lazy_addr, Ordering::Relaxed);
                    (*heat_table.add(idx)).store(0, Ordering::Relaxed);
                }
                write_entry_stub(
                    &mut entry_slice[idx * ENTRY_STUB_BYTES..(idx + 1) * ENTRY_STUB_BYTES],
                    inner_ref.stub_addrs[idx],
                    heat_addr,
                    slot_addr,
                );
            }
            state.arena.seal_rx(lazy_ptr, lazy_aligned)?;
            state.arena.seal_rx(entry_ptr, entry_aligned)?;
        }
        Ok(engine)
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
        let sig = {
            let mut state = inner.state.lock().expect("jit engine lock");
            state.last_error = None;
            state.module.funcs[idx].sig.clone()
        };
        check_call_signature(&sig)?;
        if args.len() != sig.params.len() {
            return Err(JitError::ArgCountMismatch {
                expected: sig.params.len(),
                got: args.len(),
            });
        }
        let mut frame = CallFrame {
            target: inner.stub_addrs[idx],
            gprs: [0; 6],
            xmms: [0; 8],
            stack_ptr: std::ptr::null(),
            stack_words: 0,
            ret_gprs: [0; 2],
            ret_xmms: [0; 2],
        };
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
        if !stack.is_empty() {
            frame.stack_ptr = stack.as_ptr();
            frame.stack_words = stack.len();
        }
        (inner.invoke_fn)(&mut frame);
        {
            let mut state = inner.state.lock().expect("jit engine lock");
            if let Some(error) = state.last_error.take() {
                return Err(error);
            }
        }
        let mut results = Vec::with_capacity(sig.returns.len());
        let (mut r_ints, mut r_floats) = (0usize, 0usize);
        for ret in &sig.returns {
            let value = match ret.ty {
                Type::F32 | Type::F64 => {
                    let bits = frame.ret_xmms[r_floats] & ret.ty.mask();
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
                    let bits = u128::from(frame.ret_gprs[r_ints]) & ret.ty.mask();
                    r_ints += 1;
                    bits
                }
            };
            results.push(value);
        }
        Ok(results)
    }

    pub fn compile_now(&self, func: FuncId) -> Result<Tier, JitError> {
        let inner = unsafe { &*self.inner };
        let mut state = inner.state.lock().expect("jit engine lock");
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        if state.tiers[idx] != Tier::Uncompiled {
            return Ok(state.tiers[idx]);
        }
        let (_, tier) = compile_and_install(&mut state, &inner.stub_addrs, inner.slot_table, func, CompileMode::Lazy)?;
        Ok(tier)
    }

    pub fn patch_function(&self, func: FuncId, new_body: Body) -> Result<Tier, JitError> {
        let inner = unsafe { &*self.inner };
        let mut state = inner.state.lock().expect("jit engine lock");
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        let old_body = state.module.funcs[idx].body.replace(new_body);
        match compile_and_install(&mut state, &inner.stub_addrs, inner.slot_table, func, CompileMode::Patch) {
            Ok((_, tier)) => Ok(tier),
            Err(error) => {
                state.module.funcs[idx].body = old_body;
                Err(error)
            }
        }
    }

    pub fn tier_up(&self, func: FuncId) -> Result<(), JitError> {
        let inner = unsafe { &*self.inner };
        let mut state = inner.state.lock().expect("jit engine lock");
        let idx = func.index();
        if idx >= inner.funcs_len || inner.stub_addrs[idx] == 0 {
            return Err(JitError::FunctionHasNoBody { func });
        }
        let _ = compile_and_install(&mut state, &inner.stub_addrs, inner.slot_table, func, CompileMode::Optimize)?;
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
                let _ = compile_and_install(&mut state, &inner.stub_addrs, inner.slot_table, func, CompileMode::Optimize)?;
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
            hot_patches: state.hot_patches,
            arena_used_bytes: state.arena.used_bytes(),
            arena_capacity_bytes: state.arena.capacity_bytes(),
            total_calls,
        }
    }
}
