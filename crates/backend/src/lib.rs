mod dedup;

use nanorust_ir::{DataInit, FuncId, Linkage, Module, SymbolRef, VerifyError, Visibility, verify_module};
use nanorust_object::unwind::{CallSite, Cfi, Frame};
use nanorust_object::{Binding, Object, ObjectError, RelocKind, Relocation, SectionId, SectionKind, SymbolId, SymbolKind};
use std::any::Any;
use std::cell::{RefCell, UnsafeCell};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::hash::BuildHasherDefault;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::Instant;

pub use nanorust_object::RelocKind as ObjectRelocKind;
pub use nanorust_object::{StripOptions, Target, strip_elf_object};

pub const FUNCTION_ALIGN_BYTES_MAX: u64 = nanorust_object::SECTION_ALIGN_MAX_BYTES;
pub const COMPACT_FUNCTION_ALIGN_X86_64: u64 = 1;
pub const COMPACT_FUNCTION_ALIGN_AARCH64: u64 = 4;
pub const OPT_SIZE_SECTION: &str = ".nanorust.opt.size";
pub const EXTRA_SECTION_ALIGN_BYTES: u64 = 8;
pub const CODEGEN_CHUNK_FUNCTIONS: usize = 8;
const OBJECT_RESERVE_SLACK: usize = 16;
const EXTERN_LENGTH_WORDS: usize = 4;
const EXTERN_LINEAR_MAX: usize = 8;
const POOL_SHARDS: usize = 16;
const POOL_LIMIT_PER_SHARD: usize = 12;
const PARALLEL_MIN_WEIGHT: u64 = 128;
const HEAVY_FN_WEIGHT: u32 = 64;
const LOCAL_BATCH_MAX: usize = 16;
const STEAL_BATCH_MAX: usize = 8;
const PARALLEL_TEXT_MIN_BYTES: usize = 262_144;
const POOL_SPIN_ITERS: usize = 64;
const MAX_POOL_WORKERS: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum OptLevel {
    None = 0,
    Template = 1,
    Speed = 2,
    Size = 3,
    SizeMin = 4,
}

impl OptLevel {
    pub const fn is_optimized(self) -> bool {
        matches!(self, OptLevel::Speed | OptLevel::Size | OptLevel::SizeMin)
    }

    pub const fn is_size(self) -> bool {
        matches!(self, OptLevel::Size | OptLevel::SizeMin)
    }

    pub const fn is_min_size(self) -> bool {
        matches!(self, OptLevel::SizeMin)
    }

    pub const fn tag_byte(self) -> u8 {
        self as u8
    }

    pub const fn from_tag_byte(tag: u8) -> Option<OptLevel> {
        match tag {
            0 => Some(OptLevel::None),
            1 => Some(OptLevel::Template),
            2 => Some(OptLevel::Speed),
            3 => Some(OptLevel::Size),
            4 => Some(OptLevel::SizeMin),
            _ => None,
        }
    }

    pub const fn default_function_align(self, target: Target) -> u64 {
        if self.is_size() {
            match target {
                Target::X86_64Linux => COMPACT_FUNCTION_ALIGN_X86_64,
                Target::Aarch64Darwin | Target::Aarch64Linux => COMPACT_FUNCTION_ALIGN_AARCH64,
            }
        } else {
            match target {
                Target::X86_64Linux => nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
                Target::Aarch64Darwin | Target::Aarch64Linux => nanorust_aarch64::compile::FUNCTION_ALIGN_BYTES,
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CodeTarget {
    Symbol(SymbolRef),
    Extern(String),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeReloc {
    pub offset: u64,
    pub kind: RelocKind,
    pub target: CodeTarget,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PrecompiledReloc {
    pub offset: u64,
    pub symbol: String,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PrecompiledSymbol {
    pub name: String,
    pub offset: u64,
    pub size: u64,
    pub linkage: Linkage,
    pub visibility: Visibility,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Precompiled {
    pub code: Vec<u8>,
    pub relocs: Vec<PrecompiledReloc>,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub symbols: Vec<PrecompiledSymbol>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CompiledFunction {
    pub code: Vec<u8>,
    pub align: u64,
    pub relocs: Vec<CodeReloc>,
    pub cfi: Vec<(u32, Cfi)>,
    pub call_sites: Vec<CallSite>,
    pub personality: Option<CodeTarget>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BackendError {
    Verify(VerifyError),
    Unsupported { symbol: String, what: String },
    BadCode { symbol: String, what: String },
    Object(ObjectError),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BackendError::Verify(error) => write!(f, "invalid IR: {error}"),
            BackendError::Unsupported { symbol, what } => write!(f, "unsupported in {symbol}: {what}"),
            BackendError::BadCode { symbol, what } => write!(f, "bad code for {symbol}: {what}"),
            BackendError::Object(error) => write!(f, "object writer: {error:?}"),
        }
    }
}

impl std::error::Error for BackendError {}

pub trait CodeGenerator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError>;
}

static FULL_TIER: AtomicBool = AtomicBool::new(false);

pub fn set_full_tier(full: bool) {
    FULL_TIER.store(full, Ordering::Relaxed);
}

pub fn full_tier() -> bool {
    FULL_TIER.load(Ordering::Relaxed)
}

#[inline]
fn target_slot(target: Target) -> usize {
    match target {
        Target::X86_64Linux => 0,
        Target::Aarch64Linux => 1,
        Target::Aarch64Darwin => 2,
    }
}

struct X86Generator {
    compiler: nanorust_x86_64::Compiler,
}

impl X86Generator {
    fn new() -> X86Generator {
        X86Generator {
            compiler: nanorust_x86_64::Compiler::new(),
        }
    }

    #[inline]
    fn compile(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        let is_local = matches!(opt, OptLevel::None | OptLevel::Template);
        self.compiler.local = is_local;
        if opt == OptLevel::Template || (opt == OptLevel::None && !full_tier()) {
            let debug = opt == OptLevel::None;
            if let Ok(compiled) =
                nanorust_template::compile_function_with(module, func, debug, |code, raw_relocs, cfi, call_sites, personality| {
                    let mut relocs = Vec::with_capacity(raw_relocs.len());
                    for reloc in raw_relocs {
                        relocs.push(CodeReloc {
                            offset: u64::from(reloc.offset),
                            kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                            target: match reloc.target {
                                nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                                nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                            },
                            addend: reloc.addend,
                        });
                    }
                    let personality = personality.map(|target| match target {
                        nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                        nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                    });
                    CompiledFunction {
                        code: code.to_vec(),
                        align: nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
                        relocs,
                        cfi,
                        call_sites,
                        personality,
                    }
                })
            {
                return Ok(compiled);
            }
        }
        let compiled = self
            .compiler
            .compile_function(module, func)
            .map_err(|error| BackendError::Unsupported {
                symbol: module.func(func).name.clone(),
                what: error.what,
            })?;
        let mut relocs = Vec::with_capacity(compiled.relocs.len());
        for reloc in compiled.relocs {
            relocs.push(CodeReloc {
                offset: u64::from(reloc.offset),
                kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                target: match reloc.target {
                    nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                    nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                },
                addend: reloc.addend,
            });
        }
        let personality = compiled.personality.map(|target| match target {
            nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        });
        Ok(CompiledFunction {
            code: compiled.code,
            align: opt.default_function_align(Target::X86_64Linux),
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality,
        })
    }
}

impl CodeGenerator for X86Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compile(module, func, opt)
    }
}

struct Aarch64Generator {
    compiler: nanorust_aarch64::Compiler,
    template: Option<nanorust_template::a64::Compiler>,
}

impl Aarch64Generator {
    fn new(abi: nanorust_aarch64::Abi, with_template: bool) -> Aarch64Generator {
        Aarch64Generator {
            compiler: nanorust_aarch64::Compiler::new(abi),
            template: with_template.then(nanorust_template::a64::Compiler::new),
        }
    }

    #[inline]
    fn compile(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compiler.local = matches!(opt, OptLevel::None | OptLevel::Template);
        let templated = match (&mut self.template, opt) {
            (Some(template), OptLevel::Template) => template.compile_function(module, func).ok(),
            _ => None,
        };
        let compiled = match templated {
            Some(compiled) => compiled,
            None => self
                .compiler
                .compile_function(module, func)
                .map_err(|error| BackendError::Unsupported {
                    symbol: module.func(func).name.clone(),
                    what: error.what,
                })?,
        };
        let target_of = |target: nanorust_aarch64::RelocTarget| match target {
            nanorust_aarch64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_aarch64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        };
        let mut relocs = Vec::with_capacity(compiled.relocs.len());
        for reloc in &compiled.relocs {
            relocs.push(CodeReloc {
                offset: u64::from(reloc.offset),
                kind: reloc.kind,
                target: target_of(reloc.target),
                addend: reloc.addend,
            });
        }
        Ok(CompiledFunction {
            code: compiled.code,
            align: opt.default_function_align(Target::Aarch64Linux),
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality: compiled.personality.map(target_of),
        })
    }
}

impl CodeGenerator for Aarch64Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compile(module, func, opt)
    }
}

enum Generator {
    X86(Box<X86Generator>),
    Aarch64(Box<Aarch64Generator>),
}

impl Generator {
    fn new(target: Target) -> Generator {
        match target {
            Target::X86_64Linux => Generator::X86(Box::new(X86Generator::new())),
            Target::Aarch64Linux => Generator::Aarch64(Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Aapcs64, true))),
            Target::Aarch64Darwin => Generator::Aarch64(Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Darwin, false))),
        }
    }

    #[inline]
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        match self {
            Generator::X86(generator) => generator.compile(module, func, opt),
            Generator::Aarch64(generator) => generator.compile(module, func, opt),
        }
    }
}

impl CodeGenerator for Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        Generator::compile_function(self, module, func, opt)
    }
}

#[repr(align(128))]
struct GeneratorShard {
    slots: [Mutex<Vec<Generator>>; 3],
}

impl GeneratorShard {
    fn new() -> GeneratorShard {
        GeneratorShard {
            slots: [Mutex::new(Vec::new()), Mutex::new(Vec::new()), Mutex::new(Vec::new())],
        }
    }
}

struct GeneratorPool {
    shards: [GeneratorShard; POOL_SHARDS],
}

impl GeneratorPool {
    fn new() -> GeneratorPool {
        GeneratorPool {
            shards: std::array::from_fn(|_| GeneratorShard::new()),
        }
    }

    fn take(&self, target: Target, shard_hint: usize) -> Generator {
        let target_idx = target_slot(target);
        let primary = shard_hint & (POOL_SHARDS - 1);
        if let Ok(mut guard) = self.shards[primary].slots[target_idx].lock()
            && let Some(generator) = guard.pop()
        {
            return generator;
        }
        for offset in 1..POOL_SHARDS {
            let idx = (primary + offset) & (POOL_SHARDS - 1);
            if let Ok(mut guard) = self.shards[idx].slots[target_idx].try_lock()
                && let Some(generator) = guard.pop()
            {
                return generator;
            }
        }
        Generator::new(target)
    }

    fn put(&self, target: Target, shard_hint: usize, generator: Generator) {
        let target_idx = target_slot(target);
        let primary = shard_hint & (POOL_SHARDS - 1);
        if let Ok(mut guard) = self.shards[primary].slots[target_idx].lock()
            && guard.len() < POOL_LIMIT_PER_SHARD
        {
            guard.push(generator);
        }
    }
}

fn generator_pool() -> &'static GeneratorPool {
    static POOL: OnceLock<GeneratorPool> = OnceLock::new();
    POOL.get_or_init(GeneratorPool::new)
}

thread_local! {
    static LOCAL_GENERATORS: RefCell<[Option<Generator>; 3]> = const { RefCell::new([None, None, None]) };
}

fn with_worker_generator<R>(target: Target, worker_id: usize, keep_local: bool, f: impl FnOnce(&mut Generator) -> R) -> R {
    let slot = target_slot(target);
    let taken = if keep_local {
        LOCAL_GENERATORS.with(|cell| cell.borrow_mut()[slot].take())
    } else {
        None
    };
    let mut generator = taken.unwrap_or_else(|| generator_pool().take(target, worker_id));
    let result = catch_unwind(AssertUnwindSafe(|| f(&mut generator)));
    if keep_local {
        LOCAL_GENERATORS.with(|cell| {
            cell.borrow_mut()[slot] = Some(generator);
        });
    } else {
        generator_pool().put(target, worker_id, generator);
    }
    match result {
        Ok(value) => value,
        Err(payload) => resume_unwind(payload),
    }
}

fn with_local_generator<R>(target: Target, f: impl FnOnce(&mut Generator) -> R) -> R {
    with_worker_generator(target, 0, true, f)
}

fn stats_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("NANORUST_STATS").is_some_and(|v| v == "1"))
}

#[allow(clippy::too_many_arguments)]
fn report_stats(
    target: Target,
    opt: OptLevel,
    threads: usize,
    funcs: usize,
    code_bytes: usize,
    verify_ns: u128,
    opt_ns: u128,
    codegen_ns: u128,
    object_ns: u128,
) {
    let total_ns = verify_ns + opt_ns + codegen_ns + object_ns;
    eprintln!(
        "nanorust-backend: target={} opt={:?} threads={} funcs={} code_bytes={} verify_ms={:.2} opt_ms={:.2} codegen_ms={:.2} object_ms={:.2} total_ms={:.2}",
        target.name(),
        opt,
        threads,
        funcs,
        code_bytes,
        verify_ns as f64 / 1e6,
        opt_ns as f64 / 1e6,
        codegen_ns as f64 / 1e6,
        object_ns as f64 / 1e6,
        total_ns as f64 / 1e6,
    );
}

#[derive(Clone, Copy)]
struct ScopedJob {
    run: fn(*const (), usize, bool),
    data: *const (),
    active_workers: usize,
}

unsafe impl Send for ScopedJob {}
unsafe impl Sync for ScopedJob {}

struct PoolState {
    spawned: usize,
    epoch: u64,
    job: Option<ScopedJob>,
    panic: Option<Box<dyn Any + Send + 'static>>,
}

struct WorkerPool {
    claimed: AtomicBool,
    remaining: AtomicUsize,
    state: Mutex<PoolState>,
    wake: Condvar,
    done: Condvar,
}

struct PoolClaimGuard<'a> {
    pool: &'a WorkerPool,
}

impl Drop for PoolClaimGuard<'_> {
    fn drop(&mut self) {
        self.pool.claimed.store(false, Ordering::Release);
    }
}

impl WorkerPool {
    fn new() -> WorkerPool {
        WorkerPool {
            claimed: AtomicBool::new(false),
            remaining: AtomicUsize::new(0),
            state: Mutex::new(PoolState {
                spawned: 0,
                epoch: 0,
                job: None,
                panic: None,
            }),
            wake: Condvar::new(),
            done: Condvar::new(),
        }
    }

    fn worker_loop(&'static self, worker_id: usize, mut seen_epoch: u64) {
        loop {
            let job = {
                let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                while guard.epoch == seen_epoch {
                    guard = self.wake.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                seen_epoch = guard.epoch;
                let Some(job) = guard.job else {
                    continue;
                };
                if worker_id >= job.active_workers {
                    continue;
                }
                job
            };
            let result = catch_unwind(AssertUnwindSafe(|| (job.run)(job.data, worker_id, true)));
            if let Err(payload) = result {
                let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.panic.is_none() {
                    guard.panic = Some(payload);
                }
            }
            if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
                let _guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                self.done.notify_one();
            }
        }
    }

    fn run_scoped<F: Fn(usize, bool) + Sync>(&'static self, workers: usize, work: &F) {
        assert!(workers >= 1);
        if workers == 1 {
            work(0, true);
            return;
        }
        let capped = workers.min(MAX_POOL_WORKERS);
        if self
            .claimed
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::thread::scope(|scope| {
                for worker_id in 1..capped {
                    scope.spawn(move || work(worker_id, false));
                }
                work(0, true);
            });
            return;
        }
        let _claim = PoolClaimGuard { pool: self };
        fn trampoline<F: Fn(usize, bool) + Sync>(data: *const (), worker_id: usize, keep_local: bool) {
            let work = unsafe { &*(data as *const F) };
            work(worker_id, keep_local);
        }
        let need_daemons = capped - 1;
        {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            let prev_epoch = guard.epoch;
            while guard.spawned < need_daemons {
                let id = guard.spawned + 1;
                guard.spawned += 1;
                let spawn_epoch = prev_epoch;
                std::thread::Builder::new()
                    .name(format!("nr-worker-{id}"))
                    .spawn(move || self.worker_loop(id, spawn_epoch))
                    .expect("spawn backend worker");
            }
            guard.job = Some(ScopedJob {
                run: trampoline::<F>,
                data: (work as *const F).cast(),
                active_workers: capped,
            });
            guard.panic = None;
            self.remaining.store(need_daemons, Ordering::Release);
            guard.epoch = prev_epoch.wrapping_add(1);
            self.wake.notify_all();
        }
        let local_result = catch_unwind(AssertUnwindSafe(|| work(0, true)));
        for _ in 0..POOL_SPIN_ITERS {
            if self.remaining.load(Ordering::Acquire) == 0 {
                break;
            }
            std::hint::spin_loop();
        }
        let worker_panic = {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            while self.remaining.load(Ordering::Acquire) > 0 {
                guard = self.done.wait(guard).unwrap_or_else(|e| e.into_inner());
            }
            guard.job = None;
            guard.panic.take()
        };
        if let Err(payload) = local_result {
            resume_unwind(payload);
        }
        if let Some(payload) = worker_panic {
            resume_unwind(payload);
        }
    }
}

fn worker_pool() -> &'static WorkerPool {
    static POOL: OnceLock<WorkerPool> = OnceLock::new();
    POOL.get_or_init(WorkerPool::new)
}

pub fn run_scoped_workers<F: Fn(usize, bool) + Sync>(workers: usize, work: &F) {
    worker_pool().run_scoped(workers, work);
}

pub fn with_pooled_generator<R>(target: Target, worker_id: usize, keep_local: bool, f: impl FnOnce(&mut dyn CodeGenerator) -> R) -> R {
    with_worker_generator(target, worker_id, keep_local, |generator| f(generator))
}

pub fn code_generator(target: Target) -> Box<dyn CodeGenerator> {
    match target {
        Target::X86_64Linux => Box::new(X86Generator::new()),
        Target::Aarch64Linux => Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Aapcs64, true)),
        Target::Aarch64Darwin => Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Darwin, false)),
    }
}

pub fn compile_module(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<u8>, BackendError> {
    compile_module_precompiled(module, target, opt, &BTreeMap::new())
}

fn custom_section_is_zero_fill(target: Target, name: &str) -> bool {
    match target.format() {
        nanorust_object::Format::MachO => {
            if name.contains(',') {
                let mut parts = name.split(',');
                let _seg = parts.next();
                let sec = parts.next().unwrap_or("").trim();
                let mut explicit: Option<bool> = None;
                for part in parts {
                    match part.trim() {
                        "zerofill" | "thread_local_zerofill" => explicit = Some(true),
                        "regular"
                        | "cstring_literals"
                        | "4byte_literals"
                        | "8byte_literals"
                        | "literal_pointers"
                        | "mod_init_funcs"
                        | "mod_term_funcs"
                        | "coalesced"
                        | "interposing"
                        | "16byte_literals"
                        | "thread_local_regular"
                        | "thread_local_variables" => explicit = Some(false),
                        _ => {}
                    }
                }
                explicit.unwrap_or(matches!(sec, "__bss" | "__common" | "__thread_bss"))
            } else {
                false
            }
        }
        nanorust_object::Format::Elf => name == ".bss" || name.starts_with(".bss.") || name == ".tbss" || name.starts_with(".tbss."),
    }
}

fn binding(linkage: Linkage) -> Binding {
    match linkage {
        Linkage::Import | Linkage::Export => Binding::Global,
        Linkage::Local => Binding::Local,
        Linkage::Weak => Binding::Weak,
    }
}

fn visibility(visibility: Visibility) -> nanorust_object::Visibility {
    match visibility {
        Visibility::Default => nanorust_object::Visibility::Default,
        Visibility::Hidden => nanorust_object::Visibility::Hidden,
        Visibility::Protected => nanorust_object::Visibility::Protected,
    }
}

static ARM_DARWIN_O0_REFUSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn arm_darwin_o0_refuse(armed: bool) {
    ARM_DARWIN_O0_REFUSE.store(armed, std::sync::atomic::Ordering::Relaxed);
}

pub fn compile_module_precompiled(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    if target == Target::Aarch64Darwin && opt == OptLevel::None && ARM_DARWIN_O0_REFUSE.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(BackendError::Unsupported {
            symbol: String::new(),
            what: "aarch64 darwin opt=none disabled".to_string(),
        });
    }
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    verify_module(module).map_err(BackendError::Verify)?;
    let t1 = stats.then(Instant::now);
    let optimized;
    let module = if opt.is_optimized() {
        let mut copy = module.clone();
        run_optimizer_single(&mut copy, opt);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        module
    };
    let t2 = stats.then(Instant::now);
    let compiled = compile_all_local(module, target, opt)?;
    let t3 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats {
        compiled
            .iter()
            .flatten()
            .fold((0usize, 0usize), |(n, b), c| (n + 1, b + c.code.len()))
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let bytes = write_object_owned_for_opt(module, target, compiled, precompiled, false, opt, extra)?;
    if let (Some(t0), Some(t1), Some(t2), Some(t3)) = (t0, t1, t2, t3) {
        let t4 = Instant::now();
        report_stats(
            target,
            opt,
            1,
            funcs,
            code_bytes,
            (t1 - t0).as_nanos(),
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
            (t4 - t3).as_nanos(),
        );
    }
    Ok(bytes)
}

fn compile_all_local(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    with_local_generator(target, |generator| {
        for (index, function) in module.funcs.iter().enumerate() {
            if function.body.is_none() {
                compiled.push(None);
                continue;
            }
            let code = generator.compile_function(module, FuncId::new(index), opt)?;
            check_code(&function.name, &code)?;
            compiled.push(Some(code));
        }
        Ok(compiled)
    })
}

pub fn write_ir_object(target: Target, section_name: &str, payload: &[u8]) -> Result<Vec<u8>, BackendError> {
    let mut object = Object::new(target);
    let section = object.add_section(section_name, SectionKind::Unallocated, 1);
    object.append(section, payload, 1);
    object.into_bytes().map_err(BackendError::Object)
}

pub fn compile_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    if threads == 1 {
        return compile_module_precompiled(module, target, opt, precompiled);
    }
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    let optimized;
    let target_module = if opt.is_optimized() {
        let mut owned = module.clone();
        optimize_module_threads(&mut owned, opt, threads)?;
        optimized = owned;
        &optimized
    } else {
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        module
    };
    let t1 = stats.then(Instant::now);
    let compiled = generate_functions_threads(target_module, target, opt, threads)?;
    let t2 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats {
        compiled
            .iter()
            .flatten()
            .fold((0usize, 0usize), |(n, b), c| (n + 1, b + c.code.len()))
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let bytes = write_object_core(
        target_module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        false,
        opt.is_optimized(),
        extra,
        threads,
    )?;
    if let (Some(t0), Some(t1), Some(t2)) = (t0, t1, t2) {
        let t3 = Instant::now();
        let (verify_ns, opt_ns) = if opt.is_optimized() {
            (0, (t1 - t0).as_nanos())
        } else {
            ((t1 - t0).as_nanos(), 0)
        };
        report_stats(
            target,
            opt,
            threads,
            funcs,
            code_bytes,
            verify_ns,
            opt_ns,
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
        );
    }
    Ok(bytes)
}

pub fn optimize_module_threads(module: &mut Module, opt: OptLevel, threads: usize) -> Result<(), BackendError> {
    optimize_module_marked(module, opt, threads, &mut || {})
}

pub fn size_marker_extra(target: Target, opt: OptLevel) -> &'static [(&'static str, &'static [u8])] {
    if opt.is_size() && target.format() == nanorust_object::Format::Elf {
        &[(OPT_SIZE_SECTION, &[])]
    } else {
        &[]
    }
}

fn opt_profile(opt: OptLevel) -> Option<nanorust_opt::OptProfile> {
    match opt {
        OptLevel::None | OptLevel::Template => None,
        OptLevel::Speed => Some(nanorust_opt::OptProfile::Speed),
        OptLevel::Size => Some(nanorust_opt::OptProfile::Size),
        OptLevel::SizeMin => Some(nanorust_opt::OptProfile::SizeMin),
    }
}

fn run_optimizer_single(module: &mut Module, opt: OptLevel) {
    if let Some(profile) = opt_profile(opt) {
        nanorust_opt::optimize_with_profile(module, profile);
    }
}

fn run_optimizer_threads_marked(module: &mut Module, opt: OptLevel, threads: usize, after_inline: &mut dyn FnMut()) {
    if let Some(profile) = opt_profile(opt) {
        nanorust_opt::optimize_threads_marked_with_profile(module, threads, profile, after_inline);
    }
}

pub fn optimize_module_marked(
    module: &mut Module,
    opt: OptLevel,
    threads: usize,
    after_inline: &mut dyn FnMut(),
) -> Result<(), BackendError> {
    nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, after_inline);
        dedup::restore_after_opt(module, plan);
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    Ok(())
}

pub fn optimize_module_unchecked(module: &mut Module, opt: OptLevel, threads: usize, after_inline: &mut dyn FnMut()) {
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, after_inline);
        dedup::restore_after_opt(module, plan);
    }
}

pub fn compile_module_in_place(
    module: &mut Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    verify: bool,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    if verify {
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    let t1 = stats.then(Instant::now);
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, &mut || {});
        dedup::restore_after_opt(module, plan);
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
    }
    let t2 = stats.then(Instant::now);
    let compiled = if threads > 1 {
        generate_functions_threads(module, target, opt, threads)?
    } else {
        compile_all_local(module, target, opt)?
    };
    let t3 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats {
        compiled
            .iter()
            .flatten()
            .fold((0usize, 0usize), |(n, b), c| (n + 1, b + c.code.len()))
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let bytes = write_object_core(
        module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        false,
        opt.is_optimized(),
        extra,
        threads,
    )?;
    if let (Some(t0), Some(t1), Some(t2), Some(t3)) = (t0, t1, t2, t3) {
        let t4 = Instant::now();
        report_stats(
            target,
            opt,
            threads,
            funcs,
            code_bytes,
            (t1 - t0).as_nanos(),
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
            (t4 - t3).as_nanos(),
        );
    }
    Ok(bytes)
}

pub fn generate_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    let compiled = generate_functions_threads(module, target, opt, threads)?;
    write_object_core(
        module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        false,
        opt.is_optimized(),
        &[],
        threads,
    )
}

#[repr(align(128))]
struct PaddedAtomic {
    value: AtomicUsize,
}

#[repr(align(128))]
struct WorkShard {
    next: AtomicUsize,
    end: usize,
}

struct DisjointSlots<T> {
    cells: Vec<UnsafeCell<Option<T>>>,
}

unsafe impl<T: Send> Sync for DisjointSlots<T> {}

impl<T> DisjointSlots<T> {
    fn new(len: usize) -> DisjointSlots<T> {
        let mut cells = Vec::with_capacity(len);
        for _ in 0..len {
            cells.push(UnsafeCell::new(None));
        }
        DisjointSlots { cells }
    }

    #[inline]
    fn write(&self, index: usize, value: T) {
        unsafe {
            *self.cells[index].get() = Some(value);
        }
    }

    fn into_vec(self) -> Vec<Option<T>> {
        self.cells.into_iter().map(UnsafeCell::into_inner).collect()
    }
}

pub fn generate_functions_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    threads: usize,
) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    let count = module.funcs.len();
    if threads == 1 || count <= 1 {
        return compile_all_local(module, target, opt);
    }
    let mut defined: Vec<(u32, u32)> = Vec::with_capacity(count);
    let mut total_weight = 0u64;
    for (index, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            let weight = (body.insts.len() + body.blocks.len()).max(1) as u32;
            total_weight += u64::from(weight);
            defined.push((index as u32, weight));
        }
    }
    if defined.is_empty() {
        return Ok(vec![None; count]);
    }
    let planted_order = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendParallelOrder);
    let planted_skip = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendShardStealSkip);
    if threads == 1 || defined.len() == 1 || (total_weight < PARALLEL_MIN_WEIGHT && !planted_order && !planted_skip) {
        return compile_all_local(module, target, opt);
    }

    defined.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = threads.min(defined.len());
    let heavy_end = defined.partition_point(|&(_, weight)| weight >= HEAVY_FN_WEIGHT);
    let tail_len = defined.len() - heavy_end;
    let mut shards: Vec<WorkShard> = Vec::with_capacity(workers);
    let base_chunk = tail_len / workers;
    let extra = tail_len % workers;
    let mut cursor = heavy_end;
    for worker_id in 0..workers {
        let len = base_chunk + usize::from(worker_id < extra);
        let start = cursor;
        cursor += len;
        shards.push(WorkShard {
            next: AtomicUsize::new(start),
            end: cursor,
        });
    }
    assert!(cursor == defined.len(), "shards partition tail exactly");

    let heavy_next = PaddedAtomic {
        value: AtomicUsize::new(0),
    };
    let slots = DisjointSlots::<CompiledFunction>::new(count);
    let first_err_idx = AtomicUsize::new(usize::MAX);
    let first_error: Mutex<Option<(usize, BackendError)>> = Mutex::new(None);
    let defined_slice = defined.as_slice();
    let shards_slice = shards.as_slice();

    let run_worker = |worker_id: usize, keep_local: bool| {
        with_worker_generator(target, worker_id, keep_local, |generator| {
            let compile_range = |generator: &mut Generator, start: usize, stop: usize| {
                for &(index_u32, _) in &defined_slice[start..stop] {
                    let index = index_u32 as usize;
                    if index > first_err_idx.load(Ordering::Relaxed) {
                        continue;
                    }
                    match generator.compile_function(module, FuncId::new(index), opt).and_then(|code| {
                        check_code(&module.funcs[index].name, &code)?;
                        Ok(code)
                    }) {
                        Ok(code) => slots.write(index, code),
                        Err(error) => {
                            first_err_idx.fetch_min(index, Ordering::Relaxed);
                            let mut slot = first_error.lock().expect("backend error lock");
                            match &*slot {
                                Some((best, _)) if *best <= index => {}
                                _ => *slot = Some((index, error)),
                            }
                        }
                    }
                }
            };

            loop {
                let pos = heavy_next.value.fetch_add(1, Ordering::Relaxed);
                if pos >= heavy_end {
                    break;
                }
                compile_range(generator, pos, pos + 1);
            }

            let own = &shards_slice[worker_id];
            loop {
                let cur = own.next.load(Ordering::Relaxed);
                if cur >= own.end {
                    break;
                }
                let rem = own.end - cur;
                let step = (rem / 4).clamp(1, LOCAL_BATCH_MAX);
                let start = own.next.fetch_add(step, Ordering::Relaxed);
                if start >= own.end {
                    break;
                }
                let stop = (start + step).min(own.end);
                compile_range(generator, start, stop);
            }

            loop {
                let mut best_victim = usize::MAX;
                let mut best_rem = 0usize;
                for offset in 1..workers {
                    let victim = (worker_id + offset) % workers;
                    let shard = &shards_slice[victim];
                    let cur = shard.next.load(Ordering::Relaxed);
                    let rem = shard.end.saturating_sub(cur);
                    if rem > best_rem {
                        best_rem = rem;
                        best_victim = victim;
                    }
                }
                if best_victim == usize::MAX {
                    break;
                }
                let shard = &shards_slice[best_victim];
                let step = (best_rem / 2).clamp(1, STEAL_BATCH_MAX);
                let start = shard.next.fetch_add(step, Ordering::Relaxed);
                if start >= shard.end {
                    continue;
                }
                let stop = (start + step).min(shard.end);
                compile_range(generator, start, stop);
            }
        });
    };

    worker_pool().run_scoped(workers, &run_worker);

    if let Some((_, error)) = first_error.into_inner().expect("backend error lock") {
        return Err(error);
    }
    let mut compiled = slots.into_vec();
    if planted_order {
        let a = defined[0].0 as usize;
        let b = defined[1].0 as usize;
        compiled.swap(a, b);
    }
    if planted_skip {
        let victim = defined[defined.len() - 1].0 as usize;
        if let Some(code) = compiled[victim].as_mut()
            && !code.code.is_empty()
        {
            code.code[0] ^= 0xff;
        }
    }
    Ok(compiled)
}

fn check_code(symbol: &str, code: &CompiledFunction) -> Result<(), BackendError> {
    if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(BackendError::BadCode {
            symbol: symbol.to_string(),
            what: format!("alignment {}", code.align),
        });
    }
    for reloc in &code.relocs {
        if reloc.offset >= code.code.len() as u64 {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("relocation at {}", reloc.offset),
            });
        }
    }
    Ok(())
}

pub fn compile_module_with(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
) -> Result<Vec<u8>, BackendError> {
    compile_module_inner(module, target, opt, generator, &BTreeMap::new())
}

fn compile_module_inner(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    verify_module(module).map_err(BackendError::Verify)?;
    let optimized;
    let module = if opt.is_optimized() {
        let mut copy = module.clone();
        run_optimizer_single(&mut copy, opt);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        module
    };
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for (index, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() {
            compiled.push(None);
            continue;
        }
        let code = generator.compile_function(module, FuncId::new(index), opt)?;
        check_code(&function.name, &code)?;
        compiled.push(Some(code));
    }
    let extra = size_marker_extra(target, opt);
    write_object_owned_for_opt(module, target, compiled, precompiled, false, opt, extra)
}

pub fn write_object(module: &Module, target: Target, compiled: &[Option<CompiledFunction>]) -> Result<Vec<u8>, BackendError> {
    write_object_with(module, target, compiled, &BTreeMap::new())
}

pub fn write_object_with(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_sections(module, target, compiled, precompiled, false)
}

fn resolve(
    object: &mut Object,
    module: &Module,
    func_symbols: &mut [Option<SymbolId>],
    data_symbols: &mut [Option<SymbolId>],
    target: SymbolRef,
) -> SymbolId {
    match target {
        SymbolRef::Func(func) => {
            *func_symbols[func.index()].get_or_insert_with(|| object.import(&module.funcs[func.index()].name, SymbolKind::Func))
        }
        SymbolRef::Data(data) => {
            let declared = &module.datas[data.index()];
            let kind = if declared.tls { SymbolKind::Tls } else { SymbolKind::Data };
            *data_symbols[data.index()].get_or_insert_with(|| object.import(&declared.name, kind))
        }
    }
}

struct Sections<'a> {
    merged: bool,
    text: Option<SectionId>,
    rodata: Option<SectionId>,
    data: Option<SectionId>,
    data_rel_ro: Option<SectionId>,
    bss: Option<SectionId>,
    tdata: Option<SectionId>,
    tbss: Option<SectionId>,
    except_table: Option<SectionId>,
    shared: Vec<(&'a str, SectionId)>,
}

impl<'a> Sections<'a> {
    fn new(merged: bool) -> Sections<'a> {
        Sections {
            merged,
            text: None,
            rodata: None,
            data: None,
            data_rel_ro: None,
            bss: None,
            tdata: None,
            tbss: None,
            except_table: None,
            shared: Vec::new(),
        }
    }

    fn slot_mut(&mut self, merged_name: &str) -> Option<&mut Option<SectionId>> {
        match merged_name {
            ".text" => Some(&mut self.text),
            ".rodata" => Some(&mut self.rodata),
            ".data" => Some(&mut self.data),
            ".data.rel.ro" => Some(&mut self.data_rel_ro),
            ".bss" => Some(&mut self.bss),
            ".tdata" => Some(&mut self.tdata),
            ".tbss" => Some(&mut self.tbss),
            ".gcc_except_table" => Some(&mut self.except_table),
            _ => None,
        }
    }

    fn get_prefixed(
        &mut self,
        object: &mut Object,
        merged_name: &'a str,
        prefix: &str,
        suffix: &str,
        kind: SectionKind,
        align: u64,
    ) -> SectionId {
        if !self.merged {
            return object.add_section_prefixed(prefix, suffix, kind, align);
        }
        self.get_merged(object, merged_name, kind, align)
    }

    fn get_named(&mut self, object: &mut Object, name: &'a str, kind: SectionKind, align: u64) -> SectionId {
        if !self.merged {
            return object.add_section(name, kind, align);
        }
        self.get_merged(object, name, kind, align)
    }

    fn get_merged(&mut self, object: &mut Object, merged_name: &'a str, kind: SectionKind, align: u64) -> SectionId {
        if let Some(slot) = self.slot_mut(merged_name) {
            if let Some(id) = *slot {
                let section = object.section_mut(id);
                section.align_bytes = section.align_bytes.max(align);
                return id;
            }
            let id = object.add_section(merged_name, kind, align);
            *slot = Some(id);
            return id;
        }
        for &(name, id) in &self.shared {
            if name == merged_name {
                let section = object.section_mut(id);
                section.align_bytes = section.align_bytes.max(align);
                return id;
            }
        }
        let id = object.add_section(merged_name, kind, align);
        self.shared.push((merged_name, id));
        id
    }
}

struct ExternTable<'a> {
    names: Vec<&'a str>,
    map: Option<HashMap<&'a str, usize, BuildHasherDefault<nanorust_object::FastHasher>>>,
}

impl<'a> ExternTable<'a> {
    fn new() -> ExternTable<'a> {
        ExternTable {
            names: Vec::new(),
            map: None,
        }
    }

    #[inline]
    fn insert(&mut self, name: &'a str) {
        if let Some(map) = self.map.as_mut() {
            if let std::collections::hash_map::Entry::Vacant(slot) = map.entry(name) {
                slot.insert(self.names.len());
                self.names.push(name);
            }
            return;
        }
        if self.names.contains(&name) {
            return;
        }
        self.names.push(name);
        if self.names.len() > EXTERN_LINEAR_MAX {
            let mut map: HashMap<&'a str, usize, BuildHasherDefault<nanorust_object::FastHasher>> = HashMap::default();
            map.reserve(self.names.len() * 2);
            for (index, &existing) in self.names.iter().enumerate() {
                map.insert(existing, index);
            }
            self.map = Some(map);
        }
    }

    #[inline]
    fn get(&self, name: &str) -> Option<usize> {
        if let Some(map) = self.map.as_ref() {
            map.get(name).copied()
        } else {
            self.names.iter().position(|&existing| existing == name)
        }
    }
}

enum CompiledSlice<'a> {
    Owned(Vec<Option<CompiledFunction>>),
    Borrowed(&'a [Option<CompiledFunction>]),
}

impl CompiledSlice<'_> {
    #[inline]
    fn slice(&self) -> &[Option<CompiledFunction>] {
        match self {
            CompiledSlice::Owned(vec) => vec.as_slice(),
            CompiledSlice::Borrowed(slice) => slice,
        }
    }

    #[inline]
    fn is_owned(&self) -> bool {
        matches!(self, CompiledSlice::Owned(_))
    }

    #[inline]
    fn take_code(&mut self, index: usize) -> Vec<u8> {
        match self {
            CompiledSlice::Owned(vec) => std::mem::take(&mut vec[index].as_mut().expect("compiled function").code),
            CompiledSlice::Borrowed(slice) => slice[index].as_ref().expect("compiled function").code.clone(),
        }
    }

    #[inline]
    fn take_cfi(&mut self, index: usize) -> Vec<(u32, Cfi)> {
        match self {
            CompiledSlice::Owned(vec) => std::mem::take(&mut vec[index].as_mut().expect("compiled function").cfi),
            CompiledSlice::Borrowed(slice) => slice[index].as_ref().expect("compiled function").cfi.clone(),
        }
    }
}

pub fn write_object_sections(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_with(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, false, &[])
}

pub fn write_object_owned_sections(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_extra(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(module, target, CompiledSlice::Owned(compiled), precompiled, merged, false, extra, 1)
}

pub fn write_object_owned_for_opt(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    opt: OptLevel,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(
        module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        merged,
        opt.is_optimized(),
        extra,
        1,
    )
}

pub fn write_object_extra(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(
        module,
        target,
        CompiledSlice::Borrowed(compiled),
        precompiled,
        merged,
        false,
        extra,
        1,
    )
}

pub fn write_object_for_opt(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    opt: OptLevel,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(
        module,
        target,
        CompiledSlice::Borrowed(compiled),
        precompiled,
        merged,
        opt.is_optimized(),
        extra,
        1,
    )
}

#[inline]
fn align_up_u64(value: u64, align: u64) -> u64 {
    debug_assert!(align.is_power_of_two());
    (value + (align - 1)) & !(align - 1)
}

struct SendMutPtr(*mut u8);
unsafe impl Send for SendMutPtr {}
unsafe impl Sync for SendMutPtr {}

impl SendMutPtr {
    #[inline]
    fn as_ptr(&self) -> *mut u8 {
        self.0
    }
}

const ICF_MAX_ROUNDS: usize = 4;
const ICF_STUB_MIN_BYTES: usize = 24;
const ICF_STUB_MIN_BYTES_COLD: usize = 12;
const ICF_STUB_MIN_BYTES_SIZE: usize = 8;

fn is_mergeable_cstring(bytes: &[u8]) -> bool {
    bytes.len() >= 2 && bytes.last() == Some(&0) && !bytes[..bytes.len() - 1].contains(&0)
}
const ICF_ALLOC_PREFIX: &str = "__nanorust_alloc.";
const ICF_EMPTY: u32 = u32::MAX;
const COPY_JOB_COMPILED: u32 = u32::MAX;
const COPY_JOB_STUB: u32 = u32::MAX - 1;
const X86_JMP_STUB: [u8; 5] = [0xe9, 0x00, 0x00, 0x00, 0x00];
const A64_B_STUB: [u8; 4] = 0x1400_0000u32.to_le_bytes();

fn indexed_name(prefix: &str, index: usize) -> String {
    let mut digits = [0u8; 20];
    let mut n = index;
    let mut pos = digits.len();
    loop {
        pos -= 1;
        digits[pos] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    let suffix = &digits[pos..];
    let mut out = String::with_capacity(prefix.len() + suffix.len());
    out.push_str(prefix);
    out.push_str(std::str::from_utf8(suffix).expect("ascii digits"));
    out
}

#[inline(always)]
fn icf_mix(state: u64, word: u64) -> u64 {
    (state.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95)
}

#[inline]
fn icf_hash_bytes(mut state: u64, bytes: &[u8]) -> u64 {
    state = icf_mix(state, bytes.len() as u64);
    let (chunks, tail) = bytes.as_chunks::<8>();
    for chunk in chunks {
        state = icf_mix(state, u64::from_le_bytes(*chunk));
    }
    if !tail.is_empty() {
        let mut word = [0u8; 8];
        word[..tail.len()].copy_from_slice(tail);
        state = icf_mix(state, u64::from_le_bytes(word));
    }
    state
}

#[inline(always)]
fn is_direct_branch_reloc(kind: RelocKind) -> bool {
    matches!(kind, RelocKind::X86Plt32 | RelocKind::A64Call26 | RelocKind::A64Jump26)
}

#[inline(always)]
fn is_self_branch_reloc(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::X86Plt32 | RelocKind::Pc32 | RelocKind::A64Call26 | RelocKind::A64Jump26
    )
}

#[inline(always)]
fn resolve_alias(aliases: &[u32], mut idx: usize) -> usize {
    while aliases[idx] as usize != idx {
        idx = aliases[idx] as usize;
    }
    idx
}

struct FlatIcfTable {
    heads: Vec<u32>,
    stamps: Vec<u32>,
    next: Vec<u32>,
    hashes: Vec<u64>,
    stamp: u32,
    mask: usize,
}

impl FlatIcfTable {
    const fn new() -> Self {
        Self {
            heads: Vec::new(),
            stamps: Vec::new(),
            next: Vec::new(),
            hashes: Vec::new(),
            stamp: 0,
            mask: 0,
        }
    }

    fn reset(&mut self, item_count: usize) {
        let cap = (item_count.saturating_mul(2).max(16)).next_power_of_two();
        if self.heads.len() < cap {
            self.heads.resize(cap, ICF_EMPTY);
            self.stamps.resize(cap, 0);
        }
        self.mask = cap - 1;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamps.fill(0);
            self.stamp = 1;
        }
        self.next.clear();
        self.next.resize(item_count, ICF_EMPTY);
        self.hashes.clear();
        self.hashes.resize(item_count, 0);
    }

    #[inline(always)]
    fn bucket_head(&self, hash: u64) -> u32 {
        let slot = (hash as usize) & self.mask;
        if self.stamps[slot] == self.stamp {
            self.heads[slot]
        } else {
            ICF_EMPTY
        }
    }

    #[inline(always)]
    fn insert(&mut self, index: u32, hash: u64) {
        let slot = (hash as usize) & self.mask;
        let prev = if self.stamps[slot] == self.stamp {
            self.heads[slot]
        } else {
            self.stamps[slot] = self.stamp;
            ICF_EMPTY
        };
        self.hashes[index as usize] = hash;
        self.next[index as usize] = prev;
        self.heads[slot] = index;
    }
}

struct IcfScratch {
    data_alias: Vec<u32>,
    func_alias: Vec<u32>,
    func_stub: Vec<u32>,
    func_addr_taken: Vec<bool>,
    data_extern_ref: Vec<bool>,
    local_aliases: Vec<Option<SymbolId>>,
    table: FlatIcfTable,
}

impl IcfScratch {
    const fn new() -> Self {
        Self {
            data_alias: Vec::new(),
            func_alias: Vec::new(),
            func_stub: Vec::new(),
            func_addr_taken: Vec::new(),
            data_extern_ref: Vec::new(),
            local_aliases: Vec::new(),
            table: FlatIcfTable::new(),
        }
    }
}

fn icf_hash_data(module: &Module, index: usize, func_alias: &[u32], data_alias: &[u32]) -> u64 {
    let data = &module.datas[index];
    let mut h = icf_mix(0x9e37_79b9_7f4a_7c15, u64::from(data.align));
    if let Some(DataInit::Bytes { bytes, relocs }) = &data.init {
        h = icf_hash_bytes(h, bytes);
        h = icf_mix(h, relocs.len() as u64);
        for reloc in relocs {
            h = icf_mix(h, u64::from(reloc.offset));
            h = icf_mix(h, reloc.addend as u64);
            match reloc.target {
                SymbolRef::Func(f) => {
                    h = icf_mix(h, (resolve_alias(func_alias, f.index()) as u64) << 1);
                }
                SymbolRef::Data(d) => {
                    h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 1) | 1);
                }
            }
        }
    }
    h
}

fn icf_datas_equal(module: &Module, a_idx: usize, b_idx: usize, func_alias: &[u32], data_alias: &[u32]) -> bool {
    let a = &module.datas[a_idx];
    let b = &module.datas[b_idx];
    if a.align != b.align {
        return false;
    }
    let (Some(DataInit::Bytes { bytes: ab, relocs: ar }), Some(DataInit::Bytes { bytes: bb, relocs: br })) = (&a.init, &b.init) else {
        return false;
    };
    if ab != bb || ar.len() != br.len() {
        return false;
    }
    for (x, y) in ar.iter().zip(br.iter()) {
        if x.offset != y.offset || x.addend != y.addend {
            return false;
        }
        let same = match (x.target, y.target) {
            (SymbolRef::Func(fx), SymbolRef::Func(fy)) => resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index()),
            (SymbolRef::Data(dx), SymbolRef::Data(dy)) => resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index()),
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

fn icf_hash_func(module: &Module, compiled: &[Option<CompiledFunction>], index: usize, func_alias: &[u32], data_alias: &[u32]) -> u64 {
    let code = compiled[index].as_ref().expect("compiled function");
    let mut h = icf_mix(0x517c_c1b7_2722_0a95, code.align);
    h = icf_mix(h, u64::from(module.funcs[index].cold));
    h = icf_hash_bytes(h, &code.code);
    h = icf_mix(h, code.relocs.len() as u64);
    for reloc in &code.relocs {
        h = icf_mix(h, reloc.offset);
        h = icf_mix(h, reloc.kind as u64);
        h = icf_mix(h, reloc.addend as u64);
        match &reloc.target {
            CodeTarget::Symbol(SymbolRef::Func(f)) => {
                if f.index() == index && is_self_branch_reloc(reloc.kind) {
                    h = icf_mix(h, u64::MAX - 3);
                } else {
                    h = icf_mix(h, (resolve_alias(func_alias, f.index()) as u64) << 2);
                }
            }
            CodeTarget::Symbol(SymbolRef::Data(d)) => {
                h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 2) | 1);
            }
            CodeTarget::Extern(name) => {
                h = icf_hash_bytes(icf_mix(h, 2), name.as_bytes());
            }
        }
    }
    h = icf_mix(h, code.cfi.len() as u64);
    h = icf_mix(h, code.call_sites.len() as u64);
    if let Some(personality) = &code.personality {
        match personality {
            CodeTarget::Symbol(SymbolRef::Func(f)) => {
                h = icf_mix(h, ((resolve_alias(func_alias, f.index()) as u64) << 2) | 3);
            }
            CodeTarget::Symbol(SymbolRef::Data(d)) => {
                h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 2) | 1);
            }
            CodeTarget::Extern(name) => {
                h = icf_hash_bytes(icf_mix(h, 5), name.as_bytes());
            }
        }
    }
    h
}

fn icf_funcs_equal(
    module: &Module,
    compiled: &[Option<CompiledFunction>],
    a_idx: usize,
    b_idx: usize,
    func_alias: &[u32],
    data_alias: &[u32],
) -> bool {
    if module.funcs[a_idx].cold != module.funcs[b_idx].cold {
        return false;
    }
    let a = compiled[a_idx].as_ref().expect("compiled function");
    let b = compiled[b_idx].as_ref().expect("compiled function");
    if a.align != b.align || a.code != b.code || a.relocs.len() != b.relocs.len() || a.cfi != b.cfi || a.call_sites != b.call_sites {
        return false;
    }
    let same_personality = match (&a.personality, &b.personality) {
        (None, None) => true,
        (Some(CodeTarget::Extern(x)), Some(CodeTarget::Extern(y))) => x == y,
        (Some(CodeTarget::Symbol(SymbolRef::Func(fx))), Some(CodeTarget::Symbol(SymbolRef::Func(fy)))) => {
            resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index())
        }
        (Some(CodeTarget::Symbol(SymbolRef::Data(dx))), Some(CodeTarget::Symbol(SymbolRef::Data(dy)))) => {
            resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index())
        }
        _ => false,
    };
    if !same_personality {
        return false;
    }
    for (x, y) in a.relocs.iter().zip(b.relocs.iter()) {
        if x.offset != y.offset || x.kind != y.kind || x.addend != y.addend {
            return false;
        }
        let same = match (&x.target, &y.target) {
            (CodeTarget::Extern(nx), CodeTarget::Extern(ny)) => nx == ny,
            (CodeTarget::Symbol(SymbolRef::Data(dx)), CodeTarget::Symbol(SymbolRef::Data(dy))) => {
                resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index())
            }
            (CodeTarget::Symbol(SymbolRef::Func(fx)), CodeTarget::Symbol(SymbolRef::Func(fy))) => {
                let x_self = fx.index() == a_idx && is_self_branch_reloc(x.kind);
                let y_self = fy.index() == b_idx && is_self_branch_reloc(y.kind);
                if x_self || y_self {
                    x_self && y_self
                } else {
                    resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index())
                }
            }
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

fn run_object_icf(
    icf: &mut IcfScratch,
    data_order: &[usize],
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
) {
    let n_funcs = module.funcs.len();
    let n_datas = module.datas.len();
    icf.func_alias.clear();
    icf.func_alias.reserve(n_funcs);
    for i in 0..n_funcs {
        icf.func_alias.push(i as u32);
    }
    icf.data_alias.clear();
    icf.data_alias.reserve(n_datas);
    for i in 0..n_datas {
        icf.data_alias.push(i as u32);
    }
    icf.func_stub.clear();
    icf.func_stub.resize(n_funcs, ICF_EMPTY);
    if n_funcs < 2 && n_datas < 2 {
        return;
    }

    icf.func_addr_taken.clear();
    icf.func_addr_taken.resize(n_funcs, false);
    icf.data_extern_ref.clear();
    icf.data_extern_ref.resize(n_datas, false);

    let mut externs = ExternTable::new();
    for code in compiled.iter().flatten() {
        for reloc in &code.relocs {
            match &reloc.target {
                CodeTarget::Symbol(SymbolRef::Func(f)) => {
                    if !is_direct_branch_reloc(reloc.kind) {
                        icf.func_addr_taken[f.index()] = true;
                    }
                }
                CodeTarget::Extern(name) => externs.insert(name.as_str()),
                _ => {}
            }
        }
        if let Some(personality) = &code.personality {
            match personality {
                CodeTarget::Symbol(SymbolRef::Func(f)) => icf.func_addr_taken[f.index()] = true,
                CodeTarget::Extern(name) => externs.insert(name.as_str()),
                _ => {}
            }
        }
    }
    for (name, helper) in precompiled {
        externs.insert(name.as_str());
        for reloc in &helper.relocs {
            externs.insert(reloc.symbol.as_str());
        }
    }
    for data in &module.datas {
        match &data.init {
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs {
                    if let SymbolRef::Func(f) = reloc.target {
                        icf.func_addr_taken[f.index()] = true;
                    }
                }
            }
            Some(DataInit::Alias(target)) => {
                let resolved = module.resolve_data_alias(*target);
                if resolved.index() < n_datas {
                    icf.data_extern_ref[resolved.index()] = true;
                }
            }
            _ => {}
        }
    }
    if !externs.names.is_empty() {
        for (i, func) in module.funcs.iter().enumerate() {
            if externs.get(&func.name).is_some() {
                icf.func_addr_taken[i] = true;
            }
        }
        for (i, data) in module.datas.iter().enumerate() {
            if externs.get(&data.name).is_some() {
                icf.data_extern_ref[i] = true;
            }
        }
    }

    let can_elim_data = |d: usize, ext_ref: bool| -> bool {
        let data = &module.datas[d];
        !ext_ref
            && data.linkage == Linkage::Local
            && !data.mutable
            && !data.tls
            && data.section.is_none()
            && data.name.starts_with(ICF_ALLOC_PREFIX)
            && matches!(data.init, Some(DataInit::Bytes { .. }))
    };

    for _round in 0..ICF_MAX_ROUNDS {
        let mut merged = 0usize;

        if n_datas >= 2 {
            icf.table.reset(n_datas);
            for &d in data_order {
                if icf.data_alias[d] as usize != d {
                    continue;
                }
                let data = &module.datas[d];
                if data.mutable || data.tls || data.section.is_some() {
                    continue;
                }
                if !matches!(data.init, Some(DataInit::Bytes { .. })) {
                    continue;
                }
                let elim = can_elim_data(d, icf.data_extern_ref[d]);
                let hash = icf_hash_data(module, d, &icf.func_alias, &icf.data_alias);
                let mut matched = ICF_EMPTY;
                let mut cur = icf.table.bucket_head(hash);
                while cur != ICF_EMPTY {
                    if icf.table.hashes[cur as usize] == hash && icf_datas_equal(module, cur as usize, d, &icf.func_alias, &icf.data_alias)
                    {
                        matched = cur;
                        break;
                    }
                    cur = icf.table.next[cur as usize];
                }
                if matched != ICF_EMPTY {
                    let rep = matched as usize;
                    if elim && module.datas[rep].linkage != Linkage::Weak {
                        icf.data_alias[d] = rep as u32;
                        merged += 1;
                        continue;
                    }
                    if can_elim_data(rep, icf.data_extern_ref[rep]) && data.linkage != Linkage::Weak {
                        icf.data_alias[rep] = d as u32;
                        merged += 1;
                    }
                }
                if data.linkage != Linkage::Weak {
                    icf.table.insert(d as u32, hash);
                }
            }
            if merged > 0 {
                for d in 0..n_datas {
                    icf.data_alias[d] = resolve_alias(&icf.data_alias, d) as u32;
                }
            }
        }

        if n_funcs >= 2 {
            let mut func_merged = 0usize;
            icf.table.reset(n_funcs);
            for f in 0..n_funcs {
                if icf.func_alias[f] as usize != f {
                    continue;
                }
                let Some(code) = compiled[f].as_ref() else {
                    continue;
                };
                if code.code.is_empty() {
                    continue;
                }
                let func = &module.funcs[f];
                let elim = func.linkage == Linkage::Local && !icf.func_addr_taken[f];
                let hash = icf_hash_func(module, compiled, f, &icf.func_alias, &icf.data_alias);
                let mut matched = ICF_EMPTY;
                let mut cur = icf.table.bucket_head(hash);
                while cur != ICF_EMPTY {
                    let r = cur as usize;
                    if icf.func_alias[r] as usize == r
                        && icf.table.hashes[r] == hash
                        && icf_funcs_equal(module, compiled, r, f, &icf.func_alias, &icf.data_alias)
                    {
                        matched = cur;
                        break;
                    }
                    cur = icf.table.next[r];
                }
                if matched != ICF_EMPTY {
                    let rep = matched as usize;
                    if elim && module.funcs[rep].linkage != Linkage::Weak {
                        icf.func_alias[f] = rep as u32;
                        func_merged += 1;
                        continue;
                    }
                    if module.funcs[rep].linkage == Linkage::Local && !icf.func_addr_taken[rep] && func.linkage != Linkage::Weak {
                        icf.func_alias[rep] = f as u32;
                        func_merged += 1;
                    }
                }
                if func.linkage != Linkage::Weak {
                    icf.table.insert(f as u32, hash);
                }
            }
            if func_merged > 0 {
                merged += func_merged;
                for f in 0..n_funcs {
                    icf.func_alias[f] = resolve_alias(&icf.func_alias, f) as u32;
                }
            }
        }

        if merged == 0 {
            break;
        }
    }

    if n_funcs >= 2 {
        let is_elf = target.format() == nanorust_object::Format::Elf;
        icf.table.reset(n_funcs);
        for f in 0..n_funcs {
            if icf.func_alias[f] as usize != f {
                continue;
            }
            let Some(code) = compiled[f].as_ref() else {
                continue;
            };
            let func = &module.funcs[f];
            let min_bytes = if code.align <= COMPACT_FUNCTION_ALIGN_AARCH64 {
                ICF_STUB_MIN_BYTES_SIZE
            } else if func.cold {
                ICF_STUB_MIN_BYTES_COLD
            } else {
                ICF_STUB_MIN_BYTES
            };
            if code.code.len() < min_bytes {
                continue;
            }
            let hash = icf_hash_func(module, compiled, f, &icf.func_alias, &icf.data_alias);
            let mut matched = ICF_EMPTY;
            let mut cur = icf.table.bucket_head(hash);
            while cur != ICF_EMPTY {
                let r = cur as usize;
                if icf.table.hashes[r] == hash && icf_funcs_equal(module, compiled, r, f, &icf.func_alias, &icf.data_alias) {
                    matched = cur;
                    break;
                }
                cur = icf.table.next[r];
            }
            if matched != ICF_EMPTY {
                let rep = matched as usize;
                let rep_fn = &module.funcs[rep];
                let rep_ok = rep_fn.linkage != Linkage::Weak
                    && (is_elf || rep_fn.linkage == Linkage::Local || rep_fn.visibility == Visibility::Hidden);
                if rep_ok {
                    icf.func_stub[f] = rep as u32;
                    continue;
                }
            }
            let can_be_rep =
                func.linkage != Linkage::Weak && (is_elf || func.linkage == Linkage::Local || func.visibility == Visibility::Hidden);
            if can_be_rep {
                icf.table.insert(f as u32, hash);
            }
        }
    }
}

struct ObjectScratch {
    object: Option<Object>,
    func_symbols: Vec<Option<SymbolId>>,
    func_sections: Vec<Option<(SectionId, u64, u64)>>,
    copy_jobs: Vec<(usize, u32, usize)>,
    data_order: Vec<usize>,
    data_symbols: Vec<Option<SymbolId>>,
    data_sections: Vec<Option<(SectionId, u64)>>,
    matched: Vec<Option<SymbolId>>,
    extern_symbols: Vec<SymbolId>,
    personalities: Vec<Option<SymbolId>>,
    icf: IcfScratch,
}

impl ObjectScratch {
    const fn new() -> Self {
        Self {
            object: None,
            func_symbols: Vec::new(),
            func_sections: Vec::new(),
            copy_jobs: Vec::new(),
            data_order: Vec::new(),
            data_symbols: Vec::new(),
            data_sections: Vec::new(),
            matched: Vec::new(),
            extern_symbols: Vec::new(),
            personalities: Vec::new(),
            icf: IcfScratch::new(),
        }
    }
}

thread_local! {
    static OBJECT_SCRATCH: std::cell::RefCell<ObjectScratch> = const { std::cell::RefCell::new(ObjectScratch::new()) };
}

#[allow(clippy::too_many_arguments)]
fn write_object_core(
    module: &Module,
    target: Target,
    compiled: CompiledSlice<'_>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    merge_strings: bool,
    extra: &[(&str, &[u8])],
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    OBJECT_SCRATCH.with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            write_object_with_scratch(
                &mut scratch,
                module,
                target,
                compiled,
                precompiled,
                merged,
                merge_strings,
                extra,
                threads,
            )
        } else {
            let mut scratch = ObjectScratch::new();
            write_object_with_scratch(
                &mut scratch,
                module,
                target,
                compiled,
                precompiled,
                merged,
                merge_strings,
                extra,
                threads,
            )
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn write_object_with_scratch(
    scratch: &mut ObjectScratch,
    module: &Module,
    target: Target,
    mut compiled: CompiledSlice<'_>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    merge_strings: bool,
    extra: &[(&str, &[u8])],
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    assert!(compiled.slice().len() == module.funcs.len(), "one compile result per function");
    let data_order = &mut scratch.data_order;
    data_order.clear();
    data_order.extend(0..module.datas.len());
    data_order.sort_by_key(|&index| {
        let data = &module.datas[index];
        (data.section.is_none() && data.name.starts_with(ICF_ALLOC_PREFIX)).then_some(data.name.as_str())
    });
    run_object_icf(&mut scratch.icf, data_order, module, target, compiled.slice(), precompiled);
    let local_branches = target.arch() == nanorust_object::Arch::X86_64;
    let is_elf = target.format() == nanorust_object::Format::Elf;
    let stub_bytes: &[u8] = if local_branches { &X86_JMP_STUB } else { &A64_B_STUB };
    let stub_align: u64 = if local_branches { 1 } else { 4 };
    let mut object = match scratch.object.take() {
        Some(mut obj) => {
            obj.clear_for_target(target);
            obj
        }
        None => Object::new(target),
    };
    let defined = module.funcs.len() + module.datas.len();
    let section_cap = if merged {
        8 + extra.len() + OBJECT_RESERVE_SLACK
    } else {
        defined + extra.len() + OBJECT_RESERVE_SLACK
    };
    object.reserve(section_cap, defined + OBJECT_RESERVE_SLACK);
    object.reserve_frames(module.funcs.len());
    let mut sections = Sections::new(merged);
    scratch.func_symbols.clear();
    scratch.func_symbols.reserve(module.funcs.len());
    scratch.func_sections.clear();
    scratch.func_sections.reserve(module.funcs.len());
    let mut precompiled_sections: Vec<(SectionId, u64, &Precompiled)> = if precompiled.is_empty() {
        Vec::new()
    } else {
        Vec::with_capacity(precompiled.len())
    };
    let mut precompiled_symbols: BTreeMap<&str, SymbolId> = BTreeMap::new();
    let take_owned = compiled.is_owned();
    let mut any_cfi = false;
    let mut any_relocs = false;

    if merged {
        let mut text_section: Option<SectionId> = None;
        let mut cursor = 0u64;
        let mut max_align = 1u64;
        let mut total_relocs = 0usize;
        scratch.copy_jobs.clear();
        scratch.copy_jobs.reserve(module.funcs.len());
        for (index, function) in module.funcs.iter().enumerate() {
            if scratch.icf.func_alias[index] as usize != index {
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            }
            if scratch.icf.func_stub[index] != ICF_EMPTY {
                let align = compiled.slice()[index]
                    .as_ref()
                    .map_or(stub_align, |code| stub_align.max(code.align));
                if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                    return Err(BackendError::BadCode {
                        symbol: function.name.clone(),
                        what: format!("alignment {align}"),
                    });
                }
                let code_len = stub_bytes.len() as u64;
                any_relocs = true;
                total_relocs += 1;
                let section = match text_section {
                    Some(id) => id,
                    None => {
                        let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                        text_section = Some(id);
                        id
                    }
                };
                max_align = max_align.max(align);
                let offset = align_up_u64(cursor, align);
                cursor = offset + code_len;
                let symbol = object.define(
                    &function.name,
                    binding(function.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    code_len,
                );
                object.symbol_mut(symbol).visibility = visibility(function.visibility);
                scratch.copy_jobs.push((index, COPY_JOB_STUB, offset as usize));
                scratch.func_symbols.push(Some(symbol));
                scratch.func_sections.push(Some((section, offset, code_len)));
                continue;
            }
            let Some(code) = compiled.slice()[index].as_ref() else {
                if !precompiled.is_empty()
                    && let Some(helper) = precompiled.get(&function.name)
                {
                    assert!(function.body.is_none(), "precompiled functions are declared without a body");
                    assert!(helper.linkage != Linkage::Import, "precompiled functions are definitions");
                    let section = match text_section {
                        Some(id) => id,
                        None => {
                            let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, 16);
                            text_section = Some(id);
                            id
                        }
                    };
                    max_align = max_align.max(16);
                    let offset = align_up_u64(cursor, 16);
                    cursor = offset + helper.code.len() as u64;
                    if !helper.relocs.is_empty() {
                        any_relocs = true;
                        total_relocs += helper.relocs.len();
                    }
                    let symbol = if helper.symbols.is_empty() {
                        let symbol = object.define(
                            &function.name,
                            binding(helper.linkage),
                            SymbolKind::Func,
                            section,
                            offset,
                            helper.code.len() as u64,
                        );
                        object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                        Some(symbol)
                    } else {
                        for extra in &helper.symbols {
                            let sym = object.define(
                                &extra.name,
                                binding(extra.linkage),
                                SymbolKind::Func,
                                section,
                                offset + extra.offset,
                                extra.size,
                            );
                            object.symbol_mut(sym).visibility = visibility(extra.visibility);
                            precompiled_symbols.insert(extra.name.as_str(), sym);
                        }
                        None
                    };
                    let pre_idx = precompiled_sections.len() as u32;
                    precompiled_sections.push((section, offset, helper));
                    scratch.copy_jobs.push((index, pre_idx, offset as usize));
                    scratch.func_symbols.push(symbol);
                    scratch.func_sections.push(None);
                    continue;
                }
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            };
            let align = code.align;
            if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                return Err(BackendError::BadCode {
                    symbol: function.name.clone(),
                    what: format!("alignment {align}"),
                });
            }
            let code_len = code.code.len() as u64;
            if !code.cfi.is_empty() {
                any_cfi = true;
            }
            if !code.relocs.is_empty() {
                any_relocs = true;
                total_relocs += code.relocs.len();
            }
            let section = match text_section {
                Some(id) => id,
                None => {
                    let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                    text_section = Some(id);
                    id
                }
            };
            max_align = max_align.max(align);
            let offset = align_up_u64(cursor, align);
            cursor = offset + code_len;
            let symbol = object.define(
                &function.name,
                binding(function.linkage),
                SymbolKind::Func,
                section,
                offset,
                code_len,
            );
            object.symbol_mut(symbol).visibility = visibility(function.visibility);
            scratch.copy_jobs.push((index, COPY_JOB_COMPILED, offset as usize));
            scratch.func_symbols.push(Some(symbol));
            scratch.func_sections.push(Some((section, offset, code_len)));
        }
        if let Some(section) = text_section {
            let total_text = cursor as usize;
            let fill = if local_branches { 0xccu8 } else { 0u8 };
            let sec = object.section_mut(section);
            sec.align_bytes = sec.align_bytes.max(max_align);
            sec.relocations.reserve(total_relocs);
            sec.bytes.resize(total_text, fill);
            if threads > 1 && total_text >= PARALLEL_TEXT_MIN_BYTES && scratch.copy_jobs.len() >= 16 {
                let dst = SendMutPtr(sec.bytes.as_mut_ptr());
                let compiled_slice = compiled.slice();
                let pre_slice = precompiled_sections.as_slice();
                let jobs = scratch.copy_jobs.as_slice();
                let workers = threads.min(jobs.len().div_ceil(16)).max(1);
                let run_copy = |worker_id: usize, _: bool| {
                    let per = jobs.len().div_ceil(workers);
                    let start = worker_id * per;
                    let end = (start + per).min(jobs.len());
                    for &(index, pre_idx, offset) in &jobs[start..end] {
                        let src = if pre_idx == COPY_JOB_STUB {
                            stub_bytes
                        } else if pre_idx != COPY_JOB_COMPILED {
                            pre_slice[pre_idx as usize].2.code.as_slice()
                        } else {
                            compiled_slice[index].as_ref().expect("compiled function").code.as_slice()
                        };
                        if !src.is_empty() {
                            unsafe {
                                std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr().add(offset), src.len());
                            }
                        }
                    }
                };
                worker_pool().run_scoped(workers, &run_copy);
            } else {
                let compiled_slice = compiled.slice();
                for &(index, pre_idx, offset) in &scratch.copy_jobs {
                    let src = if pre_idx == COPY_JOB_STUB {
                        stub_bytes
                    } else if pre_idx != COPY_JOB_COMPILED {
                        precompiled_sections[pre_idx as usize].2.code.as_slice()
                    } else {
                        compiled_slice[index].as_ref().expect("compiled function").code.as_slice()
                    };
                    if !src.is_empty() {
                        sec.bytes[offset..offset + src.len()].copy_from_slice(src);
                    }
                }
            }
        }
    } else {
        for (index, function) in module.funcs.iter().enumerate() {
            if scratch.icf.func_alias[index] as usize != index {
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            }
            if scratch.icf.func_stub[index] != ICF_EMPTY {
                let align = compiled.slice()[index]
                    .as_ref()
                    .map_or(stub_align, |code| stub_align.max(code.align));
                if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                    return Err(BackendError::BadCode {
                        symbol: function.name.clone(),
                        what: format!("alignment {align}"),
                    });
                }
                let code_len = stub_bytes.len() as u64;
                any_relocs = true;
                let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                let offset = object.append(section, stub_bytes, align);
                let symbol = object.define(
                    &function.name,
                    binding(function.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    code_len,
                );
                object.symbol_mut(symbol).visibility = visibility(function.visibility);
                scratch.func_symbols.push(Some(symbol));
                scratch.func_sections.push(Some((section, offset, code_len)));
                continue;
            }
            let Some(code) = compiled.slice()[index].as_ref() else {
                if !precompiled.is_empty()
                    && let Some(helper) = precompiled.get(&function.name)
                {
                    assert!(function.body.is_none(), "precompiled functions are declared without a body");
                    let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, 16);
                    let offset = object.append(section, &helper.code, 16);
                    assert!(helper.linkage != Linkage::Import, "precompiled functions are definitions");
                    let symbol = if helper.symbols.is_empty() {
                        let symbol = object.define(
                            &function.name,
                            binding(helper.linkage),
                            SymbolKind::Func,
                            section,
                            offset,
                            helper.code.len() as u64,
                        );
                        object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                        Some(symbol)
                    } else {
                        for extra in &helper.symbols {
                            let sym = object.define(
                                &extra.name,
                                binding(extra.linkage),
                                SymbolKind::Func,
                                section,
                                offset + extra.offset,
                                extra.size,
                            );
                            object.symbol_mut(sym).visibility = visibility(extra.visibility);
                            precompiled_symbols.insert(extra.name.as_str(), sym);
                        }
                        None
                    };
                    if !helper.relocs.is_empty() {
                        any_relocs = true;
                    }
                    precompiled_sections.push((section, offset, helper));
                    scratch.func_symbols.push(symbol);
                    scratch.func_sections.push(None);
                    continue;
                }
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            };
            let align = code.align;
            if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                return Err(BackendError::BadCode {
                    symbol: function.name.clone(),
                    what: format!("alignment {align}"),
                });
            }
            let code_len = code.code.len() as u64;
            if !code.cfi.is_empty() {
                any_cfi = true;
            }
            if !code.relocs.is_empty() {
                any_relocs = true;
            }
            let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
            let offset = if take_owned && object.section(section).bytes.is_empty() {
                let sec = object.section_mut(section);
                sec.align_bytes = sec.align_bytes.max(align);
                sec.bytes = compiled.take_code(index);
                0
            } else {
                let bytes = &compiled.slice()[index].as_ref().expect("compiled function").code;
                object.append(section, bytes, align)
            };
            let symbol = object.define(
                &function.name,
                binding(function.linkage),
                SymbolKind::Func,
                section,
                offset,
                code_len,
            );
            object.symbol_mut(symbol).visibility = visibility(function.visibility);
            scratch.func_symbols.push(Some(symbol));
            scratch.func_sections.push(Some((section, offset, code_len)));
        }
    }
    if !precompiled_symbols.is_empty() {
        for (index, function) in module.funcs.iter().enumerate() {
            if scratch.func_symbols[index].is_none()
                && let Some(&symbol) = precompiled_symbols.get(function.name.as_str())
            {
                scratch.func_symbols[index] = Some(symbol);
            }
        }
    }

    scratch.data_symbols.clear();
    scratch.data_symbols.resize(module.datas.len(), None);
    scratch.data_sections.clear();
    scratch.data_sections.resize(module.datas.len(), None);
    let mut has_data_aliases = false;
    for &index in data_order.iter() {
        let data = &module.datas[index];
        if scratch.icf.data_alias[index] as usize != index {
            continue;
        }
        let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
        let Some(init) = &data.init else {
            continue;
        };
        if matches!(init, DataInit::Alias(_)) {
            has_data_aliases = true;
            continue;
        }
        let align = u64::from(data.align);
        let (prefix, section_kind) = match (init, data.tls, data.mutable) {
            (DataInit::Zeros(_), true, _) => (".tbss", SectionKind::TlsZeroFill),
            (DataInit::Bytes { .. }, true, _) => (".tdata", SectionKind::TlsData),
            (DataInit::Zeros(_), false, true) => (".bss", SectionKind::ZeroFill),
            (DataInit::Zeros(_), false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Bytes { .. }, false, true) => (".data", SectionKind::Data),
            (DataInit::Bytes { relocs, .. }, false, false) if !relocs.is_empty() => (".data.rel.ro", SectionKind::ReadOnlyRelocated),
            (DataInit::Bytes { bytes, .. }, false, false)
                if merge_strings
                    && is_elf
                    && data.section.is_none()
                    && data.linkage == Linkage::Local
                    && data.align <= 1
                    && data.name.starts_with(ICF_ALLOC_PREFIX)
                    && is_mergeable_cstring(bytes) =>
            {
                (".rodata.str1.1", SectionKind::ReadOnlyStrings)
            }
            (DataInit::Bytes { .. }, false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Alias(_), _, _) => unreachable!(),
        };
        let custom = data.section.as_deref();
        let section_kind = match custom {
            None => section_kind,
            Some(name) if name == ".init_array" || name.starts_with(".init_array.") => SectionKind::InitArray,
            Some(name) if name == ".fini_array" || name.starts_with(".fini_array.") => SectionKind::FiniArray,
            Some(name) if name.contains("__mod_init_func") => SectionKind::InitArray,
            Some(name) if name.contains("__mod_term_func") => SectionKind::FiniArray,
            Some(name) if section_kind.is_zero_fill() => {
                if custom_section_is_zero_fill(target, name) {
                    section_kind
                } else if data.tls {
                    SectionKind::TlsData
                } else {
                    SectionKind::Data
                }
            }
            Some(_) => section_kind,
        };
        let section = match custom {
            None => sections.get_prefixed(&mut object, prefix, prefix, &data.name, section_kind, align),
            Some(name) => sections.get_named(&mut object, name, section_kind, align),
        };
        let offset = match init {
            DataInit::Zeros(size) if section_kind.is_zero_fill() => object.reserve_zero_fill(section, *size, align),
            DataInit::Zeros(size) => object.append_zeros(section, *size, align),
            DataInit::Bytes { bytes, .. } => object.append(section, bytes, align),
            DataInit::Alias(_) => unreachable!(),
        };
        let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, init.size());
        object.symbol_mut(symbol).visibility = visibility(data.visibility);
        scratch.data_symbols[index] = Some(symbol);
        scratch.data_sections[index] = Some((section, offset));
    }
    if has_data_aliases {
        for &index in data_order.iter() {
            let data = &module.datas[index];
            if !matches!(data.init, Some(DataInit::Alias(_))) {
                continue;
            }
            let target = module.resolve_data_alias(nanorust_ir::DataId::new(index));
            let canon = scratch.icf.data_alias[target.index()] as usize;
            let Some((section, offset)) = scratch.data_sections[canon] else {
                continue;
            };
            let size = module.datas[canon].init.as_ref().map_or(0, DataInit::size);
            let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
            let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, size);
            object.symbol_mut(symbol).visibility = visibility(data.visibility);
            scratch.data_symbols[index] = Some(symbol);
            scratch.data_sections[index] = Some((section, offset));
        }
    }

    let mut externs = ExternTable::new();
    if any_relocs || any_cfi {
        for (index, code) in compiled.slice().iter().enumerate() {
            if scratch.icf.func_alias[index] as usize != index || scratch.icf.func_stub[index] != ICF_EMPTY {
                continue;
            }
            let Some(code) = code.as_ref() else {
                continue;
            };
            for reloc in &code.relocs {
                if let CodeTarget::Extern(name) = &reloc.target {
                    externs.insert(name.as_str());
                }
            }
            if !code.cfi.is_empty()
                && let Some(CodeTarget::Extern(name)) = &code.personality
            {
                externs.insert(name.as_str());
            }
        }
        for (_, _, helper) in &precompiled_sections {
            for reloc in &helper.relocs {
                externs.insert(reloc.symbol.as_str());
            }
        }
    }
    scratch.extern_symbols.clear();
    if !externs.names.is_empty() {
        let mut lengths = [0u64; EXTERN_LENGTH_WORDS];
        let mut long_names = false;
        for name in &externs.names {
            match lengths.get_mut(name.len() / 64) {
                Some(word) => *word |= 1 << (name.len() % 64),
                None => long_names = true,
            }
        }
        let may_extern = |name: &str| {
            lengths
                .get(name.len() / 64)
                .map_or(long_names, |word| word >> (name.len() % 64) & 1 != 0)
        };
        scratch.matched.clear();
        scratch.matched.resize(externs.names.len(), None);
        let functions = module
            .funcs
            .iter()
            .map(|function| function.name.as_str())
            .zip(scratch.func_symbols.iter());
        let statics = module.datas.iter().map(|data| data.name.as_str()).zip(scratch.data_symbols.iter());
        for (name, symbol) in functions.chain(statics) {
            let Some(symbol) = *symbol else {
                continue;
            };
            if !may_extern(name) {
                continue;
            }
            if let Some(at) = externs.get(name) {
                scratch.matched[at] = scratch.matched[at].or(Some(symbol));
            }
        }
        for (&name, &symbol) in &precompiled_symbols {
            if !may_extern(name) {
                continue;
            }
            if let Some(at) = externs.get(name) {
                scratch.matched[at] = scratch.matched[at].or(Some(symbol));
            }
        }
        scratch.extern_symbols.reserve(externs.names.len());
        for (name, found) in externs.names.iter().zip(&scratch.matched) {
            scratch
                .extern_symbols
                .push(found.unwrap_or_else(|| object.import(name, SymbolKind::Func)));
        }
    }

    for (section, base, helper) in precompiled_sections {
        for reloc in &helper.relocs {
            assert!(reloc.offset + 4 <= helper.code.len() as u64);
            let symbol = scratch.extern_symbols[externs.get(reloc.symbol.as_str()).expect("precompiled extern")];
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol,
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }

    let remap_symbol = |target: SymbolRef, func_alias: &[u32], data_alias: &[u32]| -> SymbolRef {
        match target {
            SymbolRef::Func(f) => SymbolRef::Func(FuncId(func_alias[f.index()])),
            SymbolRef::Data(d) => SymbolRef::Data(nanorust_ir::DataId(data_alias[d.index()])),
        }
    };

    let skip_merged_addend = merged && local_branches && nanorust_sim_core::armed(nanorust_sim_core::Canary::MergedBranchSkipsAddend);

    scratch.icf.local_aliases.clear();
    if any_relocs {
        for (index, code) in compiled.slice().iter().enumerate() {
            let Some((section, base, _)) = scratch.func_sections[index] else {
                continue;
            };
            let stub_rep = scratch.icf.func_stub[index];
            if stub_rep != ICF_EMPTY {
                let rep = stub_rep as usize;
                if local_branches {
                    if merged
                        && let Some((callee_section, callee_base, _)) = scratch.func_sections[rep]
                        && callee_section == section
                        && let Ok(value) = i32::try_from(callee_base as i64 - 4 - (base + 1) as i64)
                    {
                        let at = (base + 1) as usize;
                        let value = if skip_merged_addend { value + 4 } else { value };
                        object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                        continue;
                    }
                    let (symbol, kind) = if is_elf {
                        let sym = if module.funcs[rep].linkage == Linkage::Local {
                            scratch.func_symbols[rep].expect("stub target defined")
                        } else {
                            if scratch.icf.local_aliases.is_empty() {
                                scratch.icf.local_aliases.resize(module.funcs.len(), None);
                            }
                            *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                                let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                                object.define_owned(indexed_name(".L__icf.", rep), Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                            })
                        };
                        (sym, RelocKind::Pc32)
                    } else {
                        (scratch.func_symbols[rep].expect("stub target defined"), RelocKind::X86Plt32)
                    };
                    object.add_relocation(
                        section,
                        Relocation {
                            offset_bytes: base + 1,
                            symbol,
                            addend: -4,
                            kind,
                        },
                    );
                } else {
                    let symbol = if is_elf && module.funcs[rep].linkage != Linkage::Local {
                        if scratch.icf.local_aliases.is_empty() {
                            scratch.icf.local_aliases.resize(module.funcs.len(), None);
                        }
                        *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                            let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                            object.define_owned(indexed_name(".L__icf.", rep), Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                        })
                    } else {
                        scratch.func_symbols[rep].expect("stub target defined")
                    };
                    object.add_relocation(
                        section,
                        Relocation {
                            offset_bytes: base,
                            symbol,
                            addend: 0,
                            kind: RelocKind::A64Jump26,
                        },
                    );
                }
                continue;
            }
            let Some(code) = code.as_ref() else {
                continue;
            };
            if code.relocs.is_empty() {
                continue;
            }
            if !merged {
                object.section_mut(section).relocations.reserve(code.relocs.len());
            }
            for reloc in &code.relocs {
                if matches!(reloc.kind, RelocKind::X86Plt32 | RelocKind::A64Call26 | RelocKind::A64Jump26)
                    && let CodeTarget::Symbol(SymbolRef::Func(raw_callee)) = reloc.target
                {
                    let alias = scratch.icf.func_alias[raw_callee.index()] as usize;
                    let stub_rep = scratch.icf.func_stub[alias];
                    if stub_rep != ICF_EMPTY && module.funcs[alias].linkage != Linkage::Weak {
                        let rep = stub_rep as usize;
                        if merged
                            && local_branches
                            && reloc.kind == RelocKind::X86Plt32
                            && let Some((callee_section, callee_base, _)) = scratch.func_sections[rep]
                            && callee_section == section
                            && let Ok(value) = i32::try_from(callee_base as i64 + reloc.addend - (base + reloc.offset) as i64)
                        {
                            let at = (base + reloc.offset) as usize;
                            let value = if skip_merged_addend { value - reloc.addend as i32 } else { value };
                            object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                            continue;
                        }
                        let symbol = if is_elf && module.funcs[rep].linkage != Linkage::Local {
                            if scratch.icf.local_aliases.is_empty() {
                                scratch.icf.local_aliases.resize(module.funcs.len(), None);
                            }
                            *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                                let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                                object.define_owned(indexed_name(".L__icf.", rep), Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                            })
                        } else {
                            scratch.func_symbols[rep].expect("stub target defined")
                        };
                        let kind = if is_elf && reloc.kind == RelocKind::X86Plt32 && module.funcs[rep].linkage != Linkage::Local {
                            RelocKind::Pc32
                        } else {
                            reloc.kind
                        };
                        object.add_relocation(
                            section,
                            Relocation {
                                offset_bytes: base + reloc.offset,
                                symbol,
                                addend: reloc.addend,
                                kind,
                            },
                        );
                        continue;
                    }
                }
                if merged
                    && local_branches
                    && matches!(reloc.kind, RelocKind::X86Plt32 | RelocKind::Pc32)
                    && let CodeTarget::Symbol(SymbolRef::Func(callee)) = reloc.target
                    && let callee = FuncId(scratch.icf.func_alias[callee.index()])
                    && module.funcs[callee.index()].linkage == Linkage::Local
                    && let Some((callee_section, callee_base, _)) = scratch.func_sections[callee.index()]
                    && callee_section == section
                    && let Ok(value) = i32::try_from(callee_base as i64 + reloc.addend - (base + reloc.offset) as i64)
                {
                    let at = (base + reloc.offset) as usize;
                    let value = if skip_merged_addend { value - reloc.addend as i32 } else { value };
                    object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                    continue;
                }
                let symbol = match &reloc.target {
                    CodeTarget::Symbol(target) => {
                        let mapped = remap_symbol(*target, &scratch.icf.func_alias, &scratch.icf.data_alias);
                        resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped)
                    }
                    CodeTarget::Extern(name) => scratch.extern_symbols[externs.get(name.as_str()).expect("code extern")],
                };
                let relocation = Relocation {
                    offset_bytes: base + reloc.offset,
                    symbol,
                    addend: reloc.addend,
                    kind: reloc.kind,
                };
                object.add_relocation(section, relocation);
            }
        }
    }

    if any_cfi {
        scratch.personalities.clear();
        scratch.personalities.reserve(compiled.slice().len());
        for (index, code) in compiled.slice().iter().enumerate() {
            if scratch.icf.func_alias[index] as usize != index || scratch.icf.func_stub[index] != ICF_EMPTY {
                scratch.personalities.push(None);
                continue;
            }
            let personality = code.as_ref().and_then(|code| {
                if code.cfi.is_empty() {
                    return None;
                }
                code.personality.as_ref().map(|target| match target {
                    CodeTarget::Symbol(target) => {
                        let mapped = remap_symbol(*target, &scratch.icf.func_alias, &scratch.icf.data_alias);
                        resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped)
                    }
                    CodeTarget::Extern(name) => scratch.extern_symbols[externs.get(name.as_str()).expect("personality extern")],
                })
            });
            scratch.personalities.push(personality);
        }
        drop(externs);
        for index in 0..compiled.slice().len() {
            if scratch.icf.func_alias[index] as usize != index || scratch.icf.func_stub[index] != ICF_EMPTY {
                continue;
            }
            let Some((_, _, code_len)) = scratch.func_sections[index] else {
                continue;
            };
            let (has_cfi, has_call_sites) = match compiled.slice()[index].as_ref() {
                Some(code) => (!code.cfi.is_empty(), !code.call_sites.is_empty()),
                None => continue,
            };
            if !has_cfi {
                continue;
            }
            let personality = scratch.personalities[index];
            let lsda = if !has_call_sites {
                None
            } else {
                let name = &module.funcs[index].name;
                let section = sections.get_prefixed(
                    &mut object,
                    ".gcc_except_table",
                    ".gcc_except_table",
                    name,
                    SectionKind::ReadOnly,
                    4,
                );
                let offset = object.append(section, &[], 4);
                let bytes = &mut object.section_mut(section).bytes;
                nanorust_object::unwind::lsda_into(&compiled.slice()[index].as_ref().expect("compiled").call_sites, bytes);
                let size_bytes = bytes.len() as u64 - offset;
                Some(object.define_owned(
                    indexed_name("__nanorust_lsda.", index),
                    Binding::Local,
                    SymbolKind::Data,
                    section,
                    offset,
                    size_bytes,
                ))
            };
            let function_sym = scratch.func_symbols[index].expect("compiled functions are defined");
            if take_owned {
                object.add_frame(Frame {
                    function: function_sym,
                    size_bytes: code_len,
                    cfi: compiled.take_cfi(index),
                    personality,
                    lsda,
                });
            } else {
                let cfi_slice = &compiled.slice()[index].as_ref().expect("compiled").cfi;
                object.add_frame_slice(function_sym, code_len, cfi_slice, personality, lsda);
            }
        }
    }

    for &index in data_order.iter() {
        let data = &module.datas[index];
        let (Some(DataInit::Bytes { relocs, .. }), Some((section, base))) = (&data.init, scratch.data_sections[index]) else {
            continue;
        };
        if relocs.is_empty() {
            continue;
        }
        object.section_mut(section).relocations.reserve(relocs.len());
        for reloc in relocs {
            let mapped = remap_symbol(reloc.target, &scratch.icf.func_alias, &scratch.icf.data_alias);
            let relocation = Relocation {
                offset_bytes: base + u64::from(reloc.offset),
                symbol: resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped),
                addend: reloc.addend,
                kind: RelocKind::Abs64,
            };
            object.add_relocation(section, relocation);
        }
    }

    for &(name, bytes) in extra {
        let section = object.add_section(name, SectionKind::Unallocated, 1);
        object.append(section, bytes, 1);
    }
    if is_elf {
        let result = object.write().map_err(BackendError::Object);
        scratch.object = Some(object);
        result
    } else {
        object.into_bytes().map_err(BackendError::Object)
    }
}
