use crate::module::{CachePool, ModuleCx};
use crate::{UNSUPPORTED_PREFIX, env_flag};
use nanorust_backend::{OptLevel, Target};
use nanorust_ir::Module;
use rustc_ast::expand::allocator::AllocatorMethod;
use rustc_codegen_ssa::back::lto::{SerializedModule, ThinModule, ThinShared};
use rustc_codegen_ssa::back::write::{CodegenContext, FatLtoInput, ModuleConfig, SharedEmitter, TargetMachineFactoryFn, ThinLtoInput};
use rustc_codegen_ssa::traits::{ExtraBackendMethods, WriteBackendMethods};
use rustc_codegen_ssa::{CompiledModule, ModuleCodegen, ModuleKind};
use rustc_data_structures::profiling::SelfProfilerRef;
use rustc_errors::DiagCtxt;
use rustc_middle::dep_graph::WorkProduct;
use rustc_middle::mono::{MonoItem, MonoItemData};
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::layout::FnAbiOf;
use rustc_session::config::OutputType;
use rustc_session::{BorrowedIncrCompSession, Session};
use rustc_span::Symbol;
use std::path::PathBuf;
use std::sync::Arc;

pub struct NanoModule {
    pub module: Module,
    pub target: Target,
    pub opt: OptLevel,
    pub dump: Option<PathBuf>,
    pub lower_only: bool,
    pub codegen: bool,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub func_aligns: std::collections::BTreeMap<String, u32>,
    pub mono_hits: Vec<crate::monoprelower::MonoHit>,
    pub mono_misses: Vec<(nanorust_ir::FuncId, nanorust_fncache::Key)>,
    pub preopt_pending: Vec<crate::fncache::PreoptPending>,
    pub local_crate_suffix: Option<String>,
    pub threads: usize,
    pub optimized: bool,
    pub embed_ir: bool,
    pub merged_sections: bool,
    pub shared_compiled: Option<std::sync::Arc<crate::module::CrateCompiledCache>>,
    pub shared_funcs: Vec<bool>,
}

pub const LTO_THREADS_MAX: usize = 256;
pub const LIBRARY_THREADS_MAX: usize = 64;

fn library_threads() -> usize {
    lto_threads().min(LIBRARY_THREADS_MAX)
}

pub fn lto_threads() -> usize {
    if let Some(value) = std::env::var("NANORUST_BACKEND_THREADS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
    {
        return value.clamp(1, LTO_THREADS_MAX);
    }
    if let Some(value) = std::env::var("NANORUST_MAX_THREADS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
    {
        return value.clamp(1, LTO_THREADS_MAX);
    }
    std::thread::available_parallelism()
        .map_or(1, |count| count.get())
        .clamp(1, LTO_THREADS_MAX)
}

pub static STARTED: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

pub fn since_start(what: &str) {
    if let Some(start) = STARTED.get() {
        timing(&format!("{what} (since rustc start)"), *start);
    }
}

pub fn timing(what: &str, start: std::time::Instant) {
    if env_flag("NANORUST_TIMING") {
        eprintln!("nanorust: timing: {what} {:.3}s", start.elapsed().as_secs_f64());
    }
}

const BOUND_NS_PER_INST_LOWER: u64 = 10;
const BOUND_NS_PER_INST_QUERY: u64 = 2;
const BOUND_NS_PER_INST_OPTIMIZE: u64 = 10;
const BOUND_NS_PER_INST_GENERATE: u64 = 10;
const BOUND_NS_PER_INST_LOAD: u64 = 20;
const BOUND_NS_PER_INST_LINK: u64 = 1;
const BOUND_NS_PER_OBJECT_BYTE_TENTHS: u64 = 1;

pub fn components() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| env_flag("NANORUST_COMPONENTS"))
}

pub fn instructions(module: &Module) -> u64 {
    module
        .funcs
        .iter()
        .filter_map(|function| function.body.as_ref())
        .map(|body| body.insts.len() as u64)
        .sum()
}

pub fn component(name: &str, start: std::time::Instant, bound_ns: u64) {
    component_us(name, start.elapsed().as_micros() as u64, bound_ns);
}

pub fn component_us(name: &str, wall_us: u64, bound_ns: u64) {
    if components() {
        eprintln!("nanorust-component name={name} wall_us={wall_us} bound_us={}", bound_ns / 1000);
    }
}

fn object_bound_ns(bytes: &[u8]) -> u64 {
    bytes.len() as u64 * BOUND_NS_PER_OBJECT_BYTE_TENTHS / 10
}

pub struct NanoBuffer(std::sync::Mutex<Option<NanoModule>>);

impl rustc_codegen_ssa::traits::ModuleBufferMethods for NanoBuffer {
    fn data(&self) -> &[u8] {
        let _held = self.0.lock().map(|module| module.is_some());
        &[]
    }
}

fn new_module(
    tcx: TyCtxt<'_>,
    module: Module,
    precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
) -> NanoModule {
    let target = crate::target_of(&tcx.sess.target.llvm_target).expect("target checked in init");
    static TIER_TEMPLATE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    static DUMP_IR: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    static LOWER_ONLY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    static CODEGEN_ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let tier_template = *TIER_TEMPLATE.get_or_init(|| std::env::var("NANORUST_TIER").is_ok_and(|tier| tier == "template"));
    let dump = DUMP_IR
        .get_or_init(|| std::env::var_os("NANORUST_DUMP_IR").map(PathBuf::from))
        .clone();
    let lower_only = *LOWER_ONLY.get_or_init(|| env_flag("NANORUST_LOWER_ONLY"));
    let codegen = *CODEGEN_ON.get_or_init(|| std::env::var("NANORUST_CODEGEN").map_or(true, |value| value != "0"));
    let opt = map_opt_level(tcx.sess.opts.optimize, tier_template);
    if crate::gate::active() {
        crate::gate::report_names(tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).as_str(), &module);
    }
    let is_v0 = matches!(
        tcx.sess.opts.cg.symbol_mangling_version,
        Some(rustc_session::config::SymbolManglingVersion::V0) | None
    );
    let local_crate_suffix = is_v0
        .then(|| {
            crate::monoprelower::v0_crate_suffix(
                tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).as_str(),
                tcx.stable_crate_id(rustc_span::def_id::LOCAL_CRATE).as_u64(),
            )
        })
        .flatten();
    let embed_ir = embed_ir_for_session(tcx);
    NanoModule {
        module,
        target,
        opt,
        dump,
        lower_only,
        codegen,
        precompiled,
        func_aligns: std::collections::BTreeMap::new(),
        mono_hits: Vec::new(),
        mono_misses: Vec::new(),
        preopt_pending: Vec::new(),
        local_crate_suffix,
        threads: 1,
        optimized: false,
        embed_ir,
        merged_sections: false,
        shared_compiled: None,
        shared_funcs: Vec::new(),
    }
}

pub fn embed_ir_for_session(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.opts.optimize != rustc_session::config::OptLevel::No
        && (tcx.sess.opts.cg.linker_plugin_lto.enabled() || tcx.sess.opts.cg.embed_bitcode)
        && !tcx.crate_types().is_empty()
        && tcx.crate_types().iter().all(|kind| *kind == rustc_structures::CrateType::Rlib)
        && std::env::var("NANORUST_EMBED_IR").map_or(true, |value| value != "0")
}

pub const LOWER_SHARD_SIZE: usize = 16 * 1024;
pub const LOWER_SHARDS_MAX: usize = 256;
pub const CANARY_SHARD_KEEPS_LOCAL: &str = "lower-shard-keeps-local";

type MonoHits = Vec<crate::monoprelower::MonoHit>;
type MonoMisses = Vec<(nanorust_ir::FuncId, nanorust_fncache::Key)>;
type FuncAligns = std::collections::BTreeMap<String, u32>;
type Lowered = Result<
    (
        Module,
        std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
        FuncAligns,
        MonoHits,
        MonoMisses,
        Vec<bool>,
        u64,
        u64,
    ),
    crate::lower::Unsupported,
>;

pub(crate) fn apply_func_aligns(module: &Module, compiled: &mut [Option<nanorust_backend::CompiledFunction>], func_aligns: &FuncAligns) {
    if func_aligns.is_empty() {
        return;
    }
    for (func, slot) in module.funcs.iter().zip(compiled.iter_mut()) {
        if let Some(code) = slot
            && let Some(&align) = func_aligns.get(&func.name)
        {
            code.align = code.align.max(u64::from(align));
        }
    }
}

fn merge_func_aligns(into: &mut FuncAligns, from: FuncAligns) {
    for (name, align) in from {
        into.entry(name).and_modify(|cur| *cur = (*cur).max(align)).or_insert(align);
    }
}

fn lower_shard_size() -> usize {
    static SIZE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SIZE.get_or_init(|| {
        std::env::var("NANORUST_LOWER_SHARD_SIZE")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap_or(LOWER_SHARD_SIZE)
            .max(1)
    })
}

fn shard_ranges(items: &[(MonoItem<'_>, MonoItemData)]) -> Vec<std::ops::Range<usize>> {
    let total: usize = items.iter().map(|(_, data)| data.size_estimate.max(1)).sum();
    let shards = total
        .div_ceil(lower_shard_size())
        .clamp(1, LOWER_SHARDS_MAX)
        .min(items.len().max(1));
    let target = total.div_ceil(shards);
    let mut ranges = Vec::with_capacity(shards);
    let mut begin = 0;
    let mut weight = 0;
    for (index, (_, data)) in items.iter().enumerate() {
        weight += data.size_estimate.max(1);
        if weight >= target && ranges.len() + 1 < shards {
            ranges.push(begin..index + 1);
            begin = index + 1;
            weight = 0;
        }
    }
    ranges.push(begin..items.len());
    assert!(ranges.len() <= LOWER_SHARDS_MAX);
    ranges
}

fn warm_queries<'tcx>(tcx: TyCtxt<'tcx>, items: &[(MonoItem<'tcx>, MonoItemData)], mono_active: bool) {
    rustc_data_structures::sync::par_for_each_in(items, |(item, _)| {
        if let MonoItem::Fn(instance) = item {
            let _ = tcx.symbol_name(*instance);
            let _ = tcx.codegen_instance_attrs(instance.def);
            if !mono_active || instance.def_id().is_local() {
                let _ = tcx.instance_mir(instance.def);
                let _ = crate::module::LayoutCx(tcx).fn_abi_of_instance(*instance, rustc_middle::ty::List::empty());
            }
        }
    });
}

fn map_opt_level(opt: rustc_session::config::OptLevel, tier_template: bool) -> OptLevel {
    match opt {
        rustc_session::config::OptLevel::No if tier_template => OptLevel::Template,
        rustc_session::config::OptLevel::No => OptLevel::None,
        rustc_session::config::OptLevel::Size => OptLevel::Size,
        rustc_session::config::OptLevel::SizeMin => OptLevel::SizeMin,
        rustc_session::config::OptLevel::Less | rustc_session::config::OptLevel::More | rustc_session::config::OptLevel::Aggressive => {
            OptLevel::Speed
        }
    }
}

fn opt_level_of(tcx: TyCtxt<'_>) -> OptLevel {
    static TIER_TEMPLATE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let tier_template = *TIER_TEMPLATE.get_or_init(|| std::env::var("NANORUST_TIER").is_ok_and(|tier| tier == "template"));
    map_opt_level(tcx.sess.opts.optimize, tier_template)
}

fn optimize_module_for_level(
    module: &mut nanorust_ir::Module,
    opt: OptLevel,
    threads: usize,
    verify: bool,
) -> Result<(), nanorust_backend::BackendError> {
    match opt {
        OptLevel::None | OptLevel::Template => Ok(()),
        OptLevel::Speed | OptLevel::Size | OptLevel::SizeMin => {
            if verify {
                nanorust_backend::optimize_module_threads(module, opt, threads)
            } else {
                nanorust_backend::optimize_module_unchecked(module, opt, threads, &mut || {});
                Ok(())
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_shard<'tcx>(
    tcx: TyCtxt<'tcx>,
    items: &[(MonoItem<'tcx>, MonoItemData)],
    shard: usize,
    primary: bool,
    pool: Option<&CachePool<'tcx>>,
    mono_info: Option<std::sync::Arc<crate::monoprelower::MonoCrateInfo>>,
    cgu_local_or_hidden: Option<std::sync::Arc<rustc_data_structures::fx::FxHashSet<String>>>,
) -> Lowered {
    let start = std::time::Instant::now();
    let queries_before = crate::module::query_nanos();
    let use_shared = frontend_threads(tcx) > 1;
    let mut mcx = match pool {
        Some(pool) => ModuleCx::new_with_pool(tcx, pool, use_shared),
        None => ModuleCx::new(tcx),
    };
    if shard > 0 {
        mcx.local_prefix = format!("s{shard}.");
    }
    mcx.mono_prelower = mono_info.and_then(|crate_info| {
        let (store, _) = crate::fncache::open_mono_store()?;
        Some(crate::monoprelower::MonoConfig {
            store,
            crate_info,
            cgu_local_or_hidden,
        })
    });
    let result = mcx.lower_items(items, primary && shard == 0);
    let queries = crate::module::query_nanos().saturating_sub(queries_before);
    let module = std::mem::replace(&mut mcx.module, Module::new());
    let precompiled = std::mem::take(&mut mcx.precompiled);
    let func_aligns = std::mem::take(&mut mcx.func_aligns);
    let mono_hits = std::mem::take(&mut mcx.mono_hits);
    let mono_misses = std::mem::take(&mut mcx.mono_misses);
    let shared_funcs = std::mem::take(&mut mcx.shared_funcs);
    if let Some(pool) = pool {
        pool.put(mcx.into_cache());
    }
    result?;
    Ok((
        module,
        precompiled,
        func_aligns,
        mono_hits,
        mono_misses,
        shared_funcs,
        start.elapsed().as_nanos() as u64,
        queries,
    ))
}

#[allow(clippy::type_complexity)]
fn merge_shards(
    parts: Vec<(Module, std::collections::BTreeMap<String, nanorust_backend::Precompiled>)>,
    shard_hits: Vec<MonoHits>,
    shard_misses: Vec<MonoMisses>,
) -> Result<
    (
        Module,
        std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
        MonoHits,
        MonoMisses,
    ),
    String,
> {
    let mut modules = Vec::with_capacity(parts.len());
    let mut precompiled = std::collections::BTreeMap::new();
    let mut promoted: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut named_hits: Vec<(
        String,
        nanorust_backend::CompiledFunction,
        nanorust_fncache::Key,
        nanorust_fncache::Key,
        Vec<(usize, bool, String)>,
        Option<(bool, String)>,
    )> = Vec::new();
    let mut named_misses: Vec<(String, nanorust_fncache::Key)> = Vec::new();
    static KEEPS_LOCAL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let keeps_local = *KEEPS_LOCAL.get_or_init(|| std::env::var("NANORUST_CANARY").is_ok_and(|name| name == CANARY_SHARD_KEEPS_LOCAL));
    for (((mut module, helpers), hits), misses) in parts.into_iter().zip(shard_hits).zip(shard_misses) {
        for hit in hits {
            let func_name = module.func(hit.func).name.clone();
            let mut reloc_names = Vec::with_capacity(hit.code.relocs.len());
            for (ridx, reloc) in hit.code.relocs.iter().enumerate() {
                if let nanorust_backend::CodeTarget::Symbol(sym) = reloc.target {
                    match sym {
                        nanorust_ir::SymbolRef::Func(id) => reloc_names.push((ridx, true, module.func(id).name.clone())),
                        nanorust_ir::SymbolRef::Data(id) => reloc_names.push((ridx, false, module.data(id).name.clone())),
                    }
                }
            }
            let pers_name = match hit.code.personality {
                Some(nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Func(id))) => Some((true, module.func(id).name.clone())),
                Some(nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Data(id))) => Some((false, module.data(id).name.clone())),
                _ => None,
            };
            named_hits.push((func_name, hit.code, hit.code_key, hit.link_key, reloc_names, pers_name));
        }
        for (id, key) in misses {
            named_misses.push((module.func(id).name.clone(), key));
        }
        if keeps_local {
            modules.push(module);
            precompiled.extend(helpers);
            continue;
        }
        for function in module
            .funcs
            .iter_mut()
            .filter(|function| function.linkage == nanorust_ir::Linkage::Local)
        {
            function.linkage = nanorust_ir::Linkage::Export;
            promoted.insert(function.name.clone());
        }
        for data in module.datas.iter_mut().filter(|data| {
            data.linkage == nanorust_ir::Linkage::Local
                && !data.name.starts_with(crate::constant::ALLOC_NAME_PREFIX)
                && !data.name.starts_with(crate::monoprelower::MONO_LOCAL_PREFIX)
                && !data.name.starts_with(crate::monoprelower::MONO_IR_LOCAL_PREFIX)
        }) {
            data.linkage = nanorust_ir::Linkage::Export;
            promoted.insert(data.name.clone());
        }
        modules.push(module);
        precompiled.extend(helpers);
    }
    let mut module = nanorust_ir::link_modules_owned(modules).map_err(|error| format!("nanorust: merging lowered shards: {error}"))?;
    for function in module.funcs.iter_mut().filter(|function| promoted.contains(&function.name)) {
        function.linkage = nanorust_ir::Linkage::Local;
        function.visibility = nanorust_ir::Visibility::Default;
    }
    for data in module.datas.iter_mut().filter(|data| promoted.contains(&data.name)) {
        data.linkage = nanorust_ir::Linkage::Local;
        data.visibility = nanorust_ir::Visibility::Default;
    }
    let mut shard_pinned: rustc_data_structures::fx::FxHashSet<String> = rustc_data_structures::fx::FxHashSet::default();
    for (_, _, _, _, reloc_names, pers_name) in &named_hits {
        for (_, is_func, name) in reloc_names {
            if !is_func {
                shard_pinned.insert(name.clone());
            }
        }
        if let Some((false, name)) = pers_name {
            shard_pinned.insert(name.clone());
        }
    }
    dedup_local_rodata(&mut module, &shard_pinned);
    let mut mono_hits = Vec::with_capacity(named_hits.len());
    let mut mono_misses = Vec::with_capacity(named_misses.len());
    if !named_hits.is_empty() || !named_misses.is_empty() {
        let func_map: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::FuncId> = module
            .funcs
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), nanorust_ir::FuncId::new(i)))
            .collect();
        let data_map: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::DataId> = module
            .datas
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), nanorust_ir::DataId::new(i)))
            .collect();
        for (func_name, mut code, code_key, link_key, reloc_names, pers_name) in named_hits {
            let Some(&new_func) = func_map.get(func_name.as_str()) else {
                continue;
            };
            let mut ok = true;
            for (ridx, is_func, name) in reloc_names {
                let target = if is_func {
                    func_map.get(name.as_str()).map(|&id| nanorust_ir::SymbolRef::Func(id))
                } else {
                    data_map.get(name.as_str()).map(|&id| nanorust_ir::SymbolRef::Data(id))
                };
                if let Some(sym) = target {
                    code.relocs[ridx].target = nanorust_backend::CodeTarget::Symbol(sym);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && let Some((is_func, name)) = pers_name {
                let target = if is_func {
                    func_map.get(name.as_str()).map(|&id| nanorust_ir::SymbolRef::Func(id))
                } else {
                    data_map.get(name.as_str()).map(|&id| nanorust_ir::SymbolRef::Data(id))
                };
                if let Some(sym) = target {
                    code.personality = Some(nanorust_backend::CodeTarget::Symbol(sym));
                } else {
                    ok = false;
                }
            }
            if ok {
                mono_hits.push(crate::monoprelower::MonoHit {
                    func: new_func,
                    code,
                    code_key,
                    link_key,
                });
            }
        }
        for (func_name, key) in named_misses {
            if let Some(&new_func) = func_map.get(func_name.as_str()) {
                mono_misses.push((new_func, key));
            }
        }
    }
    Ok((module, precompiled, mono_hits, mono_misses))
}

fn check_code_model(tcx: TyCtxt<'_>, target: Target) {
    if target == Target::X86_64Linux
        && let Some(model) = tcx.sess.code_model()
        && model != rustc_target::spec::CodeModel::Small
    {
        tcx.dcx().fatal(format!("{UNSUPPORTED_PREFIX} x86_64 code model {model:?}"));
    }
}

fn frontend_threads(tcx: TyCtxt<'_>) -> usize {
    match tcx.sess.opts.jobs.frontend {
        rustc_session::config::JobsMode::Parallel(threads) => threads.get(),
        _ => 1,
    }
}

fn lower_cgu<'tcx>(tcx: TyCtxt<'tcx>, cgu_name: Symbol, pool: Option<&CachePool<'tcx>>, in_parallel: bool) -> NanoModule {
    let target = crate::target_of(&tcx.sess.target.llvm_target).expect("target checked in init");
    check_code_model(tcx, target);
    let cgu = tcx.codegen_unit(cgu_name);
    let primary = cgu.is_primary();
    let items = cgu.items_in_deterministic_order(tcx);
    let estimate: u64 = items.iter().map(|(_, data)| data.size_estimate as u64).sum();
    let ranges = shard_ranges(&items);
    let opt = opt_level_of(tcx);
    let local_pool = (pool.is_none() && ranges.len() > 1).then(|| CachePool::new(tcx));
    let active_pool = pool.or(local_pool.as_ref());
    let mono_info = match active_pool {
        Some(p) => p.mono_info(tcx, target, opt),
        None => crate::monoprelower::crate_info(tcx, target, opt, None),
    };
    let mono_active = mono_info.is_some();
    let warm_us = if !in_parallel && ranges.len() == 1 && items.len() >= 4 && frontend_threads(tcx) > 1 {
        let start = std::time::Instant::now();
        warm_queries(tcx, &items, mono_active);
        start.elapsed().as_micros() as u64
    } else {
        0
    };
    let start = std::time::Instant::now();
    let shard_count = ranges.len();
    let cgu_local_or_hidden = (shard_count > 1 && mono_active).then(|| {
        let mut set = rustc_data_structures::fx::FxHashSet::with_capacity_and_hasher(items.len(), Default::default());
        for (item, data) in &items {
            if matches!(
                crate::module::map_linkage(data.linkage, data.visibility),
                Ok((nanorust_ir::Linkage::Local, _)) | Ok((_, nanorust_ir::Visibility::Hidden))
            ) {
                match item {
                    MonoItem::Fn(instance) => {
                        set.insert(tcx.symbol_name(*instance).name.to_owned());
                    }
                    MonoItem::Static(def_id) => {
                        set.insert(tcx.symbol_name(rustc_middle::ty::Instance::mono(tcx, *def_id)).name.to_owned());
                    }
                    MonoItem::GlobalAsm(_) => {}
                }
            }
            if let MonoItem::Static(def_id) = item {
                for &(alias_def_id, alias_linkage, alias_visibility) in &tcx.codegen_fn_attrs(*def_id).foreign_item_symbol_aliases {
                    if matches!(
                        crate::module::map_linkage(alias_linkage, alias_visibility),
                        Ok((nanorust_ir::Linkage::Local, _)) | Ok((_, nanorust_ir::Visibility::Hidden))
                    ) {
                        set.insert(tcx.symbol_name(rustc_middle::ty::Instance::mono(tcx, alias_def_id)).name.to_owned());
                    }
                }
            }
        }
        std::sync::Arc::new(set)
    });
    let lowered: Vec<Lowered> = if shard_count == 1 {
        vec![lower_shard(tcx, &items, 0, primary, active_pool, mono_info.clone(), None)]
    } else {
        rustc_data_structures::sync::par_map(ranges.into_iter().enumerate().collect::<Vec<_>>(), |(shard, range)| {
            lower_shard(
                tcx,
                &items[range],
                shard,
                primary,
                active_pool,
                mono_info.clone(),
                cgu_local_or_hidden.clone(),
            )
        })
    };
    let mut parts = Vec::with_capacity(lowered.len());
    let mut func_aligns = FuncAligns::new();
    let mut shard_hits = Vec::with_capacity(lowered.len());
    let mut shard_misses = Vec::with_capacity(lowered.len());
    let mut shard_shared = Vec::with_capacity(lowered.len());
    let (mut shard_nanos, mut query_nanos) = (0u64, 0u64);
    for part in lowered {
        match part {
            Ok((module, precompiled, aligns, hits, misses, shared_funcs, nanos, queries)) => {
                shard_nanos += nanos;
                query_nanos += queries.min(nanos);
                parts.push((module, precompiled));
                merge_func_aligns(&mut func_aligns, aligns);
                shard_hits.push(hits);
                shard_misses.push(misses);
                shard_shared.push(shared_funcs);
            }
            Err(error) => tcx.dcx().fatal(format!("{UNSUPPORTED_PREFIX} {}", error.0)),
        }
    }
    let shards = parts.len();
    let (module, precompiled, mono_hits, mono_misses, shared_funcs) = if shards == 1 {
        let (module, precompiled) = parts.pop().expect("one shard");
        let hits = shard_hits.pop().expect("one shard");
        let misses = shard_misses.pop().expect("one shard");
        let shared = shard_shared.pop().expect("one shard");
        (module, precompiled, hits, misses, shared)
    } else {
        let (module, precompiled, hits, misses) =
            merge_shards(parts, shard_hits, shard_misses).unwrap_or_else(|error| tcx.dcx().fatal(error));
        (module, precompiled, hits, misses, Vec::new())
    };
    if components() {
        let threads = shards.min(frontend_threads(tcx)).max(1) as u64;
        let wall_us = start.elapsed().as_micros() as u64;
        let queries_us = wall_us * query_nanos / shard_nanos.max(1);
        component_us("rustc-queries", warm_us + queries_us, estimate * BOUND_NS_PER_INST_QUERY / threads);
        component_us(
            "lowering",
            wall_us - queries_us,
            instructions(&module) * BOUND_NS_PER_INST_LOWER / threads,
        );
    }
    let mut out = new_module(tcx, module, precompiled);
    out.func_aligns = func_aligns;
    out.mono_hits = mono_hits;
    out.mono_misses = mono_misses;
    out.local_crate_suffix = mono_info.and_then(|info| info.local_crate_suffix.clone());
    if !out.opt.is_optimized() {
        out.shared_compiled = active_pool.and_then(CachePool::compiled);
        out.shared_funcs = shared_funcs;
    }
    out
}

fn emit_module(cgcx: &CodegenContext, mut module: NanoModule, kind: ModuleKind, name: String) -> Result<CompiledModule, String> {
    if let Some(dir) = &module.dump {
        let _ = std::fs::create_dir_all(dir);
        let path = dir.join(format!("{name}.nir"));
        std::fs::write(&path, nanorust_ir::print_module(&module.module)).map_err(|error| format!("writing {}: {error}", path.display()))?;
    }
    let bytes = if module.lower_only {
        nanorust_ir::verify_module(&module.module).map_err(|error| format!("nanorust IR bug in {name}: {error}"))?;
        let compiled: Vec<Option<nanorust_backend::CompiledFunction>> = vec![None; module.module.funcs.len()];
        let mut imports = module.module.clone();
        for function in imports.funcs.iter_mut() {
            function.body = None;
            function.linkage = nanorust_ir::Linkage::Import;
        }
        nanorust_backend::write_object(&imports, module.target, &compiled).map_err(|error| error.to_string())?
    } else if ir_only(cgcx, module.target) {
        let start = std::time::Instant::now();
        if !module.optimized {
            let threads = library_threads();
            let insts = if components() { instructions(&module.module) } else { 0 };
            if crate::lower::verify_ir_enabled() {
                nanorust_backend::optimize_module_threads(&mut module.module, module.opt, threads).map_err(|error| error.to_string())?;
            } else {
                nanorust_backend::optimize_module_unchecked(&mut module.module, module.opt, threads, &mut || {});
            }
            component("optimize", start, insts * BOUND_NS_PER_INST_OPTIMIZE / threads as u64);
        }
        let prune_start = std::time::Instant::now();
        let insts = if components() { instructions(&module.module) } else { 0 };
        let mut roots: Vec<String> = module
            .precompiled
            .iter()
            .flat_map(|(name, helper)| {
                std::iter::once(name.clone())
                    .chain(helper.relocs.iter().map(|reloc| reloc.symbol.clone()))
                    .chain(helper.symbols.iter().map(|sym| sym.name.clone()))
            })
            .collect();
        for data in &module.module.datas {
            if data.name.starts_with("__nanorust_asm_anchor.") {
                roots.push(data.name.clone());
            }
        }
        nanorust_ir::internalize_and_prune(&mut module.module, &|_| true, &roots);
        component("lto-prune", prune_start, insts * BOUND_NS_PER_INST_LINK);
        let write_start = std::time::Instant::now();
        let payload = crate::lto::serialize(&module.module, &module.precompiled, &module.func_aligns, library_threads());
        let bytes =
            nanorust_backend::write_ir_object(module.target, crate::lto::IR_SECTION, &payload).map_err(|error| error.to_string())?;
        component("object", write_start, object_bound_ns(&payload));
        if start.elapsed().as_millis() > 200 {
            timing(&format!("ir-only {name} ({} bytes)", payload.len()), start);
        }
        bytes
    } else if !module.codegen {
        return Err(format!("{UNSUPPORTED_PREFIX} machine code generation is off (NANORUST_CODEGEN=0)"));
    } else {
        let module_optimized = module.optimized;
        let result = if module.threads > 1 || module_optimized || module.embed_ir {
            let NanoModule {
                module: mut ir,
                target,
                opt,
                precompiled,
                func_aligns,
                mono_hits,
                mono_misses,
                preopt_pending,
                local_crate_suffix,
                threads,
                embed_ir,
                merged_sections,
                ..
            } = module;
            let start = std::time::Instant::now();
            let functions = ir.funcs.len();
            let insts = if components() { instructions(&ir) } else { 0 };
            let thread_count = threads as u64;
            let mut inline_done = start;
            let optimized = if module_optimized {
                Ok(())
            } else if crate::lower::verify_ir_enabled() {
                nanorust_backend::optimize_module_marked(&mut ir, opt, threads, &mut || {
                    timing("inline and early passes", start);
                    inline_done = std::time::Instant::now();
                })
            } else {
                nanorust_backend::optimize_module_unchecked(&mut ir, opt, threads, &mut || {
                    timing("inline and early passes", start);
                    inline_done = std::time::Instant::now();
                });
                Ok(())
            };
            optimized.and_then(|()| {
                timing("late passes", inline_done);
                timing(&format!("optimize {name} ({functions} functions, {threads} threads)"), start);
                if !module_optimized {
                    component("optimize", start, insts * BOUND_NS_PER_INST_OPTIMIZE / thread_count);
                }
                let ir_payload = embed_ir.then(|| crate::lto::serialize(&ir, &precompiled, &func_aligns, threads));
                let start = std::time::Instant::now();
                let mut compiled = crate::fncache::generate_with_preopt(
                    &name,
                    &ir,
                    &precompiled,
                    local_crate_suffix.as_deref(),
                    target,
                    opt,
                    threads,
                    mono_hits,
                    preopt_pending,
                    mono_misses,
                )?;
                apply_func_aligns(&ir, &mut compiled, &func_aligns);
                timing(&format!("generate {name} ({} functions)", ir.funcs.len()), start);
                if components() {
                    component("codegen", start, instructions(&ir) * BOUND_NS_PER_INST_GENERATE / thread_count);
                }
                let start = std::time::Instant::now();
                let mut extra: Vec<(&str, &[u8])> = Vec::with_capacity(2);
                if let Some(payload) = ir_payload.as_deref() {
                    extra.push((crate::lto::IR_SECTION, payload));
                }
                extra.extend_from_slice(nanorust_backend::size_marker_extra(target, opt));
                let bytes = nanorust_backend::write_object_owned_for_opt(&ir, target, compiled, &precompiled, merged_sections, opt, &extra);
                timing("write object", start);
                if let Ok(bytes) = &bytes {
                    component("object", start, object_bound_ns(bytes));
                }
                bytes
            })
        } else {
            let start = std::time::Instant::now();
            let insts = if components() { instructions(&module.module) } else { 0 };
            let per_inst = match module.opt {
                OptLevel::None => BOUND_NS_PER_INST_GENERATE,
                _ => BOUND_NS_PER_INST_GENERATE + BOUND_NS_PER_INST_OPTIMIZE,
            };
            let verify = crate::lower::verify_ir_enabled();
            let cgu_threads = {
                let defined = module
                    .module
                    .funcs
                    .iter()
                    .filter(|f| f.body.is_some())
                    .count()
                    .saturating_sub(module.mono_hits.len());
                if module.opt.is_optimized() {
                    if defined >= 1024 {
                        8
                    } else if defined >= 512 {
                        4
                    } else if defined >= 128 {
                        2
                    } else {
                        1
                    }
                } else if defined >= 512 {
                    4
                } else if defined >= 256 {
                    2
                } else {
                    1
                }
            };
            let use_fncache = !crate::gate::active()
                && (module.opt.is_optimized()
                    || env_flag("NANORUST_FNCACHE_O0")
                    || std::env::var_os(crate::fncache::ENV_STATS).is_some()
                    || std::env::var_os(crate::fncache::ENV_MISSES).is_some());
            let compiled = match use_fncache.then(crate::fncache::open).flatten() {
                Some((store, salt)) => crate::fncache::compile_owned_with_mono(
                    &store,
                    salt,
                    &name,
                    &mut module.module,
                    &module.precompiled,
                    &module.func_aligns,
                    std::mem::take(&mut module.mono_hits),
                    std::mem::take(&mut module.mono_misses),
                    module.local_crate_suffix.as_deref(),
                    crate::fncache::CompileOptions {
                        target: module.target,
                        opt: module.opt,
                        verify,
                        threads: cgu_threads,
                    },
                ),
                None => {
                    if !module.opt.is_optimized()
                        && let Some(cache) = module.shared_compiled.as_deref()
                        && module.shared_funcs.iter().any(|&v| v)
                    {
                        compile_module_with_shared_cache(
                            &mut module.module,
                            module.target,
                            module.opt,
                            &module.precompiled,
                            &module.func_aligns,
                            verify,
                            module.merged_sections,
                            cache,
                            &module.shared_funcs,
                        )
                    } else if !module.func_aligns.is_empty() {
                        let opt_res = optimize_module_for_level(&mut module.module, module.opt, cgu_threads, verify);
                        opt_res.and_then(|()| {
                            let mut compiled =
                                nanorust_backend::generate_functions_threads(&module.module, module.target, module.opt, cgu_threads)?;
                            apply_func_aligns(&module.module, &mut compiled, &module.func_aligns);
                            let extra = nanorust_backend::size_marker_extra(module.target, module.opt);
                            nanorust_backend::write_object_owned_for_opt(
                                &module.module,
                                module.target,
                                compiled,
                                &module.precompiled,
                                module.merged_sections,
                                module.opt,
                                extra,
                            )
                        })
                    } else {
                        nanorust_backend::compile_module_in_place(
                            &mut module.module,
                            module.target,
                            module.opt,
                            &module.precompiled,
                            verify,
                            cgu_threads,
                        )
                    }
                }
            };
            if let Ok(bytes) = &compiled {
                component("codegen", start, insts * per_inst + object_bound_ns(bytes));
            }
            if crate::gate::active() {
                crate::gate::report_steps(&name);
            }
            compiled
        };
        match result {
            Ok(bytes) => bytes,
            Err(nanorust_backend::BackendError::Unsupported { symbol, what }) => {
                return Err(format!("{UNSUPPORTED_PREFIX} {what} (in {symbol})"));
            }
            Err(error) => return Err(format!("nanorust backend failed on {name}: {error}")),
        }
    };
    write_compiled(cgcx, bytes, kind, name)
}

fn target_to_cached(module: &Module, target: &nanorust_backend::CodeTarget) -> Option<crate::module::CachedTarget> {
    match target {
        nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Func(id)) => {
            Some(crate::module::CachedTarget::Func(module.func(*id).name.clone()))
        }
        nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Data(id)) => {
            let name = &module.data(*id).name;
            if name.starts_with(crate::monoprelower::MONO_LOCAL_PREFIX)
                || name.starts_with(crate::monoprelower::MONO_IR_LOCAL_PREFIX)
                || (name.starts_with(crate::constant::ALLOC_NAME_PREFIX) && !crate::constant::is_hashed_alloc_name(name))
            {
                return None;
            }
            Some(crate::module::CachedTarget::Data(name.clone()))
        }
        nanorust_backend::CodeTarget::Extern(name) => Some(crate::module::CachedTarget::Extern(name.clone())),
    }
}

fn target_from_cached(
    target: &crate::module::CachedTarget,
    func_map: &rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::FuncId>,
    data_map: &rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::DataId>,
) -> Option<nanorust_backend::CodeTarget> {
    match target {
        crate::module::CachedTarget::Func(name) => func_map
            .get(name.as_str())
            .map(|&id| nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Func(id))),
        crate::module::CachedTarget::Data(name) => data_map
            .get(name.as_str())
            .map(|&id| nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Data(id))),
        crate::module::CachedTarget::Extern(name) => Some(nanorust_backend::CodeTarget::Extern(name.clone())),
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_module_with_shared_cache(
    module: &mut Module,
    target: Target,
    opt: OptLevel,
    precompiled: &std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    func_aligns: &FuncAligns,
    verify: bool,
    merged_sections: bool,
    cache: &crate::module::CrateCompiledCache,
    shared_funcs: &[bool],
) -> Result<Vec<u8>, nanorust_backend::BackendError> {
    if verify {
        nanorust_ir::verify_module(module).map_err(nanorust_backend::BackendError::Verify)?;
    }
    type FuncMap<'a> = rustc_data_structures::fx::FxHashMap<&'a str, nanorust_ir::FuncId>;
    type DataMap<'a> = rustc_data_structures::fx::FxHashMap<&'a str, nanorust_ir::DataId>;
    let mut sym_maps: Option<(FuncMap<'_>, DataMap<'_>)> = None;
    thread_local! {
        static SHARED_CGU_GEN: std::cell::RefCell<Option<(Target, Box<dyn nanorust_backend::CodeGenerator>)>> =
            const { std::cell::RefCell::new(None) };
    }
    let mut compiled = SHARED_CGU_GEN.with(
        |slot| -> Result<Vec<Option<nanorust_backend::CompiledFunction>>, nanorust_backend::BackendError> {
            let mut guard = slot.borrow_mut();
            let generator = match guard.as_mut() {
                Some((cached_target, cg)) if *cached_target == target => cg.as_mut(),
                _ => {
                    *guard = Some((target, nanorust_backend::code_generator(target)));
                    guard.as_mut().expect("just set").1.as_mut()
                }
            };
            let mut out: Vec<Option<nanorust_backend::CompiledFunction>> = Vec::with_capacity(module.funcs.len());
            for (index, function) in module.funcs.iter().enumerate() {
                if function.body.is_none() || precompiled.contains_key(&function.name) {
                    out.push(None);
                    continue;
                }
                let is_shared = shared_funcs.get(index).copied().unwrap_or(false);
                if is_shared && let Some(cached) = cache.funcs.get(&function.name) {
                    let (func_map, data_map) = sym_maps.get_or_insert_with(|| {
                        let fm = module
                            .funcs
                            .iter()
                            .enumerate()
                            .map(|(i, f)| (f.name.as_str(), nanorust_ir::FuncId::new(i)))
                            .collect();
                        let dm = module
                            .datas
                            .iter()
                            .enumerate()
                            .map(|(i, d)| (d.name.as_str(), nanorust_ir::DataId::new(i)))
                            .collect();
                        (fm, dm)
                    });
                    let mut relocs = Vec::with_capacity(cached.relocs.len());
                    let mut ok = true;
                    for reloc in &cached.relocs {
                        let Some(resolved) = target_from_cached(&reloc.target, func_map, data_map) else {
                            ok = false;
                            break;
                        };
                        relocs.push(nanorust_backend::CodeReloc {
                            offset: reloc.offset,
                            kind: reloc.kind,
                            target: resolved,
                            addend: reloc.addend,
                        });
                    }
                    let personality = if ok {
                        match &cached.personality {
                            Some(pers) => match target_from_cached(pers, func_map, data_map) {
                                Some(resolved) => Some(resolved),
                                None => {
                                    ok = false;
                                    None
                                }
                            },
                            None => None,
                        }
                    } else {
                        None
                    };
                    if ok {
                        let mut cf = cached.base.clone();
                        cf.relocs = relocs;
                        cf.personality = personality;
                        out.push(Some(cf));
                        continue;
                    }
                }
                let func_id = nanorust_ir::FuncId::new(index);
                let cf = generator.compile_function(module, func_id, opt)?;
                if is_shared {
                    let mut relocs = Vec::with_capacity(cf.relocs.len());
                    let mut cacheable = true;
                    for reloc in &cf.relocs {
                        let Some(cached_target) = target_to_cached(module, &reloc.target) else {
                            cacheable = false;
                            break;
                        };
                        relocs.push(crate::module::CachedReloc {
                            offset: reloc.offset,
                            kind: reloc.kind,
                            target: cached_target,
                            addend: reloc.addend,
                        });
                    }
                    let personality = if cacheable {
                        match &cf.personality {
                            Some(pers) => match target_to_cached(module, pers) {
                                Some(cached_pers) => Some(cached_pers),
                                None => {
                                    cacheable = false;
                                    None
                                }
                            },
                            None => None,
                        }
                    } else {
                        None
                    };
                    if cacheable {
                        let mut base = cf.clone();
                        base.relocs.clear();
                        base.personality = None;
                        cache.funcs.insert(
                            function.name.clone(),
                            std::sync::Arc::new(crate::module::CachedCompiledFn { base, relocs, personality }),
                        );
                    }
                }
                out.push(Some(cf));
            }
            Ok(out)
        },
    )?;
    apply_func_aligns(module, &mut compiled, func_aligns);
    nanorust_backend::write_object_owned_sections(module, target, compiled, precompiled, merged_sections)
}

pub(crate) fn write_compiled(cgcx: &CodegenContext, bytes: Vec<u8>, kind: ModuleKind, name: String) -> Result<CompiledModule, String> {
    let path = cgcx.output_filenames.temp_path_for_cgu(OutputType::Object, &name);
    std::fs::write(&path, bytes).map_err(|error| format!("writing {}: {error}", path.display()))?;
    Ok(CompiledModule {
        name,
        kind,
        object: Some(path),
        global_asm_object: None,
        dwarf_object: None,
        bytecode: None,
        assembly: None,
        llvm_ir: None,
    })
}

fn ir_only(cgcx: &CodegenContext, _target: Target) -> bool {
    cgcx.use_linker_plugin_lto
        && !cgcx.crate_types.is_empty()
        && cgcx.crate_types.iter().all(|kind| *kind == rustc_structures::CrateType::Rlib)
        && std::env::var("NANORUST_IR_LIBRARIES").map_or(true, |value| value != "0")
}

fn dedup_local_rodata(module: &mut Module, pinned_data_names: &rustc_data_structures::fx::FxHashSet<String>) {
    use rustc_data_structures::fx::{FxHashMap, FxHasher};
    use std::hash::{Hash, Hasher};

    let count = module.datas.len();
    if count < 2 {
        return;
    }
    let mut aliased_target = vec![false; count];
    for idx in 0..count {
        if matches!(module.datas[idx].init, Some(nanorust_ir::DataInit::Alias(_))) {
            let target = module.resolve_data_alias(nanorust_ir::DataId::new(idx));
            if target.index() < count {
                aliased_target[target.index()] = true;
            }
        }
    }
    let mut name_order: Vec<usize> = (0..count).collect();
    name_order.sort_by(|&a, &b| module.datas[a].name.cmp(&module.datas[b].name).then_with(|| a.cmp(&b)));
    let mut remap: Vec<nanorust_ir::DataId> = (0..count).map(nanorust_ir::DataId::new).collect();
    let mut any_dup = false;
    for round in 0..2u8 {
        let mut buckets: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
        let mut round_dup = false;
        for &idx in &name_order {
            if remap[idx].index() != idx {
                continue;
            }
            let data = &module.datas[idx];
            if data.linkage != nanorust_ir::Linkage::Local
                || data.mutable
                || data.tls
                || data.section.is_some()
                || aliased_target[idx]
                || pinned_data_names.contains(data.name.as_str())
            {
                continue;
            }
            let Some(init) = &data.init else {
                continue;
            };
            if matches!(init, nanorust_ir::DataInit::Alias(_)) {
                continue;
            }
            let has_relocs = matches!(init, nanorust_ir::DataInit::Bytes { relocs, .. } if !relocs.is_empty());
            if (round == 0 && has_relocs) || (round == 1 && !has_relocs) {
                continue;
            }
            let mut hasher = FxHasher::default();
            data.align.hash(&mut hasher);
            match init {
                nanorust_ir::DataInit::Zeros(n) => {
                    0u8.hash(&mut hasher);
                    n.hash(&mut hasher);
                }
                nanorust_ir::DataInit::Alias(_) => unreachable!(),
                nanorust_ir::DataInit::Bytes { bytes, relocs } => {
                    1u8.hash(&mut hasher);
                    bytes.len().hash(&mut hasher);
                    bytes.hash(&mut hasher);
                    relocs.len().hash(&mut hasher);
                    for r in relocs {
                        r.offset.hash(&mut hasher);
                        r.addend.hash(&mut hasher);
                        match r.target {
                            nanorust_ir::SymbolRef::Func(f) => {
                                0u8.hash(&mut hasher);
                                f.index().hash(&mut hasher);
                            }
                            nanorust_ir::SymbolRef::Data(d) => {
                                1u8.hash(&mut hasher);
                                remap[d.index()].index().hash(&mut hasher);
                            }
                        }
                    }
                }
            }
            let hash = hasher.finish();
            let entry = buckets.entry(hash).or_default();
            let mut matched = None;
            for &cand in entry.iter() {
                let other = &module.datas[cand];
                if other.align != data.align {
                    continue;
                }
                let same = match (&other.init, init) {
                    (Some(nanorust_ir::DataInit::Zeros(a)), nanorust_ir::DataInit::Zeros(b)) => a == b,
                    (
                        Some(nanorust_ir::DataInit::Bytes { bytes: ab, relocs: ar }),
                        nanorust_ir::DataInit::Bytes { bytes: bb, relocs: br },
                    ) => {
                        ab == bb
                            && ar.len() == br.len()
                            && ar.iter().zip(br.iter()).all(|(x, y)| {
                                x.offset == y.offset
                                    && x.addend == y.addend
                                    && match (x.target, y.target) {
                                        (nanorust_ir::SymbolRef::Func(a), nanorust_ir::SymbolRef::Func(b)) => a == b,
                                        (nanorust_ir::SymbolRef::Data(a), nanorust_ir::SymbolRef::Data(b)) => {
                                            remap[a.index()] == remap[b.index()]
                                        }
                                        _ => false,
                                    }
                            })
                    }
                    _ => false,
                };
                if same {
                    matched = Some(cand);
                    break;
                }
            }
            if let Some(canon) = matched {
                remap[idx] = nanorust_ir::DataId::new(canon);
                round_dup = true;
                any_dup = true;
            } else {
                entry.push(idx);
            }
        }
        if !round_dup {
            if round == 0 {
                continue;
            }
            break;
        }
        for data in &mut module.datas {
            match &mut data.init {
                Some(nanorust_ir::DataInit::Bytes { relocs, .. }) => {
                    for r in relocs.iter_mut() {
                        if let nanorust_ir::SymbolRef::Data(d) = &mut r.target {
                            *d = remap[d.index()];
                        }
                    }
                }
                Some(nanorust_ir::DataInit::Alias(d)) => {
                    *d = remap[d.index()];
                }
                _ => {}
            }
        }
    }
    let is_sortable_alloc = |d: &nanorust_ir::Data| {
        d.linkage == nanorust_ir::Linkage::Local && d.section.is_none() && d.name.starts_with(crate::constant::ALLOC_NAME_PREFIX)
    };
    let mut alloc_positions: Vec<usize> = Vec::new();
    let mut alloc_sorted = true;
    let mut prev_alloc_name: Option<&str> = None;
    for idx in 0..count {
        if remap[idx].index() != idx {
            continue;
        }
        let d = &module.datas[idx];
        if is_sortable_alloc(d) {
            if let Some(prev) = prev_alloc_name
                && d.name.as_str() < prev
            {
                alloc_sorted = false;
            }
            prev_alloc_name = Some(d.name.as_str());
            alloc_positions.push(idx);
        }
    }
    if !any_dup && alloc_sorted {
        return;
    }
    let mut emit_order: Vec<usize> = (0..count).filter(|&idx| remap[idx].index() == idx).collect();
    if !alloc_sorted {
        let mut sorted_allocs = alloc_positions.clone();
        sorted_allocs.sort_by(|&a, &b| module.datas[a].name.cmp(&module.datas[b].name).then_with(|| a.cmp(&b)));
        let mut cursor = 0usize;
        for slot in &mut emit_order {
            if is_sortable_alloc(&module.datas[*slot]) {
                *slot = sorted_allocs[cursor];
                cursor += 1;
            }
        }
    }
    let mut new_ids: Vec<nanorust_ir::DataId> = vec![nanorust_ir::DataId::new(0); count];
    let mut old_datas: Vec<Option<nanorust_ir::Data>> = std::mem::take(&mut module.datas).into_iter().map(Some).collect();
    let mut kept: Vec<nanorust_ir::Data> = Vec::with_capacity(emit_order.len());
    for idx in emit_order {
        new_ids[idx] = nanorust_ir::DataId::new(kept.len());
        kept.push(old_datas[idx].take().expect("kept data"));
    }
    for idx in 0..count {
        if remap[idx].index() != idx {
            new_ids[idx] = new_ids[remap[idx].index()];
        }
    }
    for data in &mut kept {
        match &mut data.init {
            Some(nanorust_ir::DataInit::Bytes { relocs, .. }) => {
                for r in relocs.iter_mut() {
                    if let nanorust_ir::SymbolRef::Data(d) = &mut r.target {
                        *d = new_ids[d.index()];
                    }
                }
            }
            Some(nanorust_ir::DataInit::Alias(d)) => {
                *d = new_ids[d.index()];
            }
            _ => {}
        }
    }
    for func in &mut module.funcs {
        if let Some(body) = &mut func.body {
            for inst in &mut body.insts {
                if let nanorust_ir::InstData::DataAddr { data, .. } | nanorust_ir::InstData::TlsAddr { data } = inst {
                    *data = new_ids[data.index()];
                }
            }
        }
    }
    module.datas = kept;
}

pub(crate) fn merge_for_lto(
    parts: Vec<NanoModule>,
    exported_symbols_for_lto: &[String],
    each_linked_rlib_for_lto: &[PathBuf],
    allow_merged_sections: bool,
) -> Result<NanoModule, String> {
    let Some(first) = parts.first() else {
        return Err("nanorust: -C lto without modules".to_string());
    };
    let (target, opt, dump, lower_only, codegen, local_crate_suffix) = (
        first.target,
        first.opt,
        first.dump.clone(),
        first.lower_only,
        first.codegen,
        first.local_crate_suffix.clone(),
    );
    let threads = lto_threads();
    since_start("crate modules lowered");
    let mut precompiled = std::collections::BTreeMap::new();
    let mut func_aligns = FuncAligns::new();
    let mut own: Vec<Module> = Vec::with_capacity(parts.len());
    let thin_local = each_linked_rlib_for_lto.is_empty();
    struct DetachedMonoHit {
        func_name: String,
        code: nanorust_backend::CompiledFunction,
        code_key: nanorust_fncache::Key,
        link_key: nanorust_fncache::Key,
        reloc_names: Vec<(usize, bool, String)>,
        pers_name: Option<(bool, String)>,
    }
    let mut detached_hits: Vec<DetachedMonoHit> = Vec::new();
    let mut named_misses: Vec<(String, nanorust_fncache::Key)> = Vec::new();
    let mut hit_got_keep: rustc_data_structures::fx::FxHashSet<String> = rustc_data_structures::fx::FxHashSet::default();
    let mut hit_extra_roots: Vec<String> = Vec::new();
    let mut pinned_data_names: rustc_data_structures::fx::FxHashSet<String> = rustc_data_structures::fx::FxHashSet::default();
    for part in parts {
        if thin_local {
            for hit in part.mono_hits {
                let func_name = part.module.func(hit.func).name.clone();
                let mut reloc_names = Vec::with_capacity(hit.code.relocs.len());
                for (ridx, reloc) in hit.code.relocs.iter().enumerate() {
                    if let nanorust_backend::CodeTarget::Symbol(sym) = reloc.target {
                        let is_got = crate::monoprelower::reloc_is_got(reloc.kind);
                        match sym {
                            nanorust_ir::SymbolRef::Func(id) => {
                                let tname = part.module.func(id).name.clone();
                                if is_got {
                                    hit_got_keep.insert(tname.clone());
                                }
                                hit_extra_roots.push(tname.clone());
                                reloc_names.push((ridx, true, tname));
                            }
                            nanorust_ir::SymbolRef::Data(id) => {
                                let tname = part.module.data(id).name.clone();
                                if is_got {
                                    hit_got_keep.insert(tname.clone());
                                }
                                hit_extra_roots.push(tname.clone());
                                pinned_data_names.insert(tname.clone());
                                reloc_names.push((ridx, false, tname));
                            }
                        }
                    }
                }
                let pers_name = match hit.code.personality {
                    Some(nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Func(id))) => {
                        let tname = part.module.func(id).name.clone();
                        hit_extra_roots.push(tname.clone());
                        Some((true, tname))
                    }
                    Some(nanorust_backend::CodeTarget::Symbol(nanorust_ir::SymbolRef::Data(id))) => {
                        let tname = part.module.data(id).name.clone();
                        hit_extra_roots.push(tname.clone());
                        pinned_data_names.insert(tname.clone());
                        Some((false, tname))
                    }
                    _ => None,
                };
                detached_hits.push(DetachedMonoHit {
                    func_name,
                    code: hit.code,
                    code_key: hit.code_key,
                    link_key: hit.link_key,
                    reloc_names,
                    pers_name,
                });
            }
            for (id, key) in part.mono_misses {
                named_misses.push((part.module.func(id).name.clone(), key));
            }
        }
        own.push(part.module);
        precompiled.extend(part.precompiled);
        merge_func_aligns(&mut func_aligns, part.func_aligns);
    }
    let start = std::time::Instant::now();
    let mut own =
        nanorust_ir::link_modules_owned(own).map_err(|error| format!("nanorust: linking the crate's modules for -C lto: {error}"))?;
    if thin_local {
        if std::env::var("NANORUST_LTO_PRUNE").map_or(true, |value| value != "0") {
            let prune_start = std::time::Instant::now();
            let exported: std::collections::BTreeSet<&str> = exported_symbols_for_lto.iter().map(String::as_str).collect();
            let keep = |name: &str| exported.contains(name) || crate::lto::always_kept(name) || hit_got_keep.contains(name);
            let mut roots: Vec<String> = precompiled
                .iter()
                .filter(|(name, helper)| (helper.linkage != nanorust_ir::Linkage::Local && keep(name)) || !helper.symbols.is_empty())
                .map(|(name, _)| name.clone())
                .collect();
            for helper in precompiled.values() {
                for reloc in &helper.relocs {
                    roots.push(reloc.symbol.clone());
                }
            }
            for data in &own.datas {
                if data.name.starts_with("__nanorust_asm_anchor.") {
                    roots.push(data.name.clone());
                }
            }
            roots.extend(hit_extra_roots);
            let insts = if components() { instructions(&own) } else { 0 };
            nanorust_ir::internalize_and_prune(&mut own, &keep, &roots);
            component("lto-prune", prune_start, insts * BOUND_NS_PER_INST_LINK);
        }
        dedup_local_rodata(&mut own, &pinned_data_names);
        let mut pre_lowered_hits: Vec<crate::monoprelower::MonoHit> = Vec::new();
        let mut linked_mono_misses: Vec<(nanorust_ir::FuncId, nanorust_fncache::Key)> = Vec::new();
        if !detached_hits.is_empty() || !named_misses.is_empty() {
            let mut func_by_name: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::FuncId> =
                rustc_data_structures::fx::FxHashMap::with_capacity_and_hasher(own.funcs.len(), Default::default());
            for (idx, func) in own.funcs.iter().enumerate() {
                func_by_name.insert(func.name.as_str(), nanorust_ir::FuncId::new(idx));
            }
            let mut data_by_name: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::DataId> =
                rustc_data_structures::fx::FxHashMap::with_capacity_and_hasher(own.datas.len(), Default::default());
            if !detached_hits.is_empty() {
                for (idx, data) in own.datas.iter().enumerate() {
                    data_by_name.insert(data.name.as_str(), nanorust_ir::DataId::new(idx));
                }
            }
            let mut attached = vec![false; own.funcs.len()];
            for DetachedMonoHit {
                func_name,
                mut code,
                code_key,
                link_key,
                reloc_names,
                pers_name,
            } in detached_hits
            {
                let Some(&fid) = func_by_name.get(func_name.as_str()) else {
                    continue;
                };
                if attached[fid.index()] || !own.funcs[fid.index()].body.as_ref().is_some_and(|b| b.blocks.is_empty()) {
                    continue;
                }
                let mut ok = true;
                for (ridx, is_func, tname) in reloc_names {
                    let mapped = if is_func {
                        func_by_name.get(tname.as_str()).copied().map(nanorust_ir::SymbolRef::Func)
                    } else {
                        data_by_name.get(tname.as_str()).copied().map(nanorust_ir::SymbolRef::Data)
                    };
                    if let Some(sym) = mapped {
                        code.relocs[ridx].target = nanorust_backend::CodeTarget::Symbol(sym);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && let Some((is_func, tname)) = pers_name {
                    let mapped = if is_func {
                        func_by_name.get(tname.as_str()).copied().map(nanorust_ir::SymbolRef::Func)
                    } else {
                        data_by_name.get(tname.as_str()).copied().map(nanorust_ir::SymbolRef::Data)
                    };
                    if let Some(sym) = mapped {
                        code.personality = Some(nanorust_backend::CodeTarget::Symbol(sym));
                    } else {
                        ok = false;
                    }
                }
                if ok {
                    attached[fid.index()] = true;
                    pre_lowered_hits.push(crate::monoprelower::MonoHit {
                        func: fid,
                        code,
                        code_key,
                        link_key,
                    });
                }
            }
            for (func_name, key) in named_misses {
                if let Some(&fid) = func_by_name.get(func_name.as_str())
                    && !attached[fid.index()]
                {
                    linked_mono_misses.push((fid, key));
                }
            }
        }
        let pre_pinned = crate::fncache::prepare_prelowered_hits_for_opt(&mut own, &pre_lowered_hits);
        let initial_defined = own.funcs.iter().filter(|function| function.body.is_some()).count();
        let preopt_threads = if initial_defined < 32 {
            1
        } else {
            threads.min(initial_defined.div_ceil(32)).max(1)
        };
        let opt_start = std::time::Instant::now();
        let own_insts = if components() { instructions(&own) } else { 0 };
        let (mut preopt_hits, mut preopt_pending, pinned_locals) = if opt.is_optimized()
            && !crate::lower::verify_ir_enabled()
            && let Some((store, salt)) = crate::fncache::open().filter(|_| !crate::gate::active())
        {
            let p_start = std::time::Instant::now();
            let plan = crate::fncache::preopt_prepare(&store, salt, target, opt, &mut own, &pre_pinned, preopt_threads);
            timing(
                &format!(
                    "preopt ({} hits / {} eligible / {} cand / {} def)",
                    plan.hits.len(),
                    plan.eligible,
                    plan.candidates,
                    initial_defined
                ),
                p_start,
            );
            (plan.hits, plan.pending, plan.pinned_locals)
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };
        let defined = own.funcs.iter().filter(|function| function.body.is_some()).count();
        let thin_threads = if defined < 32 {
            1
        } else {
            threads.min(defined.div_ceil(32)).max(1)
        };
        crate::fncache::pin_locals(&mut own, &pre_pinned);
        if crate::lower::verify_ir_enabled() || defined > 0 {
            optimize_module_for_level(&mut own, opt, thin_threads, crate::lower::verify_ir_enabled()).map_err(|error| error.to_string())?;
        }
        crate::fncache::restore_pinned_locals(&mut own, &pinned_locals);
        crate::fncache::restore_pinned_locals(&mut own, &pre_pinned);
        preopt_hits.extend(pre_lowered_hits);
        if preopt_hits.is_empty() && std::env::var("NANORUST_LTO_PRUNE").map_or(true, |value| value != "0") {
            type DetachedPending = (String, nanorust_fncache::Key, Vec<(bool, String)>, bool);
            let detached_pending: Vec<DetachedPending> = preopt_pending
                .drain(..)
                .filter(|item| item.func < own.funcs.len())
                .map(|item| {
                    let fname = own.funcs[item.func].name.clone();
                    let rnames = item
                        .refs
                        .into_iter()
                        .map(|sym| match sym {
                            nanorust_ir::SymbolRef::Func(id) => (true, own.funcs[id.index()].name.clone()),
                            nanorust_ir::SymbolRef::Data(id) => (false, own.datas[id.index()].name.clone()),
                        })
                        .collect();
                    (fname, item.key, rnames, item.mono_eligible)
                })
                .collect();
            let detached_misses: Vec<(String, nanorust_fncache::Key)> = linked_mono_misses
                .drain(..)
                .filter(|(id, _)| id.index() < own.funcs.len())
                .map(|(id, key)| (own.funcs[id.index()].name.clone(), key))
                .collect();
            let exported: std::collections::BTreeSet<&str> = exported_symbols_for_lto.iter().map(String::as_str).collect();
            let keep = |name: &str| exported.contains(name) || crate::lto::always_kept(name);
            let mut roots: Vec<String> = precompiled
                .iter()
                .filter(|(name, helper)| (helper.linkage != nanorust_ir::Linkage::Local && keep(name)) || !helper.symbols.is_empty())
                .map(|(name, _)| name.clone())
                .collect();
            for helper in precompiled.values() {
                for reloc in &helper.relocs {
                    roots.push(reloc.symbol.clone());
                }
            }
            for data in &own.datas {
                if data.name.starts_with("__nanorust_asm_anchor.") {
                    roots.push(data.name.clone());
                }
            }
            nanorust_ir::internalize_and_prune(&mut own, &keep, &roots);
            if !detached_pending.is_empty() || !detached_misses.is_empty() {
                let mut func_by_name: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::FuncId> =
                    rustc_data_structures::fx::FxHashMap::with_capacity_and_hasher(own.funcs.len(), Default::default());
                for (idx, func) in own.funcs.iter().enumerate() {
                    func_by_name.insert(func.name.as_str(), nanorust_ir::FuncId::new(idx));
                }
                let mut data_by_name: rustc_data_structures::fx::FxHashMap<&str, nanorust_ir::DataId> =
                    rustc_data_structures::fx::FxHashMap::with_capacity_and_hasher(own.datas.len(), Default::default());
                if !detached_pending.is_empty() {
                    for (idx, data) in own.datas.iter().enumerate() {
                        data_by_name.insert(data.name.as_str(), nanorust_ir::DataId::new(idx));
                    }
                }
                for (fname, key, rnames, mono_eligible) in detached_pending {
                    let Some(&new_func) = func_by_name.get(fname.as_str()) else {
                        continue;
                    };
                    let refs = rnames
                        .into_iter()
                        .map(|(is_func, rname)| {
                            if is_func {
                                func_by_name.get(rname.as_str()).copied().map_or(
                                    nanorust_ir::SymbolRef::Func(nanorust_ir::FuncId(u32::MAX)),
                                    nanorust_ir::SymbolRef::Func,
                                )
                            } else {
                                data_by_name.get(rname.as_str()).copied().map_or(
                                    nanorust_ir::SymbolRef::Data(nanorust_ir::DataId(u32::MAX)),
                                    nanorust_ir::SymbolRef::Data,
                                )
                            }
                        })
                        .collect();
                    preopt_pending.push(crate::fncache::PreoptPending {
                        func: new_func.index(),
                        key,
                        refs,
                        mono_eligible,
                    });
                }
                for (fname, key) in detached_misses {
                    if let Some(&new_func) = func_by_name.get(fname.as_str()) {
                        linked_mono_misses.push((new_func, key));
                    }
                }
            }
        }
        timing(&format!("optimize own modules ({} functions)", own.funcs.len()), opt_start);
        component("optimize", opt_start, own_insts * BOUND_NS_PER_INST_OPTIMIZE / thin_threads as u64);
        let cg_threads = thin_threads.max(preopt_threads);
        return Ok(NanoModule {
            module: own,
            target,
            opt,
            dump,
            lower_only,
            codegen,
            precompiled,
            func_aligns,
            mono_hits: preopt_hits,
            mono_misses: linked_mono_misses,
            preopt_pending,
            local_crate_suffix,
            threads: cg_threads,
            optimized: true,
            embed_ir: false,
            merged_sections: false,
            shared_compiled: None,
            shared_funcs: Vec::new(),
        });
    }
    let load_start = std::time::Instant::now();
    let upstream = crate::lto::load_upstream(each_linked_rlib_for_lto, threads)?;
    timing(&format!("load {} upstream IR units", upstream.units.len()), load_start);
    if components() {
        let insts: u64 = upstream.units.iter().map(|(module, _, _)| instructions(module)).sum();
        component("lto-load", load_start, insts * BOUND_NS_PER_INST_LOAD / threads as u64);
    }
    let own_insts = if components() { instructions(&own) } else { 0 };
    if crate::lower::verify_ir_enabled() {
        nanorust_backend::optimize_module_threads(&mut own, opt, threads).map_err(|error| error.to_string())?;
    } else {
        nanorust_backend::optimize_module_unchecked(&mut own, opt, threads, &mut || {});
    }
    timing(&format!("optimize own modules ({} functions)", own.funcs.len()), start);
    component("optimize", start, own_insts * BOUND_NS_PER_INST_OPTIMIZE / threads as u64);
    let mut ir: Vec<Module> = Vec::with_capacity(1 + upstream.units.len());
    ir.push(own);
    let merged_upstream = !upstream.units.is_empty();
    for (module, helpers, aligns) in upstream.units {
        ir.push(module);
        precompiled.extend(helpers);
        merge_func_aligns(&mut func_aligns, aligns);
    }
    let start = std::time::Instant::now();
    let mut linked =
        nanorust_ir::link_modules_owned_threads(ir, threads).map_err(|error| format!("nanorust: linking modules for -C lto: {error}"))?;
    timing(&format!("link {} functions", linked.funcs.len()), start);
    if components() {
        component("lto-link", start, instructions(&linked) * BOUND_NS_PER_INST_LINK);
    }
    let foreign = upstream.without_ir.iter().any(|path| !crate::lto::in_sysroot(path));
    let pruned = merged_upstream && !foreign && std::env::var("NANORUST_LTO_PRUNE").map_or(true, |value| value != "0");
    let exported: std::collections::BTreeSet<&str> = if pruned {
        exported_symbols_for_lto.iter().map(String::as_str).collect()
    } else {
        std::collections::BTreeSet::new()
    };
    let mut roots: Vec<String> = Vec::new();
    if pruned {
        let start = std::time::Instant::now();
        let keep = |name: &str| exported.contains(name) || crate::lto::always_kept(name);
        roots = precompiled
            .iter()
            .filter(|(name, helper)| (helper.linkage != nanorust_ir::Linkage::Local && keep(name)) || !helper.symbols.is_empty())
            .map(|(name, _)| name.clone())
            .collect();
        for helper in precompiled.values() {
            for reloc in &helper.relocs {
                roots.push(reloc.symbol.clone());
            }
        }
        for data in &linked.datas {
            if data.name.starts_with("__nanorust_asm_anchor.") {
                roots.push(data.name.clone());
            }
        }
        let insts = if components() { instructions(&linked) } else { 0 };
        let stats = nanorust_ir::internalize_and_prune(&mut linked, &keep, &roots);
        component("lto-prune", start, insts * BOUND_NS_PER_INST_LINK);
        timing(
            &format!(
                "prune: {} internalized, {} functions and {} data removed, {} functions left",
                stats.internalized,
                stats.removed_funcs,
                stats.removed_datas,
                linked.funcs.len()
            ),
            start,
        );
    }
    if merged_upstream && opt.is_optimized() {
        let start = std::time::Instant::now();
        let insts = if components() { instructions(&linked) } else { 0 };
        optimize_module_for_level(&mut linked, opt, threads, crate::lower::verify_ir_enabled()).map_err(|error| error.to_string())?;
        timing(&format!("optimize linked modules ({} functions)", linked.funcs.len()), start);
        component("optimize", start, insts * BOUND_NS_PER_INST_OPTIMIZE / threads as u64);
        if pruned {
            let start = std::time::Instant::now();
            let keep = |name: &str| exported.contains(name) || crate::lto::always_kept(name);
            let insts = if components() { instructions(&linked) } else { 0 };
            let stats = nanorust_ir::internalize_and_prune(&mut linked, &keep, &roots);
            component("lto-prune", start, insts * BOUND_NS_PER_INST_LINK);
            timing(
                &format!(
                    "prune after opt: {} functions and {} data removed, {} functions left",
                    stats.removed_funcs,
                    stats.removed_datas,
                    linked.funcs.len()
                ),
                start,
            );
        }
    }
    dedup_local_rodata(&mut linked, &rustc_data_structures::fx::FxHashSet::default());
    Ok(NanoModule {
        module: linked,
        target,
        opt,
        dump,
        lower_only,
        codegen,
        precompiled,
        func_aligns,
        mono_hits: Vec::new(),
        mono_misses: Vec::new(),
        preopt_pending: Vec::new(),
        local_crate_suffix: None,
        threads,
        optimized: true,
        embed_ir: false,
        merged_sections: pruned && allow_merged_sections,
        shared_compiled: None,
        shared_funcs: Vec::new(),
    })
}

fn compile_unit<'tcx>(
    tcx: TyCtxt<'tcx>,
    cgu_name: Symbol,
    pool: Option<&CachePool<'tcx>>,
    in_parallel: bool,
) -> (ModuleCodegen<NanoModule>, u64) {
    let start = std::time::Instant::now();
    let dep_node = tcx.codegen_unit(cgu_name).codegen_dep_node(tcx);
    let (module, _) = tcx.dep_graph.with_task(
        dep_node,
        tcx,
        || ModuleCodegen::new_regular(cgu_name.as_str().to_owned(), lower_cgu(tcx, cgu_name, pool, in_parallel)),
        Some(rustc_middle::dep_graph::hash_result),
    );
    (module, start.elapsed().as_nanos() as u64)
}

type LoweredUnit = (ModuleCodegen<NanoModule>, u64);

type Prelowered = std::collections::BTreeMap<String, LoweredUnit>;

static PRELOWERED: std::sync::Mutex<Option<Prelowered>> = std::sync::Mutex::new(None);

fn take_prelowered(name: &str) -> Option<LoweredUnit> {
    PRELOWERED.lock().expect("prelowered units").as_mut()?.remove(name)
}

thread_local! {
    static CRATE_POOL: std::cell::Cell<Option<(*const (), u64)>> = const { std::cell::Cell::new(None) };
}

struct CratePoolGuard {
    prev: Option<(*const (), u64)>,
}

impl Drop for CratePoolGuard {
    fn drop(&mut self) {
        CRATE_POOL.with(|slot| slot.set(self.prev));
    }
}

const NRAPI_MAGIC: &[u8; 8] = b"NRAPI01 ";

struct ApiDefCollector {
    out: Vec<rustc_hir::def_id::LocalDefId>,
}

impl<'tcx> rustc_middle::ty::TypeVisitor<TyCtxt<'tcx>> for ApiDefCollector {
    fn visit_ty(&mut self, ty: rustc_middle::ty::Ty<'tcx>) {
        use rustc_middle::ty::{self, TypeSuperVisitable};
        match *ty.kind() {
            ty::Adt(adt, _) => {
                if let Some(local) = adt.did().as_local() {
                    self.out.push(local);
                }
            }
            ty::Foreign(def) | ty::FnDef(def, _) | ty::Closure(def, _) | ty::Coroutine(def, _) | ty::CoroutineClosure(def, _) => {
                if let Some(local) = def.as_local() {
                    self.out.push(local);
                }
            }
            ty::Alias(_, alias) => {
                let def = match alias.kind {
                    ty::AliasTyKind::Projection { def_id }
                    | ty::AliasTyKind::Inherent { def_id }
                    | ty::AliasTyKind::Opaque { def_id }
                    | ty::AliasTyKind::Free { def_id } => def_id,
                };
                if let Some(local) = def.as_local() {
                    self.out.push(local);
                }
            }
            _ => {}
        }
        ty.super_visit_with(self);
    }

    fn visit_const(&mut self, ct: rustc_middle::ty::Const<'tcx>) {
        use rustc_middle::ty::{self, ConstKind, TypeSuperVisitable};
        if let ConstKind::Alias(_, alias) = ct.kind() {
            let def = match alias.kind {
                ty::AliasConstKind::Projection { def_id }
                | ty::AliasConstKind::InherentSelf { def_id }
                | ty::AliasConstKind::InherentImpl { def_id }
                | ty::AliasConstKind::Free { def_id }
                | ty::AliasConstKind::Anon { def_id } => def_id,
            };
            if let Some(local) = def.as_local() {
                self.out.push(local);
            }
        }
        ct.super_visit_with(self);
    }
}

fn api_def_has_type_of(tcx: TyCtxt<'_>, def: rustc_hir::def_id::DefId) -> bool {
    use rustc_hir::def::DefKind;
    use rustc_middle::ty;
    match tcx.def_kind(def) {
        DefKind::Struct
        | DefKind::Union
        | DefKind::Enum
        | DefKind::Variant
        | DefKind::Ctor(..)
        | DefKind::Field
        | DefKind::Fn
        | DefKind::Const
        | DefKind::Static { nested: false, .. }
        | DefKind::TyAlias
        | DefKind::ForeignTy
        | DefKind::Impl { .. }
        | DefKind::AssocFn
        | DefKind::AssocConst => true,
        DefKind::AssocTy => match tcx.associated_item(def).container {
            ty::AssocContainer::InherentImpl | ty::AssocContainer::TraitImpl(_) => true,
            ty::AssocContainer::Trait => tcx.defaultness(def).has_value(),
        },
        DefKind::OpaqueTy => match tcx.opaque_ty_origin(def) {
            rustc_hir::OpaqueTyOrigin::FnReturn {
                parent,
                in_trait_or_impl: Some(rustc_hir::RpitContext::Trait),
            }
            | rustc_hir::OpaqueTyOrigin::AsyncFn {
                parent,
                in_trait_or_impl: Some(rustc_hir::RpitContext::Trait),
            } => tcx.defaultness(parent).has_value(),
            _ => true,
        },
        _ => false,
    }
}

fn api_def_has_visibility(kind: rustc_hir::def::DefKind) -> bool {
    use rustc_hir::def::DefKind;
    !matches!(
        kind,
        DefKind::Impl { .. }
            | DefKind::Ctor(..)
            | DefKind::OpaqueTy
            | DefKind::Static { nested: true, .. }
            | DefKind::Closure
            | DefKind::SyntheticCoroutineBody
            | DefKind::AnonConst
            | DefKind::ForeignMod
            | DefKind::GlobalAsm
            | DefKind::LifetimeParam
            | DefKind::TyParam
            | DefKind::ConstParam
    )
}

fn api_hash_layout<'tcx, H: rustc_data_structures::stable_hash::StableHashCtxt>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
    hcx: &mut H,
    hasher: &mut rustc_data_structures::stable_hash::StableHasher,
) {
    use rustc_data_structures::stable_hash::StableHash;
    use rustc_middle::ty::TypingEnv;
    use rustc_middle::ty::layout::{LayoutCx, LayoutOf};
    use rustc_type_ir::TypeVisitableExt;
    if ty.has_param() || ty.has_escaping_bound_vars() || ty.has_infer() {
        return;
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let lcx = LayoutCx::new(tcx, typing_env);
    if let Ok(layout) = lcx.layout_of(ty) {
        layout.layout.stable_hash(hcx, hasher);
        ty.needs_drop(tcx, typing_env).stable_hash(hcx, hasher);
        tcx.type_is_copy_modulo_regions(typing_env, ty).stable_hash(hcx, hasher);
        ty.is_freeze(tcx, typing_env).stable_hash(hcx, hasher);
        ty.is_unpin(tcx, typing_env).stable_hash(hcx, hasher);
    }
}

const NRAPI_CACHE_MAGIC: &[u8; 8] = b"NRAC01\0\0";
const NRAPI_CACHE_FILE: &str = "nrapi-cache.bin";

#[derive(Clone)]
struct CachedApiMir {
    opt_fp: Option<rustc_data_structures::fingerprint::Fingerprint>,
    ctfe_fp: Option<rustc_data_structures::fingerprint::Fingerprint>,
    refs: Vec<(u64, u64)>,
}

#[derive(Default)]
struct ApiDigestCache {
    mir: rustc_data_structures::fx::FxHashMap<(u64, u64), CachedApiMir>,
    hir: rustc_data_structures::fx::FxHashMap<
        (u64, u64),
        (
            rustc_data_structures::fingerprint::Fingerprint,
            rustc_data_structures::fingerprint::Fingerprint,
        ),
    >,
}

fn read_nrapi_cache(path: &std::path::Path) -> ApiDigestCache {
    use rustc_data_structures::fingerprint::Fingerprint;
    let Ok(bytes) = std::fs::read(path) else {
        return ApiDigestCache::default();
    };
    if bytes.len() < 16 || &bytes[..8] != NRAPI_CACHE_MAGIC {
        return ApiDigestCache::default();
    }
    let mut at = 8usize;
    let read_u8 = |at: &mut usize| -> Option<u8> {
        let b = *bytes.get(*at)?;
        *at += 1;
        Some(b)
    };
    let read_u32 = |at: &mut usize| -> Option<u32> {
        let sl: [u8; 4] = bytes.get(*at..*at + 4)?.try_into().ok()?;
        *at += 4;
        Some(u32::from_le_bytes(sl))
    };
    let read_u64 = |at: &mut usize| -> Option<u64> {
        let sl: [u8; 8] = bytes.get(*at..*at + 8)?.try_into().ok()?;
        *at += 8;
        Some(u64::from_le_bytes(sl))
    };
    let read_fp = |at: &mut usize| -> Option<Fingerprint> {
        let hi = read_u64(at)?;
        let lo = read_u64(at)?;
        Some(Fingerprint::new(hi, lo))
    };
    let mut cache = ApiDigestCache::default();
    let Some(mir_len) = read_u32(&mut at) else {
        return ApiDigestCache::default();
    };
    cache.mir.reserve(mir_len as usize);
    for _ in 0..mir_len {
        let (Some(hi), Some(lo), Some(flags)) = (read_u64(&mut at), read_u64(&mut at), read_u8(&mut at)) else {
            return ApiDigestCache::default();
        };
        let opt_fp = if flags & 1 != 0 {
            let Some(fp) = read_fp(&mut at) else {
                return ApiDigestCache::default();
            };
            Some(fp)
        } else {
            None
        };
        let ctfe_fp = if flags & 2 != 0 {
            let Some(fp) = read_fp(&mut at) else {
                return ApiDigestCache::default();
            };
            Some(fp)
        } else {
            None
        };
        let Some(ref_len) = read_u32(&mut at) else {
            return ApiDigestCache::default();
        };
        let mut refs = Vec::with_capacity(ref_len as usize);
        for _ in 0..ref_len {
            let (Some(rhi), Some(rlo)) = (read_u64(&mut at), read_u64(&mut at)) else {
                return ApiDigestCache::default();
            };
            refs.push((rhi, rlo));
        }
        cache.mir.insert((hi, lo), CachedApiMir { opt_fp, ctfe_fp, refs });
    }
    let Some(hir_len) = read_u32(&mut at) else {
        return ApiDigestCache::default();
    };
    cache.hir.reserve(hir_len as usize);
    for _ in 0..hir_len {
        let (Some(hi), Some(lo), Some(ofp), Some(bfp)) = (read_u64(&mut at), read_u64(&mut at), read_fp(&mut at), read_fp(&mut at)) else {
            return ApiDigestCache::default();
        };
        cache.hir.insert((hi, lo), (ofp, bfp));
    }
    cache
}

fn write_nrapi_cache(path: &std::path::Path, cache: &ApiDigestCache) {
    let mut out = Vec::with_capacity(16 + cache.mir.len() * 64 + cache.hir.len() * 48);
    out.extend_from_slice(NRAPI_CACHE_MAGIC);
    out.extend_from_slice(&(cache.mir.len() as u32).to_le_bytes());
    for (&(hi, lo), entry) in &cache.mir {
        out.extend_from_slice(&hi.to_le_bytes());
        out.extend_from_slice(&lo.to_le_bytes());
        let flags = u8::from(entry.opt_fp.is_some()) | (u8::from(entry.ctfe_fp.is_some()) << 1);
        out.push(flags);
        if let Some(fp) = entry.opt_fp {
            let (fhi, flo) = fp.split();
            out.extend_from_slice(&fhi.as_u64().to_le_bytes());
            out.extend_from_slice(&flo.as_u64().to_le_bytes());
        }
        if let Some(fp) = entry.ctfe_fp {
            let (fhi, flo) = fp.split();
            out.extend_from_slice(&fhi.as_u64().to_le_bytes());
            out.extend_from_slice(&flo.as_u64().to_le_bytes());
        }
        out.extend_from_slice(&(entry.refs.len() as u32).to_le_bytes());
        for &(rhi, rlo) in &entry.refs {
            out.extend_from_slice(&rhi.to_le_bytes());
            out.extend_from_slice(&rlo.to_le_bytes());
        }
    }
    out.extend_from_slice(&(cache.hir.len() as u32).to_le_bytes());
    for (&(hi, lo), &(ofp, bfp)) in &cache.hir {
        out.extend_from_slice(&hi.to_le_bytes());
        out.extend_from_slice(&lo.to_le_bytes());
        let (ohi, olo) = ofp.split();
        out.extend_from_slice(&ohi.as_u64().to_le_bytes());
        out.extend_from_slice(&olo.as_u64().to_le_bytes());
        let (bhi, blo) = bfp.split();
        out.extend_from_slice(&bhi.as_u64().to_le_bytes());
        out.extend_from_slice(&blo.as_u64().to_le_bytes());
    }
    let tmp = path.with_extension(format!("nrapi-cache.{}.tmp", std::process::id()));
    if std::fs::write(&tmp, &out).is_ok() {
        let _ = std::fs::rename(&tmp, path);
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

fn api_hash_owner_hir<'tcx, H: rustc_data_structures::stable_hash::StableHashCtxt>(
    info: &rustc_hir::OwnerInfo<'tcx>,
    dph_key: (u64, u64),
    prev: &ApiDigestCache,
    next: &mut ApiDigestCache,
    hcx: &mut H,
    h: &mut rustc_data_structures::stable_hash::StableHasher,
) {
    use rustc_data_structures::fingerprint::Fingerprint;
    use rustc_data_structures::stable_hash::{StableHash, StableHasher};
    let owner_fp = (info.nodes.opt_hash.is_some() && info.attrs.opt_hash.is_some()).then(|| info.fingerprint());
    let body_fp = if let Some(ofp) = owner_fp
        && let Some(&(prev_ofp, prev_bfp)) = prev.hir.get(&dph_key)
        && prev_ofp == ofp
    {
        prev_bfp
    } else {
        let mut bh = StableHasher::new();
        info.node().stable_hash(hcx, &mut bh);
        info.attrs.map.stable_hash(hcx, &mut bh);
        info.nodes.bodies.stable_hash(hcx, &mut bh);
        bh.finish::<Fingerprint>()
    };
    if let Some(ofp) = owner_fp {
        next.hir.insert(dph_key, (ofp, body_fp));
    }
    body_fp.stable_hash(hcx, h);
}

#[allow(clippy::too_many_arguments)]
fn api_hash_mir<'tcx, H: rustc_data_structures::stable_hash::StableHashCtxt>(
    tcx: TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    dph: rustc_hir::def_id::DefPathHash,
    dph_key: (u64, u64),
    want_opt: bool,
    want_ctfe: bool,
    incremental: bool,
    prev: &ApiDigestCache,
    next: &mut ApiDigestCache,
    hcx: &mut H,
    h: &mut rustc_data_structures::stable_hash::StableHasher,
    collector: &mut ApiDefCollector,
) {
    use rustc_data_structures::fingerprint::Fingerprint;
    use rustc_data_structures::stable_hash::{StableHash, StableHasher};
    use rustc_hir::def_id::DefPathHash;
    use rustc_middle::dep_graph::{DepKind, DepNode};
    use rustc_type_ir::TypeVisitable;

    if !want_opt && !want_ctfe {
        return;
    }
    let can_reuse = incremental
        && prev.mir.get(&dph_key).is_some_and(|cached| {
            (!want_opt || cached.opt_fp.is_some())
                && (!want_ctfe || cached.ctfe_fp.is_some())
                && (!want_opt
                    || tcx
                        .dep_graph
                        .try_mark_green(tcx, &DepNode::from_def_path_hash(tcx, dph, DepKind::optimized_mir))
                        .is_some())
                && (!want_ctfe
                    || tcx
                        .dep_graph
                        .try_mark_green(tcx, &DepNode::from_def_path_hash(tcx, dph, DepKind::mir_for_ctfe))
                        .is_some())
        });
    if can_reuse && let Some(cached) = prev.mir.get(&dph_key) {
        if want_opt && let Some(fp) = cached.opt_fp {
            fp.stable_hash(hcx, h);
        }
        if want_ctfe && let Some(fp) = cached.ctfe_fp {
            fp.stable_hash(hcx, h);
        }
        for &(rhi, rlo) in &cached.refs {
            let ref_dph = DefPathHash(Fingerprint::new(rhi, rlo));
            if let Some(local) = tcx.def_path_hash_to_def_id(ref_dph).and_then(|d| d.as_local()) {
                collector.out.push(local);
            }
        }
        next.mir.insert(dph_key, cached.clone());
        return;
    }
    let mut mir_col = ApiDefCollector { out: Vec::new() };
    let opt_fp = if want_opt {
        let mir = tcx.optimized_mir(def_id);
        let mut mh = StableHasher::new();
        mir.stable_hash(hcx, &mut mh);
        mir.visit_with(&mut mir_col);
        let fp = mh.finish::<Fingerprint>();
        fp.stable_hash(hcx, h);
        Some(fp)
    } else {
        None
    };
    let ctfe_fp = if want_ctfe {
        let mir = tcx.mir_for_ctfe(def_id);
        let mut mh = StableHasher::new();
        mir.stable_hash(hcx, &mut mh);
        mir.visit_with(&mut mir_col);
        let fp = mh.finish::<Fingerprint>();
        fp.stable_hash(hcx, h);
        Some(fp)
    } else {
        None
    };
    let mut refs = Vec::new();
    if !mir_col.out.is_empty() {
        mir_col.out.sort_unstable_by_key(|d| d.local_def_index);
        mir_col.out.dedup();
        refs.reserve(mir_col.out.len());
        for local in mir_col.out {
            collector.out.push(local);
            let (rhi, rlo) = tcx.def_path_hash(local.to_def_id()).0.split();
            refs.push((rhi.as_u64(), rlo.as_u64()));
        }
    }
    next.mir.insert(dph_key, CachedApiMir { opt_fp, ctfe_fp, refs });
}

fn write_public_api_digest<'tcx>(tcx: TyCtxt<'tcx>) {
    use rustc_data_structures::fingerprint::Fingerprint;
    use rustc_data_structures::fx::FxHashSet;
    use rustc_data_structures::stable_hash::{StableHash, StableHasher};
    use rustc_hir::def::DefKind;
    use rustc_hir::def_id::{CRATE_DEF_ID, DefPathHash, LOCAL_CRATE, LocalDefId};
    use rustc_middle::middle::exported_symbols::ExportedSymbol;
    use rustc_middle::ty::{self, Instance};
    use rustc_type_ir::TypeVisitable;

    if std::env::var("NANORUST_API_DIGEST").as_deref() == Ok("0") {
        return;
    }
    if tcx.sess.opts.test
        || tcx.crate_types().is_empty()
        || !tcx.crate_types().iter().all(|kind| *kind == rustc_structures::CrateType::Rlib)
        || tcx.crate_name(LOCAL_CRATE).as_str() == "build_script_build"
    {
        return;
    }
    let path = match tcx.output_filenames(()).path(OutputType::Metadata) {
        rustc_session::config::OutFileName::Real(path) => path.with_extension("nrapi"),
        rustc_session::config::OutFileName::Stdout => return,
    };
    let incremental = tcx.dep_graph.is_fully_enabled();
    let prev_cache = if incremental
        && let Some(inc) = tcx.incr_comp_session
        && let Some(old) = inc.old_session_directory.as_deref()
    {
        read_nrapi_cache(&old.join(NRAPI_CACHE_FILE))
    } else {
        ApiDigestCache::default()
    };
    let mut next_cache = ApiDigestCache::default();

    let mut digest = [0u8; 32];
    tcx.with_stable_hashing_context(|mut hcx| {
        hcx.while_hashing_spans(false, |hcx| {
            let mut entries: Vec<(u8, u64, u64, Fingerprint)> = Vec::new();
            let mut worklist: Vec<LocalDefId> = Vec::new();
            let mut visited: FxHashSet<LocalDefId> = FxHashSet::default();
            let push_local = |local: LocalDefId, wl: &mut Vec<LocalDefId>, vis: &mut FxHashSet<LocalDefId>| {
                if vis.insert(local) {
                    wl.push(local);
                }
            };

            let mut header = StableHasher::new();
            b"nanorust-public-api-v1".stable_hash(hcx, &mut header);
            tcx.stable_crate_id(LOCAL_CRATE).as_u64().stable_hash(hcx, &mut header);
            tcx.sess.opts.dep_tracking_hash(false).as_u64().stable_hash(hcx, &mut header);
            tcx.sess.cfg_version.stable_hash(hcx, &mut header);
            let mut upstream: Vec<(u64, u128)> = tcx
                .crates(())
                .iter()
                .map(|krate| (tcx.stable_crate_id(*krate).as_u64(), tcx.crate_hash(*krate).as_u128()))
                .collect();
            upstream.sort_unstable();
            upstream.stable_hash(hcx, &mut header);
            if let Some(info) = tcx.lower_to_hir(CRATE_DEF_ID).as_owner() {
                info.attrs.map.stable_hash(hcx, &mut header);
            }
            let mut lang_items: Vec<(u32, DefPathHash)> = tcx
                .lang_items()
                .iter()
                .filter(|(_, def)| def.is_local())
                .map(|(item, def)| (item as u32, tcx.def_path_hash(def)))
                .collect();
            lang_items.sort_unstable();
            lang_items.stable_hash(hcx, &mut header);
            let mut diag_items: Vec<(&str, DefPathHash)> = tcx
                .diagnostic_items(LOCAL_CRATE)
                .name_to_id
                .iter()
                .map(|(sym, def)| (sym.as_str(), tcx.def_path_hash(*def)))
                .collect();
            diag_items.sort_unstable();
            diag_items.stable_hash(hcx, &mut header);

            let mut export_fps: Vec<Fingerprint> = Vec::new();
            for &(sym, info) in tcx
                .exported_non_generic_symbols(LOCAL_CRATE)
                .iter()
                .chain(tcx.exported_generic_symbols(LOCAL_CRATE).iter())
            {
                let mut sh = StableHasher::new();
                sym.stable_hash(hcx, &mut sh);
                info.stable_hash(hcx, &mut sh);
                export_fps.push(sh.finish::<Fingerprint>());
                match sym {
                    ExportedSymbol::NonGeneric(def) | ExportedSymbol::ThreadLocalShim(def) => {
                        if let Some(local) = def.as_local() {
                            push_local(local, &mut worklist, &mut visited);
                        }
                    }
                    ExportedSymbol::Generic(def, args) => {
                        if let Some(local) = def.as_local() {
                            push_local(local, &mut worklist, &mut visited);
                        }
                        let mut col = ApiDefCollector { out: Vec::new() };
                        args.visit_with(&mut col);
                        for local in col.out {
                            push_local(local, &mut worklist, &mut visited);
                        }
                    }
                    ExportedSymbol::DropGlue(ty) | ExportedSymbol::AsyncDropGlueCtorShim(ty) | ExportedSymbol::AsyncDropGlue(_, ty) => {
                        let mut col = ApiDefCollector { out: Vec::new() };
                        ty.visit_with(&mut col);
                        for local in col.out {
                            push_local(local, &mut worklist, &mut visited);
                        }
                    }
                    _ => {}
                }
            }
            export_fps.sort_unstable();
            export_fps.stable_hash(hcx, &mut header);
            entries.push((0, 0, 0, header.finish::<Fingerprint>()));

            push_local(CRATE_DEF_ID, &mut worklist, &mut visited);
            let reachable = tcx.reachable_set(());
            for &local in reachable.to_sorted(hcx, false) {
                push_local(local, &mut worklist, &mut visited);
            }
            let mut hir_owners: FxHashSet<LocalDefId> = FxHashSet::default();
            for owner in tcx.hir_crate_items(()).owners() {
                let local = owner.def_id;
                hir_owners.insert(local);
                let def_id = local.to_def_id();
                match tcx.def_kind(local) {
                    DefKind::Macro(_) | DefKind::ForeignMod | DefKind::GlobalAsm | DefKind::Trait | DefKind::TraitAlias => {
                        push_local(local, &mut worklist, &mut visited);
                    }
                    DefKind::Impl { .. } if tcx.impl_opt_trait_ref(def_id).is_some() => {
                        push_local(local, &mut worklist, &mut visited);
                    }
                    _ => {}
                }
            }

            let mut collector = ApiDefCollector { out: Vec::new() };
            while let Some(local) = worklist.pop() {
                let def_id = local.to_def_id();
                let kind = tcx.def_kind(def_id);
                let dph = tcx.def_path_hash(def_id);
                let (dph_hi, dph_lo) = dph.0.split();
                let mut h = StableHasher::new();
                dph.stable_hash(hcx, &mut h);
                kind.stable_hash(hcx, &mut h);
                if api_def_has_visibility(kind) {
                    tcx.visibility(def_id).stable_hash(hcx, &mut h);
                }
                if hir_owners.contains(&local)
                    && let Some(info) = tcx.lower_to_hir(local).as_owner()
                {
                    info.attrs.get(rustc_hir::ItemLocalId::ZERO).stable_hash(hcx, &mut h);
                }

                collector.out.clear();
                match kind {
                    DefKind::Mod => {
                        let mut children: Vec<(&str, Fingerprint)> = Vec::new();
                        for child in tcx.module_children_local(local) {
                            let is_macro = matches!(child.res, rustc_hir::def::Res::Def(DefKind::Macro(_), _));
                            if !child.vis.is_public() && !is_macro {
                                continue;
                            }
                            let mut ch = StableHasher::new();
                            child.ident.name.stable_hash(hcx, &mut ch);
                            child.res.stable_hash(hcx, &mut ch);
                            child.vis.stable_hash(hcx, &mut ch);
                            child.reexport_chain.stable_hash(hcx, &mut ch);
                            children.push((child.ident.name.as_str(), ch.finish::<Fingerprint>()));
                            if let rustc_hir::def::Res::Def(_, target) = child.res
                                && let Some(child_local) = target.as_local()
                            {
                                collector.out.push(child_local);
                            }
                        }
                        children.sort_unstable();
                        children.stable_hash(hcx, &mut h);
                    }
                    DefKind::Struct | DefKind::Enum | DefKind::Union => {
                        tcx.generics_of(def_id).stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        let raw_ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                        raw_ty.stable_hash(hcx, &mut h);
                        raw_ty.visit_with(&mut collector);
                        let adt = tcx.adt_def(def_id);
                        adt.repr().stable_hash(hcx, &mut h);
                        adt.flags().stable_hash(hcx, &mut h);
                        for variant in adt.variants() {
                            variant.name.stable_hash(hcx, &mut h);
                            variant.discr.stable_hash(hcx, &mut h);
                            variant.ctor_kind().stable_hash(hcx, &mut h);
                            for field in &variant.fields {
                                field.name.stable_hash(hcx, &mut h);
                                field.vis.stable_hash(hcx, &mut h);
                                let fty = tcx.type_of(field.did).instantiate_identity().skip_normalization();
                                fty.stable_hash(hcx, &mut h);
                                fty.visit_with(&mut collector);
                            }
                        }
                        if !tcx.generics_of(def_id).requires_monomorphization(tcx) {
                            api_hash_layout(tcx, raw_ty, hcx, &mut h);
                        }
                        for &imp in tcx.inherent_impls(def_id) {
                            if let Some(imp_local) = imp.as_local() {
                                collector.out.push(imp_local);
                            }
                        }
                    }
                    DefKind::TyAlias => {
                        tcx.generics_of(def_id).stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        if api_def_has_type_of(tcx, def_id) {
                            let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                            ty.stable_hash(hcx, &mut h);
                            ty.visit_with(&mut collector);
                        }
                    }
                    DefKind::ForeignTy => {
                        for &imp in tcx.inherent_impls(def_id) {
                            if let Some(imp_local) = imp.as_local() {
                                collector.out.push(imp_local);
                            }
                        }
                    }
                    DefKind::OpaqueTy | DefKind::AssocTy => {
                        tcx.generics_of(def_id).stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        if kind == DefKind::OpaqueTy || matches!(tcx.associated_item(def_id).container, ty::AssocContainer::Trait) {
                            tcx.explicit_item_bounds(def_id).skip_binder().stable_hash(hcx, &mut h);
                            for &(clause, _) in tcx.explicit_item_bounds(def_id).skip_binder() {
                                clause.visit_with(&mut collector);
                            }
                        }
                        if api_def_has_type_of(tcx, def_id) {
                            let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                            ty.stable_hash(hcx, &mut h);
                            ty.visit_with(&mut collector);
                            if kind == DefKind::OpaqueTy && !tcx.generics_of(def_id).requires_monomorphization(tcx) {
                                api_hash_layout(tcx, ty, hcx, &mut h);
                            }
                        }
                    }
                    DefKind::Trait | DefKind::TraitAlias => {
                        tcx.generics_of(def_id).stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        if kind == DefKind::Trait {
                            tcx.trait_def(def_id).stable_hash(hcx, &mut h);
                            for item in tcx.associated_items(def_id).in_definition_order() {
                                item.stable_hash(hcx, &mut h);
                                if let Some(item_local) = item.def_id.as_local() {
                                    collector.out.push(item_local);
                                }
                            }
                            for &imp in tcx.inherent_impls(def_id) {
                                if let Some(imp_local) = imp.as_local() {
                                    collector.out.push(imp_local);
                                }
                            }
                        }
                    }
                    DefKind::Impl { .. } => {
                        tcx.generics_of(def_id).stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        let self_ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                        self_ty.stable_hash(hcx, &mut h);
                        self_ty.visit_with(&mut collector);
                        let is_trait_impl = if let Some(trait_ref) = tcx.impl_opt_trait_ref(def_id) {
                            let tref = trait_ref.instantiate_identity().skip_normalization();
                            tref.stable_hash(hcx, &mut h);
                            tref.visit_with(&mut collector);
                            tcx.impl_polarity(def_id).stable_hash(hcx, &mut h);
                            tcx.defaultness(def_id).stable_hash(hcx, &mut h);
                            true
                        } else {
                            false
                        };
                        for item in tcx.associated_items(def_id).in_definition_order() {
                            let Some(item_local) = item.def_id.as_local() else {
                                continue;
                            };
                            let exposed = is_trait_impl || tcx.visibility(item.def_id).is_public() || reachable.contains(&item_local);
                            if exposed {
                                item.stable_hash(hcx, &mut h);
                                collector.out.push(item_local);
                            }
                        }
                    }
                    DefKind::Fn | DefKind::AssocFn => {
                        let dph_key = (dph_hi.as_u64(), dph_lo.as_u64());
                        let generics = tcx.generics_of(def_id);
                        generics.stable_hash(hcx, &mut h);
                        let penv = tcx.param_env(def_id);
                        penv.stable_hash(hcx, &mut h);
                        penv.visit_with(&mut collector);
                        let sig = tcx.fn_sig(def_id).instantiate_identity().skip_normalization();
                        sig.stable_hash(hcx, &mut h);
                        sig.visit_with(&mut collector);
                        tcx.codegen_fn_attrs(def_id).stable_hash(hcx, &mut h);
                        let is_mono = !generics.requires_monomorphization(tcx);
                        let in_trait =
                            kind == DefKind::AssocFn && matches!(tcx.associated_item(def_id).container, ty::AssocContainer::Trait);
                        let has_body = !in_trait || tcx.defaultness(def_id).has_value();
                        if is_mono && has_body && !in_trait && tcx.intrinsic(def_id).is_none() && tcx.is_mir_available(def_id) {
                            tcx.symbol_name(Instance::mono(tcx, def_id)).name.stable_hash(hcx, &mut h);
                        }
                        let is_const = tcx.is_const_fn(def_id);
                        let needs_body =
                            !tcx.is_foreign_item(def_id) && (!is_mono || tcx.cross_crate_inlinable(def_id) || is_const || in_trait);
                        if needs_body && has_body {
                            if hir_owners.contains(&local)
                                && let Some(info) = tcx.lower_to_hir(local).as_owner()
                            {
                                api_hash_owner_hir(info, dph_key, &prev_cache, &mut next_cache, hcx, &mut h);
                            }
                            if tcx.is_mir_available(def_id) {
                                api_hash_mir(
                                    tcx,
                                    def_id,
                                    dph,
                                    dph_key,
                                    true,
                                    is_const,
                                    incremental,
                                    &prev_cache,
                                    &mut next_cache,
                                    hcx,
                                    &mut h,
                                    &mut collector,
                                );
                            }
                        }
                    }
                    DefKind::Const | DefKind::AssocConst | DefKind::AnonConst => {
                        let dph_key = (dph_hi.as_u64(), dph_lo.as_u64());
                        let generics = tcx.generics_of(def_id);
                        generics.stable_hash(hcx, &mut h);
                        tcx.param_env(def_id).stable_hash(hcx, &mut h);
                        if api_def_has_type_of(tcx, def_id) {
                            let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                            ty.stable_hash(hcx, &mut h);
                            ty.visit_with(&mut collector);
                        }
                        let in_trait =
                            kind == DefKind::AssocConst && matches!(tcx.associated_item(def_id).container, ty::AssocContainer::Trait);
                        let has_value = !in_trait || tcx.defaultness(def_id).has_value();
                        if has_value {
                            if hir_owners.contains(&local)
                                && let Some(info) = tcx.lower_to_hir(local).as_owner()
                            {
                                api_hash_owner_hir(info, dph_key, &prev_cache, &mut next_cache, hcx, &mut h);
                            }
                            if !generics.requires_monomorphization(tcx)
                                && matches!(kind, DefKind::Const | DefKind::AssocConst)
                                && let Ok(val) = tcx.const_eval_poly(def_id)
                            {
                                val.stable_hash(hcx, &mut h);
                            } else if tcx.is_mir_available(def_id) {
                                api_hash_mir(
                                    tcx,
                                    def_id,
                                    dph,
                                    dph_key,
                                    false,
                                    true,
                                    incremental,
                                    &prev_cache,
                                    &mut next_cache,
                                    hcx,
                                    &mut h,
                                    &mut collector,
                                );
                            }
                        }
                    }
                    DefKind::Static { nested: false, .. } => {
                        let dph_key = (dph_hi.as_u64(), dph_lo.as_u64());
                        let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                        ty.stable_hash(hcx, &mut h);
                        ty.visit_with(&mut collector);
                        tcx.codegen_fn_attrs(def_id).stable_hash(hcx, &mut h);
                        tcx.symbol_name(Instance::mono(tcx, def_id)).name.stable_hash(hcx, &mut h);
                        if hir_owners.contains(&local)
                            && let Some(info) = tcx.lower_to_hir(local).as_owner()
                        {
                            api_hash_owner_hir(info, dph_key, &prev_cache, &mut next_cache, hcx, &mut h);
                        }
                        if !tcx.is_foreign_item(def_id)
                            && let Ok(alloc) = tcx.eval_static_initializer(def_id)
                        {
                            alloc.inner().stable_hash(hcx, &mut h);
                        }
                    }
                    DefKind::Closure | DefKind::SyntheticCoroutineBody => {
                        let dph_key = (dph_hi.as_u64(), dph_lo.as_u64());
                        let generics = tcx.generics_of(def_id);
                        generics.stable_hash(hcx, &mut h);
                        if (generics.requires_monomorphization(tcx) || tcx.cross_crate_inlinable(def_id)) && tcx.is_mir_available(def_id) {
                            api_hash_mir(
                                tcx,
                                def_id,
                                dph,
                                dph_key,
                                true,
                                false,
                                incremental,
                                &prev_cache,
                                &mut next_cache,
                                hcx,
                                &mut h,
                                &mut collector,
                            );
                        }
                    }
                    DefKind::Ctor(..) | DefKind::Variant | DefKind::Field => {
                        if api_def_has_type_of(tcx, def_id) {
                            let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                            ty.stable_hash(hcx, &mut h);
                            ty.visit_with(&mut collector);
                        }
                    }
                    _ => {
                        let dph_key = (dph_hi.as_u64(), dph_lo.as_u64());
                        if hir_owners.contains(&local)
                            && let Some(info) = tcx.lower_to_hir(local).as_owner()
                        {
                            api_hash_owner_hir(info, dph_key, &prev_cache, &mut next_cache, hcx, &mut h);
                        }
                    }
                }
                for next in collector.out.drain(..) {
                    push_local(next, &mut worklist, &mut visited);
                }
                entries.push((1, dph_hi.as_u64(), dph_lo.as_u64(), h.finish::<Fingerprint>()));
            }

            entries.sort_unstable();
            let mut h1 = StableHasher::new();
            let mut h2 = StableHasher::new();
            1u8.stable_hash(hcx, &mut h1);
            2u8.stable_hash(hcx, &mut h2);
            for (tag, hi, lo, fp) in &entries {
                tag.stable_hash(hcx, &mut h1);
                hi.stable_hash(hcx, &mut h1);
                lo.stable_hash(hcx, &mut h1);
                fp.stable_hash(hcx, &mut h1);
                fp.stable_hash(hcx, &mut h2);
                lo.stable_hash(hcx, &mut h2);
                hi.stable_hash(hcx, &mut h2);
                tag.stable_hash(hcx, &mut h2);
            }
            let f1 = h1.finish::<Fingerprint>().to_le_bytes();
            let f2 = h2.finish::<Fingerprint>().to_le_bytes();
            digest[..16].copy_from_slice(&f1);
            digest[16..].copy_from_slice(&f2);
        });
    });

    if incremental && let Some(inc) = tcx.incr_comp_session {
        write_nrapi_cache(&inc.new_session_directory.join(NRAPI_CACHE_FILE), &next_cache);
    }

    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let stamp = nanos ^ ((std::process::id() as u128) << 96);
    let mut payload = [0u8; 56];
    payload[..8].copy_from_slice(NRAPI_MAGIC);
    payload[8..40].copy_from_slice(&digest);
    payload[40..56].copy_from_slice(&stamp.to_le_bytes());
    let tmp = path.with_extension(format!("nrapi.{}.tmp", std::process::id()));
    if std::fs::write(&tmp, payload).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

pub fn with_crate_pool<'tcx, T>(tcx: TyCtxt<'tcx>, f: impl FnOnce() -> T) -> T {
    let pool = CachePool::new(tcx);
    let crate_id = tcx.stable_crate_id(rustc_hir::def_id::LOCAL_CRATE).as_u64();
    let ptr = (&pool as *const CachePool<'tcx>).cast::<()>();
    let prev = CRATE_POOL.with(|slot| slot.replace(Some((ptr, crate_id))));
    let _guard = CratePoolGuard { prev };
    let out = f();
    tcx.dep_graph.with_ignore(|| write_public_api_digest(tcx));
    out
}

fn with_active_pool<'tcx, T>(tcx: TyCtxt<'tcx>, f: impl FnOnce(Option<&CachePool<'tcx>>) -> T) -> T {
    let crate_id = tcx.stable_crate_id(rustc_hir::def_id::LOCAL_CRATE).as_u64();
    let ptr = CRATE_POOL.with(|slot| slot.get().and_then(|(ptr, id)| (id == crate_id).then_some(ptr)));
    match ptr {
        Some(ptr) => {
            let pool = unsafe { &*ptr.cast::<CachePool<'tcx>>() };
            f(Some(pool))
        }
        None => f(None),
    }
}

pub fn prelower_units(tcx: TyCtxt<'_>) {
    if frontend_threads(tcx) < 2 || tcx.dep_graph.is_fully_enabled() || std::env::var("NANORUST_PRELOWER").is_ok_and(|value| value == "0") {
        return;
    }
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    let mut pending: Vec<(usize, Symbol)> = units.iter().map(|cgu| (cgu.size_estimate(), cgu.name())).collect();
    if pending.len() < 2 {
        return;
    }
    pending.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.as_str().cmp(b.1.as_str())));
    let pending: Vec<Symbol> = pending.into_iter().map(|(_, name)| name).collect();
    for &name in &pending {
        tcx.ensure_ok().codegen_unit(name);
    }
    let start = std::time::Instant::now();
    with_active_pool(tcx, |existing| {
        let local = existing.is_none().then(|| CachePool::new(tcx));
        let pool = existing.or(local.as_ref()).expect("pool");
        let target = crate::target_of(&tcx.sess.target.llvm_target).expect("target checked in init");
        let _ = pool.mono_info(tcx, target, opt_level_of(tcx));
        let lowered: Vec<(String, rustc_data_structures::sync::IntoDynSyncSend<LoweredUnit>)> =
            rustc_data_structures::sync::par_map(pending, |name| {
                (
                    name.as_str().to_owned(),
                    rustc_data_structures::sync::IntoDynSyncSend(compile_unit(tcx, name, Some(pool), true)),
                )
            });
        let count = lowered.len();
        let map: Prelowered = lowered.into_iter().map(|(name, module)| (name, module.0)).collect();
        *PRELOWERED.lock().expect("prelowered units") = Some(map);
        timing(&format!("lowered {count} codegen units in parallel"), start);
    });
}

#[derive(Copy, Clone)]
pub struct Driver;

impl ExtraBackendMethods for Driver {
    type Module = NanoModule;

    fn codegen_allocator<'tcx>(&self, tcx: TyCtxt<'tcx>, _module_name: &str, methods: &[AllocatorMethod]) -> NanoModule {
        let target = crate::target_of(&tcx.sess.target.llvm_target).expect("target checked in init");
        check_code_model(tcx, target);
        let mut mcx = ModuleCx::new(tcx);
        crate::shims::codegen_allocator(&mut mcx, methods);
        new_module(tcx, mcx.module, mcx.precompiled)
    }

    fn compile_codegen_unit(&self, tcx: TyCtxt<'_>, cgu_name: Symbol, _bitcode_needed: bool) -> (ModuleCodegen<NanoModule>, u64) {
        if let Some(lowered) = take_prelowered(cgu_name.as_str()) {
            return lowered;
        }
        with_active_pool(tcx, |pool| compile_unit(tcx, cgu_name, pool, false))
    }
}

impl WriteBackendMethods for Driver {
    type Module = NanoModule;
    type ModuleBuffer = NanoBuffer;
    type TargetMachine = ();
    type ThinData = ();

    fn target_machine_factory(&self, _sess: &Session) -> TargetMachineFactoryFn<Self> {
        Arc::new(|_, _| ())
    }

    fn optimize_and_codegen_fat_lto(
        _sess: &Session,
        cgcx: &CodegenContext,
        shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        exported_symbols_for_lto: &[String],
        each_linked_rlib_for_lto: &[PathBuf],
        modules: Vec<FatLtoInput<Self>>,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        let mut named: Vec<(String, NanoModule)> = Vec::with_capacity(modules.len());
        for input in modules {
            match input {
                FatLtoInput::InMemory(module) => {
                    named.push((module.name, module.module_llvm));
                }
                FatLtoInput::Serialized { .. } => dcx.handle().fatal(format!(
                    "{UNSUPPORTED_PREFIX} -C lto with modules cached by incremental compilation"
                )),
            }
        }
        named.sort_by(|a, b| a.0.cmp(&b.0));
        let first_name = named.first().map(|(n, _)| n.clone());
        let parts: Vec<NanoModule> = named.into_iter().map(|(_, m)| m).collect();
        let name = format!("{}.lto", first_name.unwrap_or_else(|| "lto".to_string()));
        let allow_merged_sections = !cgcx
            .crate_types
            .iter()
            .any(|kind| matches!(kind, rustc_structures::CrateType::StaticLib | rustc_structures::CrateType::Rlib));
        let emitted = match crate::ltocache::fat_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto, allow_merged_sections) {
            Ok(crate::ltocache::Output::Object(bytes)) => write_compiled(cgcx, bytes, ModuleKind::Regular, name),
            Ok(crate::ltocache::Output::Module(module)) => emit_module(cgcx, *module, ModuleKind::Regular, name),
            Err(error) => Err(error),
        };
        emitted.unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn run_thin_lto(
        cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _incr_comp_session: Option<&BorrowedIncrCompSession>,
        dcx: rustc_errors::DiagCtxtHandle<'_>,
        exported_symbols_for_lto: &[String],
        each_linked_rlib_for_lto: &[PathBuf],
        modules: Vec<ThinLtoInput<Self>>,
    ) -> (Vec<ThinModule<Self>>, Vec<WorkProduct>) {
        let mut named: Vec<(String, NanoModule)> = Vec::with_capacity(modules.len());
        for input in modules {
            let ThinLtoInput::Red {
                name: part_name,
                buffer: SerializedModule::Local(buffer),
            } = input
            else {
                dcx.fatal(format!(
                    "{UNSUPPORTED_PREFIX} thin LTO with modules cached by incremental compilation"
                ));
            };
            let Some(module) = buffer.0.into_inner().ok().flatten() else {
                dcx.fatal("nanorust: thin LTO module taken twice");
            };
            named.push((part_name, module));
        }
        named.sort_by(|a, b| a.0.cmp(&b.0));
        let first_name = named.first().map(|(n, _)| n.clone());
        let parts: Vec<NanoModule> = named.into_iter().map(|(_, m)| m).collect();
        let allow_merged_sections = !cgcx
            .crate_types
            .iter()
            .any(|kind| matches!(kind, rustc_structures::CrateType::StaticLib | rustc_structures::CrateType::Rlib));
        let merged = merge_for_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto, allow_merged_sections)
            .unwrap_or_else(|error| dcx.fatal(error));
        let name =
            std::ffi::CString::new(format!("{}.lto", first_name.unwrap_or_else(|| "thin".to_string()))).expect("module names have no NUL");
        let shared = Arc::new(ThinShared {
            data: (),
            modules: vec![SerializedModule::Local(NanoBuffer(std::sync::Mutex::new(Some(merged))))],
            module_names: vec![name],
        });
        (vec![ThinModule { shared, idx: 0 }], vec![])
    }

    fn optimize(
        _cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        _shared_emitter: &SharedEmitter,
        _module: &mut ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) {
    }

    fn optimize_and_codegen_thin(
        cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        shared_emitter: &SharedEmitter,
        _tm_factory: TargetMachineFactoryFn<Self>,
        thin: ThinModule<Self>,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        let SerializedModule::Local(buffer) = &thin.shared.modules[thin.idx] else {
            dcx.handle().fatal(format!("{UNSUPPORTED_PREFIX} thin LTO with serialized modules"));
        };
        let Some(module) = buffer.0.lock().ok().and_then(|mut slot| slot.take()) else {
            dcx.handle().fatal("nanorust: thin LTO module taken twice");
        };
        emit_module(cgcx, module, ModuleKind::Regular, thin.name().to_owned()).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn codegen(
        cgcx: &CodegenContext,
        _prof: &SelfProfilerRef,
        shared_emitter: &SharedEmitter,
        module: ModuleCodegen<Self::Module>,
        _config: &ModuleConfig,
    ) -> CompiledModule {
        let dcx = DiagCtxt::new(Box::new(shared_emitter.clone()));
        emit_module(cgcx, module.module_llvm, module.kind, module.name).unwrap_or_else(|error| dcx.handle().fatal(error))
    }

    fn serialize_module(module: Self::Module, _is_thin: bool) -> Self::ModuleBuffer {
        NanoBuffer(std::sync::Mutex::new(Some(module)))
    }
}
