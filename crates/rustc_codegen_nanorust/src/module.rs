use crate::lower::{R, Unsupported, unsupported};
use nanorust_ir::{
    AbiParam, Block, CallConv, Data, DataId, FuncId, Linkage, Module, ParamKind, Signature, SymbolRef, Type, Value, Visibility,
};
use rustc_abi::{HasDataLayout, TargetDataLayout, VariantIdx};
use rustc_ast::Mutability;
use rustc_attr_ir::LangItem;
use rustc_attr_ir::Linkage as RLinkage;
use rustc_data_structures::fx::{FxHashMap, FxHashSet, FxHasher};
use rustc_hir::def_id::DefId;
use rustc_middle::dep_graph::{DepKind, DepNodeIndex};
use rustc_middle::middle::codegen_fn_attrs::{CodegenFnAttrFlags, CodegenFnAttrs};
use rustc_middle::mir::interpret::{AllocId, ConstAllocation};
use rustc_middle::mir::{BasicBlock, ConstValue};
use rustc_middle::mono::{MonoItem, MonoItemData, Visibility as RVisibility};
use rustc_middle::ty::layout::{FnAbiError, FnAbiOf, FnAbiOfHelpers, FnAbiRequest, HasTyCtxt, HasTypingEnv, LayoutError, LayoutOfHelpers};
use rustc_middle::ty::{self, Instance, InstanceKind, Ty, TyCtxt};
use rustc_span::Span;
use rustc_target::callconv::FnAbi;
use rustc_target::spec::{HasTargetSpec, Target};
use rustc_type_ir::Flags;
use std::borrow::Cow;

const ERASE_REGION_FLAGS: ty::TypeFlags = ty::TypeFlags::HAS_FREE_REGIONS
    .union(ty::TypeFlags::HAS_RE_BOUND)
    .union(ty::TypeFlags::HAS_RE_INFER)
    .union(ty::TypeFlags::HAS_RE_PLACEHOLDER)
    .union(ty::TypeFlags::HAS_RE_ERROR);

#[derive(Clone, Copy)]
pub struct FnAttrSummary {
    pub features: u64,
    pub inline: nanorust_ir::InlineHint,
    pub cold: bool,
    pub naked: bool,
    pub track_caller: bool,
    pub align: u32,
}

fn summarize_attrs(attrs: &CodegenFnAttrs) -> FnAttrSummary {
    let mut features = 0u64;
    for feature in attrs.target_features.iter() {
        features |= feature_bit(feature.name.as_str());
    }
    let inline = match attrs.inline {
        rustc_attr_ir::InlineAttr::None => nanorust_ir::InlineHint::None,
        rustc_attr_ir::InlineAttr::Hint => nanorust_ir::InlineHint::Hint,
        rustc_attr_ir::InlineAttr::Never => nanorust_ir::InlineHint::Never,
        _ => nanorust_ir::InlineHint::Always,
    };
    FnAttrSummary {
        features,
        inline,
        cold: attrs.flags.contains(CodegenFnAttrFlags::COLD),
        naked: attrs.flags.contains(CodegenFnAttrFlags::NAKED),
        track_caller: attrs.flags.contains(CodegenFnAttrFlags::TRACK_CALLER),
        align: attrs.alignment.map_or(0, |align| align.bytes().min(u64::from(u32::MAX)) as u32),
    }
}

#[derive(Copy, Clone)]
pub struct LayoutCx<'tcx>(pub TyCtxt<'tcx>);

impl<'tcx> LayoutOfHelpers<'tcx> for LayoutCx<'tcx> {
    fn handle_layout_err(&self, err: LayoutError<'tcx>, span: Span, ty: Ty<'tcx>) -> ! {
        self.0.dcx().span_fatal(span, format!("nanorust: layout of {ty}: {err}"))
    }
}

impl<'tcx> FnAbiOfHelpers<'tcx> for LayoutCx<'tcx> {
    fn handle_fn_abi_err(&self, err: FnAbiError<'tcx>, span: Span, req: FnAbiRequest<'tcx>) -> ! {
        self.0.dcx().span_fatal(span, format!("nanorust: fn abi of {req:?}: {err:?}"))
    }
}

impl<'tcx> HasTyCtxt<'tcx> for LayoutCx<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.0
    }
}

impl<'tcx> HasDataLayout for LayoutCx<'tcx> {
    fn data_layout(&self) -> &TargetDataLayout {
        &self.0.data_layout
    }
}

impl<'tcx> HasTypingEnv<'tcx> for LayoutCx<'tcx> {
    fn typing_env(&self) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::fully_monomorphized()
    }
}

impl<'tcx> HasTargetSpec for LayoutCx<'tcx> {
    fn target_spec(&self) -> &Target {
        &self.0.sess.target
    }
}

thread_local! {
    static QUERY_NANOS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[inline]
pub fn query<T>(run: impl FnOnce() -> T) -> T {
    if !crate::driver::components() {
        return run();
    }
    query_timed(run)
}

#[inline(never)]
fn query_timed<T>(run: impl FnOnce() -> T) -> T {
    let start = std::time::Instant::now();
    let value = run();
    let spent = start.elapsed().as_nanos() as u64;
    QUERY_NANOS.with(|nanos| nanos.set(nanos.get() + spent));
    value
}

pub fn query_nanos() -> u64 {
    QUERY_NANOS.with(std::cell::Cell::get)
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TodoItem {
    Alloc(AllocId),
    Static(DefId),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SwapCallKind {
    None,
    Bytes,
    Typed,
}

pub type FieldKey<'tcx> = (Ty<'tcx>, rustc_abi::Layout<'tcx>, usize);
pub type VariantKey<'tcx> = (Ty<'tcx>, rustc_abi::Layout<'tcx>, VariantIdx);
pub type FnAbiRef<'tcx> = &'tcx FnAbi<'tcx, Ty<'tcx>>;
pub type DepShardedMap<K, V> = ShardedMap<K, (V, DepNodeIndex)>;

const CACHE_SHARDS: usize = 64;

pub struct ShardedMap<K, V> {
    shards: [std::sync::Mutex<FxHashMap<K, V>>; CACHE_SHARDS],
}

impl<K: Eq + std::hash::Hash, V> Default for ShardedMap<K, V> {
    fn default() -> Self {
        Self {
            shards: std::array::from_fn(|_| std::sync::Mutex::new(FxHashMap::default())),
        }
    }
}

impl<K: Eq + std::hash::Hash, V: Clone> ShardedMap<K, V> {
    #[inline]
    fn shard(&self, key: &K) -> usize {
        use std::hash::Hasher;
        let mut h = FxHasher::default();
        key.hash(&mut h);
        ((h.finish() >> 48) as usize) & (CACHE_SHARDS - 1)
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<V> {
        let map = self.shards[self.shard(key)]
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        map.get(key).cloned()
    }

    #[inline]
    pub fn insert(&self, key: K, value: V) {
        let idx = self.shard(&key);
        let mut map = self.shards[idx].lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        map.insert(key, value);
    }
}

pub struct LocalCacheMap<K, V> {
    map: FxHashMap<K, (V, DepNodeIndex, u32)>,
}

impl<K: Eq + std::hash::Hash, V> Default for LocalCacheMap<K, V> {
    fn default() -> Self {
        Self { map: FxHashMap::default() }
    }
}

impl<K: Eq + std::hash::Hash, V: Clone> LocalCacheMap<K, V> {
    #[inline]
    pub fn get(&mut self, key: &K, epoch: u32, tcx: TyCtxt<'_>, incremental: bool) -> Option<V> {
        let entry = self.map.get_mut(key)?;
        if incremental && entry.2 != epoch {
            entry.2 = epoch;
            if entry.1 != DepNodeIndex::ZERO {
                tcx.dep_graph.read_index(entry.1);
            }
        }
        Some(entry.0.clone())
    }

    #[inline]
    pub fn insert(&mut self, key: K, value: V, dep: DepNodeIndex, epoch: u32) {
        self.map.insert(key, (value, dep, epoch));
    }

    pub fn clear(&mut self) {
        self.map.clear();
    }
}

#[derive(Clone)]
pub enum CachedTarget {
    Func(String),
    Data(String),
    Extern(String),
}

#[derive(Clone)]
pub struct CachedReloc {
    pub offset: u64,
    pub kind: nanorust_backend::ObjectRelocKind,
    pub target: CachedTarget,
    pub addend: i64,
}

#[derive(Clone)]
pub struct CachedCompiledFn {
    pub base: nanorust_backend::CompiledFunction,
    pub relocs: Vec<CachedReloc>,
    pub personality: Option<CachedTarget>,
}

#[derive(Default)]
pub struct CrateCompiledCache {
    pub funcs: ShardedMap<String, std::sync::Arc<CachedCompiledFn>>,
}

const PRIM_LAYOUTS_LEN: usize = 23;
const PRIM_UNIT: usize = 17;
const PRIM_THIN_REF: usize = 18;
const PRIM_THIN_PTR: usize = 19;
const PRIM_SLICE_REF: usize = 20;
const PRIM_SLICE_PTR: usize = 21;
const PRIM_FN_PTR: usize = 22;

#[inline]
fn prim_layout_index<'tcx>(ty: Ty<'tcx>) -> Option<usize> {
    match ty.kind() {
        ty::Bool => Some(0),
        ty::Char => Some(1),
        ty::Int(ty::IntTy::Isize) => Some(2),
        ty::Int(ty::IntTy::I8) => Some(3),
        ty::Int(ty::IntTy::I16) => Some(4),
        ty::Int(ty::IntTy::I32) => Some(5),
        ty::Int(ty::IntTy::I64) => Some(6),
        ty::Int(ty::IntTy::I128) => Some(7),
        ty::Uint(ty::UintTy::Usize) => Some(8),
        ty::Uint(ty::UintTy::U8) => Some(9),
        ty::Uint(ty::UintTy::U16) => Some(10),
        ty::Uint(ty::UintTy::U32) => Some(11),
        ty::Uint(ty::UintTy::U64) => Some(12),
        ty::Uint(ty::UintTy::U128) => Some(13),
        ty::Float(ty::FloatTy::F32) => Some(14),
        ty::Float(ty::FloatTy::F64) => Some(15),
        ty::Never => Some(16),
        ty::Tuple(fields) if fields.is_empty() => Some(PRIM_UNIT),
        _ => None,
    }
}

#[inline]
fn is_trivially_sized<'tcx>(ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::RawPtr(..)
        | ty::Ref(..)
        | ty::FnDef(..)
        | ty::FnPtr(..)
        | ty::Never
        | ty::Array(..)
        | ty::Closure(..)
        | ty::CoroutineClosure(..)
        | ty::Coroutine(..)
        | ty::CoroutineWitness(..)
        | ty::Foreign(..) => true,
        ty::Tuple(fields) => fields.last().is_none_or(|&last| is_trivially_sized(last)),
        ty::Adt(def, _) => def.is_enum() || def.is_union() || (def.is_struct() && def.non_enum_variant().fields.is_empty()),
        _ => false,
    }
}

fn build_prim_layouts<'tcx>(tcx: TyCtxt<'tcx>) -> [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN] {
    let lcx = LayoutCx(tcx);
    let thin_ref = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.u8);
    let thin_ptr = Ty::new_imm_ptr(tcx, tcx.types.u8);
    let slice_u8 = Ty::new_slice(tcx, tcx.types.u8);
    let slice_ref = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, slice_u8);
    let slice_ptr = Ty::new_imm_ptr(tcx, slice_u8);
    let fn_ptr = Ty::new_fn_ptr(
        tcx,
        ty::Binder::dummy(tcx.mk_fn_sig_rust_abi([], tcx.types.unit, rustc_hir::Safety::Safe)),
    );
    let prims = [
        tcx.types.bool,
        tcx.types.char,
        tcx.types.isize,
        tcx.types.i8,
        tcx.types.i16,
        tcx.types.i32,
        tcx.types.i64,
        tcx.types.i128,
        tcx.types.usize,
        tcx.types.u8,
        tcx.types.u16,
        tcx.types.u32,
        tcx.types.u64,
        tcx.types.u128,
        tcx.types.f32,
        tcx.types.f64,
        tcx.types.never,
        tcx.types.unit,
        thin_ref,
        thin_ptr,
        slice_ref,
        slice_ptr,
        fn_ptr,
    ];
    let mut out = [None; PRIM_LAYOUTS_LEN];
    for (index, ty) in prims.into_iter().enumerate() {
        out[index] = Some(rustc_middle::ty::layout::LayoutOf::layout_of(&lcx, ty));
    }
    out
}

#[derive(Default)]
pub struct SharedQueryCache<'tcx> {
    pub prim_layouts: [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN],
    pub base_features: u64,
    pub layouts: ShardedMap<Ty<'tcx>, (rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>, DepNodeIndex)>,
    pub fn_abis: ShardedMap<Instance<'tcx>, (&'tcx FnAbi<'tcx, Ty<'tcx>>, DepNodeIndex)>,
    pub fn_ptr_abis: DepShardedMap<(ty::PolyFnSig<'tcx>, &'tcx ty::List<Ty<'tcx>>), FnAbiRef<'tcx>>,
    pub symbols: ShardedMap<Instance<'tcx>, (&'tcx str, DepNodeIndex)>,
    pub resolved: ShardedMap<(DefId, ty::GenericArgs<'tcx>), (Instance<'tcx>, DepNodeIndex)>,
    pub drop_glues: ShardedMap<Ty<'tcx>, (Instance<'tcx>, DepNodeIndex)>,
    pub signatures: ShardedMap<usize, Signature>,
    pub attrs: ShardedMap<InstanceKind<'tcx>, (FnAttrSummary, DepNodeIndex)>,
    pub fn_attrs: ShardedMap<DefId, (&'tcx CodegenFnAttrs, DepNodeIndex)>,
    pub instance_mirs: ShardedMap<InstanceKind<'tcx>, (&'tcx rustc_middle::mir::Body<'tcx>, DepNodeIndex)>,
    pub alloc_names: ShardedMap<AllocId, Option<std::sync::Arc<str>>>,
    pub fn_ptr_instances: ShardedMap<(DefId, ty::GenericArgs<'tcx>), (Option<Instance<'tcx>>, DepNodeIndex)>,
    pub closure_instances: ShardedMap<(DefId, ty::GenericArgs<'tcx>), (Instance<'tcx>, DepNodeIndex)>,
    pub def_path_hashes: ShardedMap<DefId, (u64, u64)>,
    pub needs_drop: ShardedMap<Ty<'tcx>, (bool, DepNodeIndex)>,
    pub type_flags: ShardedMap<Ty<'tcx>, (u8, DepNodeIndex)>,
    pub has_meta: ShardedMap<Ty<'tcx>, (bool, DepNodeIndex)>,
}

#[derive(Default)]
pub struct QueryCache<'tcx> {
    pub dep_epoch: u32,
    pub layouts: LocalCacheMap<Ty<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub fn_abis: LocalCacheMap<Instance<'tcx>, &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub caller_locations: LocalCacheMap<Span, ConstValue>,
    pub fn_abi_extra: LocalCacheMap<(Instance<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fn_ptr_abis: LocalCacheMap<(ty::PolyFnSig<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fields: LocalCacheMap<FieldKey<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub variants: LocalCacheMap<VariantKey<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub symbols: LocalCacheMap<Instance<'tcx>, &'tcx str>,
    pub resolved: LocalCacheMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub drop_glues: LocalCacheMap<Ty<'tcx>, Instance<'tcx>>,
    pub has_meta: LocalCacheMap<Ty<'tcx>, bool>,
    pub vtables: LocalCacheMap<(Ty<'tcx>, Option<ty::ExistentialTraitRef<'tcx>>), AllocId>,
    pub signatures: FxHashMap<usize, Signature>,
    pub attrs: LocalCacheMap<InstanceKind<'tcx>, FnAttrSummary>,
    pub fn_attrs: LocalCacheMap<DefId, &'tcx CodegenFnAttrs>,
    pub fn_sig_info: LocalCacheMap<DefId, (bool, bool, usize)>,
    pub instance_mirs: LocalCacheMap<InstanceKind<'tcx>, &'tcx rustc_middle::mir::Body<'tcx>>,
    pub erased_tys: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub instantiated_tys: LocalCacheMap<(ty::GenericArgs<'tcx>, Ty<'tcx>), Ty<'tcx>>,
    pub erased_consts: FxHashMap<rustc_middle::mir::Const<'tcx>, rustc_middle::mir::Const<'tcx>>,
    pub instantiated_consts: LocalCacheMap<(ty::GenericArgs<'tcx>, rustc_middle::mir::Const<'tcx>), rustc_middle::mir::Const<'tcx>>,
    pub lang_items: LocalCacheMap<LangItem, DefId>,
    pub item_names: LocalCacheMap<DefId, rustc_span::Symbol>,
    pub swap_call_kinds: FxHashMap<DefId, SwapCallKind>,
    pub type_flags: LocalCacheMap<Ty<'tcx>, u8>,
    pub alloc_names: FxHashMap<AllocId, Option<std::sync::Arc<str>>>,
    pub discriminants: LocalCacheMap<(Ty<'tcx>, VariantIdx), Option<u128>>,
    pub struct_tails: LocalCacheMap<Ty<'tcx>, Ty<'tcx>>,
    pub lockstep_tails: LocalCacheMap<(Ty<'tcx>, Ty<'tcx>), (Ty<'tcx>, Ty<'tcx>)>,
    pub eval_consts: LocalCacheMap<rustc_middle::mir::UnevaluatedConst<'tcx>, ConstValue>,
    pub eval_ty_consts: LocalCacheMap<(Ty<'tcx>, ty::Const<'tcx>), ConstValue>,
    pub fn_ptr_instances: LocalCacheMap<(DefId, ty::GenericArgs<'tcx>), Option<Instance<'tcx>>>,
    pub closure_instances: LocalCacheMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub supertrait_slots: LocalCacheMap<(Ty<'tcx>, Ty<'tcx>), Option<usize>>,
    pub global_allocs: LocalCacheMap<AllocId, rustc_middle::mir::interpret::GlobalAlloc<'tcx>>,
    pub static_inits: LocalCacheMap<DefId, Option<ConstAllocation<'tcx>>>,
    pub static_muts: LocalCacheMap<(DefId, Mutability), bool>,
    pub def_path_hashes: FxHashMap<DefId, (u64, u64)>,
    pub needs_tl_shim: LocalCacheMap<DefId, bool>,
    pub needs_drop: LocalCacheMap<Ty<'tcx>, bool>,
    pub validity_reqs: LocalCacheMap<(rustc_middle::ty::layout::ValidityRequirement, Ty<'tcx>), bool>,
    pub intrinsics: LocalCacheMap<DefId, Option<rustc_middle::ty::IntrinsicDef>>,
    pub crate_hashes: LocalCacheMap<rustc_hir::def_id::CrateNum, u128>,
    pub mono_ty_hashes: FxHashMap<Ty<'tcx>, Option<([u64; 2], u8)>>,
    pub caller_location_ty: Option<Ty<'tcx>>,
    pub lower_scratch: LowerScratch<'tcx>,
    pub verify: nanorust_ir::VerifyScratch,
    pub instances: FxHashMap<Instance<'tcx>, FuncId>,
    pub names: FxHashMap<Cow<'tcx, str>, SymbolRef>,
    pub statics: FxHashMap<DefId, (DataId, bool)>,
    pub allocs: FxHashMap<AllocId, DataId>,
    pub todo: Vec<TodoItem>,
    pub done: FxHashSet<TodoItem>,
    pub func_origins: Vec<Option<FuncOrigin<'tcx>>>,
    pub data_origins: Vec<Option<DataOrigin>>,
    pub sig_ids: FxHashMap<usize, nanorust_ir::SigId>,
    pub replay_funcs: Vec<FuncId>,
    pub replay_datas: Vec<DataId>,
    pub replay_sigs: Vec<nanorust_ir::SigId>,
    pub record_func_index: FxHashMap<FuncId, FuncId>,
    pub record_data_index: FxHashMap<DataId, DataId>,
    pub record_sig_index: FxHashMap<nanorust_ir::SigId, nanorust_ir::SigId>,
}

#[derive(Clone)]
pub enum FuncOrigin<'tcx> {
    Instance(Instance<'tcx>),
    Lib { name: String, sig: Signature },
}

#[derive(Clone, Copy)]
pub enum DataOrigin {
    Alloc(AllocId, Mutability),
    Static(DefId),
}

pub struct CachedBody<'tcx> {
    body: nanorust_ir::Body,
    funcs: Vec<FuncOrigin<'tcx>>,
    datas: Vec<DataOrigin>,
    sigs: Vec<Signature>,
    dep_node: DepNodeIndex,
}

pub struct LoweredCache<'tcx> {
    shared_instances: FxHashSet<Instance<'tcx>>,
    bodies: ShardedMap<Instance<'tcx>, std::sync::Arc<CachedBody<'tcx>>>,
}

impl<'tcx> LoweredCache<'tcx> {
    fn for_crate(tcx: TyCtxt<'tcx>) -> Option<std::sync::Arc<Self>> {
        let units = tcx.collect_and_partition_mono_items(()).codegen_units;
        if units.len() < 2 {
            return None;
        }
        let mut seen: FxHashSet<Instance<'tcx>> = FxHashSet::default();
        let mut shared_instances: FxHashSet<Instance<'tcx>> = FxHashSet::default();
        for unit in units {
            for item in unit.items().keys() {
                if let MonoItem::Fn(instance) = *item
                    && !seen.insert(instance)
                {
                    shared_instances.insert(instance);
                }
            }
        }
        if shared_instances.is_empty() {
            return None;
        }
        Some(std::sync::Arc::new(Self {
            shared_instances,
            bodies: ShardedMap::default(),
        }))
    }
}

impl<'tcx> QueryCache<'tcx> {
    pub fn clear_cgu_local(&mut self) {
        self.caller_locations.clear();
        self.fn_abi_extra.clear();
        self.fields.clear();
        self.variants.clear();
        self.has_meta.clear();
        self.vtables.clear();
        self.fn_sig_info.clear();
        self.instantiated_tys.clear();
        self.instantiated_consts.clear();
        self.lang_items.clear();
        self.item_names.clear();
        self.swap_call_kinds.clear();
        self.type_flags.clear();
        self.discriminants.clear();
        self.struct_tails.clear();
        self.lockstep_tails.clear();
        self.eval_consts.clear();
        self.eval_ty_consts.clear();
        self.supertrait_slots.clear();
        self.global_allocs.clear();
        self.static_inits.clear();
        self.static_muts.clear();
        self.needs_tl_shim.clear();
        self.needs_drop.clear();
        self.caller_location_ty = None;
    }

    pub fn clear_dep(&mut self) {
        self.layouts.clear();
        self.fn_abis.clear();
        self.fn_ptr_abis.clear();
        self.symbols.clear();
        self.resolved.clear();
        self.drop_glues.clear();
        self.attrs.clear();
        self.fn_attrs.clear();
        self.instance_mirs.clear();
        self.fn_ptr_instances.clear();
        self.closure_instances.clear();
        self.clear_cgu_local();
    }
}

pub struct CachePool<'tcx> {
    caches: std::sync::Mutex<Vec<QueryCache<'tcx>>>,
    shared: std::sync::Arc<SharedQueryCache<'tcx>>,
    lowered: Option<std::sync::Arc<LoweredCache<'tcx>>>,
    compiled: Option<std::sync::Arc<CrateCompiledCache>>,
    mono_info: std::sync::OnceLock<Option<std::sync::Arc<crate::monoprelower::MonoCrateInfo>>>,
    incremental: bool,
}

fn is_host_dev_opt(tcx: TyCtxt<'_>) -> bool {
    if tcx.sess.opts.optimize != rustc_session::config::OptLevel::More
        || !tcx.sess.opts.debug_assertions
        || tcx.sess.opts.cg.debuginfo != rustc_session::config::DebugInfo::None
        || !matches!(
            tcx.sess.opts.cg.lto,
            rustc_session::config::LtoCli::No | rustc_session::config::LtoCli::Unspecified
        )
        || std::env::var_os("NANORUST_FNCACHE").is_some()
    {
        return false;
    }
    let Ok(host_crates) = std::env::var("NANORUST_HOST_CRATES") else {
        return false;
    };
    let crate_name = tcx.crate_name(rustc_span::def_id::LOCAL_CRATE);
    let name = crate_name.as_str();
    name == "build_script_build"
        || tcx.crate_types().contains(&rustc_structures::CrateType::ProcMacro)
        || host_crates.split(',').any(|entry| entry == name)
}

impl<'tcx> CachePool<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        nanorust_backend::set_host_fast_opt(is_host_dev_opt(tcx));
        let incremental = tcx.dep_graph.is_fully_enabled();
        let mut base_features = 0u64;
        for feature in tcx.sess.internal_target_features.iter() {
            base_features |= feature_bit(feature.as_str());
        }
        if base_features & nanorust_ir::features::CX16 == 0 {
            base_features |= nanorust_ir::features::NO_CX16;
        }
        let shared = SharedQueryCache {
            prim_layouts: build_prim_layouts(tcx),
            base_features,
            ..Default::default()
        };
        let lowered = LoweredCache::for_crate(tcx);
        let compiled = if lowered.is_some() && crate::fncache::open().is_none() {
            Some(std::sync::Arc::new(CrateCompiledCache::default()))
        } else {
            None
        };
        Self {
            caches: std::sync::Mutex::new(Vec::new()),
            shared: std::sync::Arc::new(shared),
            lowered,
            compiled,
            mono_info: std::sync::OnceLock::new(),
            incremental,
        }
    }

    pub fn mono_info(
        &self,
        tcx: TyCtxt<'tcx>,
        target: nanorust_backend::Target,
        opt: nanorust_backend::OptLevel,
    ) -> Option<std::sync::Arc<crate::monoprelower::MonoCrateInfo>> {
        self.mono_info
            .get_or_init(|| {
                let shared = (!self.incremental).then_some(self.shared.as_ref());
                crate::monoprelower::crate_info(tcx, target, opt, shared)
            })
            .as_ref()
            .map(std::sync::Arc::clone)
    }

    pub fn shared(&self) -> std::sync::Arc<SharedQueryCache<'tcx>> {
        std::sync::Arc::clone(&self.shared)
    }

    pub fn shared_ref(&self) -> &SharedQueryCache<'tcx> {
        &self.shared
    }

    pub fn lowered(&self) -> Option<std::sync::Arc<LoweredCache<'tcx>>> {
        self.lowered.as_ref().map(std::sync::Arc::clone)
    }

    pub fn compiled(&self) -> Option<std::sync::Arc<CrateCompiledCache>> {
        self.compiled.as_ref().map(std::sync::Arc::clone)
    }

    pub fn take(&self) -> QueryCache<'tcx> {
        let mut cache = self
            .caches
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .pop()
            .unwrap_or_default();
        if self.incremental {
            cache.clear_cgu_local();
            let next = cache.dep_epoch.wrapping_add(1);
            if next == 0 {
                cache.clear_dep();
                cache.dep_epoch = 1;
            } else {
                cache.dep_epoch = next;
            }
        }
        cache
    }

    pub fn put(&self, cache: QueryCache<'tcx>) {
        self.caches.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(cache);
    }
}

#[derive(Default)]
pub struct LowerScratch<'tcx> {
    pub builder: nanorust_ir::FunctionBuilderScratch,
    pub blocks: Vec<Option<Block>>,
    pub extra_trap_blocks: Vec<BasicBlock>,
    pub reachable: Vec<bool>,
    pub cold: Vec<bool>,
    pub local_used: Vec<bool>,
    pub field_checks: Vec<(rustc_middle::mir::Local, Option<rustc_abi::VariantIdx>, rustc_abi::FieldIdx)>,
    pub locals: Vec<crate::place::CPlace<'tcx>>,
    pub layouts: Vec<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub needs_addr: Vec<bool>,
    pub const_stores: Vec<u32>,
    pub const_operands: Vec<Option<&'tcx rustc_middle::mir::ConstOperand<'tcx>>>,
    pub const_disqualified: Vec<bool>,
    pub ssa_arg_disq: Vec<bool>,
    pub ssa_args: Vec<Option<crate::place::CValue<'tcx>>>,
    pub entry_params: Vec<Value>,
    pub call_results: Vec<Value>,
    pub pads: Vec<Option<Block>>,
    pub terminate_pads: Vec<((u8, Option<rustc_span::Span>), Block)>,
    pub empty_cleanup: Vec<bool>,
    pub worklist: Vec<BasicBlock>,
    pub rpo: Vec<BasicBlock>,
    pub unsealed_preds: Vec<u32>,
    pub succ_offsets: Vec<u32>,
    pub succ_data: Vec<BasicBlock>,
    pub dfs_stack: Vec<(BasicBlock, usize)>,
    pub mono_tys: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub call_args: Vec<Value>,
    pub call_values: Vec<(crate::place::CValue<'tcx>, bool)>,
    pub switch_cases: Vec<(u128, Block)>,
    pub cleanup_state: Vec<u8>,
    pub cleanup_path: Vec<usize>,
    pub shared_ptrs: Vec<Value>,
    pub fn_meta: Vec<(usize, FuncId, Linkage, Visibility, FnAttrSummary)>,
    pub naked: Vec<usize>,
    pub mono_hit_mask: Vec<bool>,
    pub mono_miss_keys: Vec<Option<(FuncId, nanorust_fncache::Key)>>,
    pub mono_ir_deferred: Vec<(FuncId, Instance<'tcx>, FnAttrSummary, Linkage, Visibility)>,
    pub mono_ir_misses: Vec<(FuncId, nanorust_fncache::Key)>,
    pub slot_plan: crate::lower::SlotPlanScratch,
}

pub struct ModuleCx<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub lcx: LayoutCx<'tcx>,
    pub module: Module,
    pub instances: FxHashMap<Instance<'tcx>, FuncId>,
    pub names: FxHashMap<Cow<'tcx, str>, SymbolRef>,
    pub statics: FxHashMap<DefId, (DataId, bool)>,
    pub allocs: FxHashMap<AllocId, DataId>,
    pub todo: Vec<TodoItem>,
    pub done: FxHashSet<TodoItem>,
    pub func_origins: Vec<Option<FuncOrigin<'tcx>>>,
    pub data_origins: Vec<Option<DataOrigin>>,
    pub sig_ids: FxHashMap<usize, nanorust_ir::SigId>,
    pub shared_funcs: Vec<bool>,
    pub unwind: bool,
    pub fast_debug: bool,
    pub incremental: bool,
    pub dep_epoch: u32,
    pub base_features: u64,
    pub func_aligns: std::collections::BTreeMap<String, u32>,
    pub objc_image_info: bool,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub mono_hits: Vec<crate::monoprelower::MonoHit>,
    pub mono_misses: Vec<(FuncId, nanorust_fncache::Key)>,
    pub mono_prelower: Option<crate::monoprelower::MonoConfig>,
    pub local_prefix: String,
    pub next_anon_alloc: usize,
    pub verify: nanorust_ir::VerifyScratch,
    pub lower_scratch: LowerScratch<'tcx>,
    pub prim_layouts: [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN],
    pub cache: std::cell::RefCell<QueryCache<'tcx>>,
    pub shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
    pub pure_shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
    pub lowered: Option<std::sync::Arc<LoweredCache<'tcx>>>,
}

pub fn map_linkage(linkage: RLinkage, visibility: RVisibility) -> R<(Linkage, Visibility)> {
    let visibility = match visibility {
        RVisibility::Default => Visibility::Default,
        RVisibility::Hidden => Visibility::Hidden,
        RVisibility::Protected => Visibility::Protected,
    };
    match linkage {
        RLinkage::External => Ok((Linkage::Export, visibility)),
        RLinkage::Internal => Ok((Linkage::Local, Visibility::Default)),
        RLinkage::WeakAny | RLinkage::WeakODR | RLinkage::LinkOnceAny | RLinkage::LinkOnceODR => Ok((Linkage::Weak, visibility)),
        other => unsupported(format!("linkage {other:?}")),
    }
}

pub fn scalar_type(tcx: TyCtxt<'_>, scalar: rustc_abi::Scalar) -> R<Type> {
    use rustc_abi::{Float, Integer, Primitive};
    match scalar.primitive() {
        Primitive::Int(integer, _) => Ok(match integer {
            Integer::I8 => Type::I8,
            Integer::I16 => Type::I16,
            Integer::I32 => Type::I32,
            Integer::I64 => Type::I64,
            Integer::I128 => Type::I128,
        }),
        Primitive::Float(Float::F32) => Ok(Type::F32),
        Primitive::Float(Float::F64) => Ok(Type::F64),
        Primitive::Float(other) => unsupported(format!("float type {other:?}")),
        Primitive::Pointer(_) => {
            if tcx.data_layout.pointer_size().bytes() != 8 {
                return unsupported("pointer width other than 64 bits");
            }
            Ok(Type::Ptr)
        }
    }
}

impl<'tcx> ModuleCx<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> ModuleCx<'tcx> {
        Self::new_with_cache(tcx, QueryCache::default(), None)
    }

    pub fn new_with_cache(
        tcx: TyCtxt<'tcx>,
        cache: QueryCache<'tcx>,
        shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
    ) -> ModuleCx<'tcx> {
        let base_features = match shared.as_ref() {
            Some(s) => s.base_features,
            None => {
                let mut bits = 0u64;
                for feature in tcx.sess.internal_target_features.iter() {
                    bits |= feature_bit(feature.as_str());
                }
                if bits & nanorust_ir::features::CX16 == 0 {
                    bits |= nanorust_ir::features::NO_CX16;
                }
                bits
            }
        };
        let prim_layouts = match shared.as_ref() {
            Some(s) => s.prim_layouts,
            None => build_prim_layouts(tcx),
        };
        let pure_shared = shared.clone();
        Self::new_inner(tcx, cache, base_features, prim_layouts, shared, pure_shared, None)
    }

    pub fn new_with_pool(tcx: TyCtxt<'tcx>, pool: &CachePool<'tcx>, use_shared: bool) -> ModuleCx<'tcx> {
        let shared_ref = pool.shared_ref();
        let base_features = shared_ref.base_features;
        let prim_layouts = shared_ref.prim_layouts;
        let shared = use_shared.then(|| pool.shared());
        let pure_shared = use_shared.then(|| pool.shared());
        let lowered = pool.lowered();
        Self::new_inner(tcx, pool.take(), base_features, prim_layouts, shared, pure_shared, lowered)
    }

    fn new_inner(
        tcx: TyCtxt<'tcx>,
        mut cache: QueryCache<'tcx>,
        base_features: u64,
        prim_layouts: [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN],
        shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
        pure_shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
        lowered: Option<std::sync::Arc<LoweredCache<'tcx>>>,
    ) -> ModuleCx<'tcx> {
        let lower_scratch = std::mem::take(&mut cache.lower_scratch);
        let verify = std::mem::take(&mut cache.verify);
        let instances = std::mem::take(&mut cache.instances);
        let names = std::mem::take(&mut cache.names);
        let statics = std::mem::take(&mut cache.statics);
        let allocs = std::mem::take(&mut cache.allocs);
        let todo = std::mem::take(&mut cache.todo);
        let done = std::mem::take(&mut cache.done);
        let func_origins = std::mem::take(&mut cache.func_origins);
        let data_origins = std::mem::take(&mut cache.data_origins);
        let sig_ids = std::mem::take(&mut cache.sig_ids);
        let host_dev_opt = is_host_dev_opt(tcx);
        nanorust_backend::set_host_fast_opt(host_dev_opt);
        let incremental = tcx.dep_graph.is_fully_enabled();
        let dep_epoch = cache.dep_epoch;
        ModuleCx {
            tcx,
            lcx: LayoutCx(tcx),
            module: Module::new(),
            instances,
            names,
            statics,
            allocs,
            todo,
            done,
            func_origins,
            data_origins,
            sig_ids,
            shared_funcs: Vec::new(),
            unwind: tcx.sess.panic_strategy().unwinds(),
            fast_debug: tcx.sess.opts.optimize == rustc_session::config::OptLevel::No || host_dev_opt,
            incremental,
            dep_epoch,
            base_features,
            func_aligns: std::collections::BTreeMap::new(),
            objc_image_info: false,
            precompiled: std::collections::BTreeMap::new(),
            mono_hits: Vec::new(),
            mono_misses: Vec::new(),
            mono_prelower: None,
            local_prefix: String::new(),
            next_anon_alloc: 0,
            verify,
            lower_scratch,
            prim_layouts,
            cache: std::cell::RefCell::new(cache),
            shared,
            pure_shared,
            lowered,
        }
    }

    pub fn into_cache(self) -> QueryCache<'tcx> {
        let mut cache = self.cache.into_inner();
        cache.lower_scratch = self.lower_scratch;
        cache.verify = self.verify;
        cache.instances = self.instances;
        cache.instances.clear();
        cache.names = self.names;
        cache.names.clear();
        cache.statics = self.statics;
        cache.statics.clear();
        cache.allocs = self.allocs;
        cache.allocs.clear();
        cache.todo = self.todo;
        cache.todo.clear();
        cache.done = self.done;
        cache.done.clear();
        cache.func_origins = self.func_origins;
        cache.func_origins.clear();
        cache.data_origins = self.data_origins;
        cache.data_origins.clear();
        cache.sig_ids = self.sig_ids;
        cache.sig_ids.clear();
        if self.incremental {
            cache.mono_ty_hashes.clear();
        }
        cache
    }

    #[inline]
    pub fn record_dep(&self, dep: DepNodeIndex) {
        if self.incremental && dep != DepNodeIndex::ZERO {
            self.tcx.dep_graph.read_index(dep);
        }
    }

    #[inline]
    pub fn query_dep<R>(&self, f: impl FnOnce() -> R) -> (R, DepNodeIndex) {
        if self.incremental {
            query(|| self.tcx.dep_graph.with_anon_task(self.tcx, DepKind::TraitSelect, f))
        } else {
            (query(f), DepNodeIndex::ZERO)
        }
    }

    #[inline]
    fn cached_query<K, V>(
        &self,
        local_map: impl for<'a> Fn(&'a mut QueryCache<'tcx>) -> &'a mut LocalCacheMap<K, V>,
        shared_map: impl for<'a> Fn(&'a SharedQueryCache<'tcx>) -> &'a ShardedMap<K, (V, DepNodeIndex)>,
        key: K,
        compute: impl FnOnce() -> V,
    ) -> V
    where
        K: Eq + std::hash::Hash + Clone,
        V: Clone,
    {
        if let Some(found) = local_map(&mut self.cache.borrow_mut()).get(&key, self.dep_epoch, self.tcx, self.incremental) {
            return found;
        }
        if let Some(shared) = &self.shared
            && let Some((found, dep)) = shared_map(shared).get(&key)
        {
            self.record_dep(dep);
            local_map(&mut self.cache.borrow_mut()).insert(key, found.clone(), dep, self.dep_epoch);
            return found;
        }
        let (found, dep) = self.query_dep(compute);
        if let Some(shared) = &self.shared {
            shared_map(shared).insert(key.clone(), (found.clone(), dep));
        }
        local_map(&mut self.cache.borrow_mut()).insert(key, found.clone(), dep, self.dep_epoch);
        found
    }

    #[inline]
    fn local_query<K, V>(
        &self,
        local_map: impl for<'a> Fn(&'a mut QueryCache<'tcx>) -> &'a mut LocalCacheMap<K, V>,
        key: K,
        compute: impl FnOnce() -> V,
    ) -> V
    where
        K: Eq + std::hash::Hash,
        V: Clone,
    {
        if let Some(found) = local_map(&mut self.cache.borrow_mut()).get(&key, self.dep_epoch, self.tcx, self.incremental) {
            return found;
        }
        let (found, dep) = self.query_dep(compute);
        local_map(&mut self.cache.borrow_mut()).insert(key, found.clone(), dep, self.dep_epoch);
        found
    }

    #[inline]
    pub fn mark_shared_func(&mut self, id: FuncId) {
        let idx = id.index();
        if idx >= self.shared_funcs.len() {
            self.shared_funcs.resize(idx + 1, false);
        }
        self.shared_funcs[idx] = true;
    }

    pub fn caller_location_const(&self, span: Span) -> ConstValue {
        self.local_query(|c| &mut c.caller_locations, span, || self.tcx.span_as_caller_location(span))
    }

    #[inline]
    pub fn set_func_origin(&mut self, id: FuncId, origin: FuncOrigin<'tcx>) {
        let idx = id.index();
        if idx >= self.func_origins.len() {
            self.func_origins.resize(idx + 1, None);
        }
        self.func_origins[idx] = Some(origin);
    }

    #[inline]
    pub fn set_data_origin(&mut self, id: DataId, origin: DataOrigin) {
        let idx = id.index();
        if idx >= self.data_origins.len() {
            self.data_origins.resize(idx + 1, None);
        }
        self.data_origins[idx] = Some(origin);
    }

    #[inline]
    pub fn should_cache_body(&self, instance: Instance<'tcx>) -> bool {
        self.lowered
            .as_ref()
            .is_some_and(|cache| cache.shared_instances.contains(&instance))
    }

    pub fn try_replay_cached_body(&mut self, func: FuncId, instance: Instance<'tcx>) -> R<bool> {
        let cached = match self.lowered.as_ref() {
            Some(cache) if cache.shared_instances.contains(&instance) => cache.bodies.get(&instance),
            _ => None,
        };
        let Some(cached) = cached else {
            return Ok(false);
        };
        let (mut func_map, mut data_map, mut sig_map) = {
            let mut c = self.cache.borrow_mut();
            (
                std::mem::take(&mut c.replay_funcs),
                std::mem::take(&mut c.replay_datas),
                std::mem::take(&mut c.replay_sigs),
            )
        };
        func_map.clear();
        data_map.clear();
        sig_map.clear();
        let res = (|| -> R<()> {
            for origin in &cached.funcs {
                let mapped = match origin {
                    FuncOrigin::Instance(callee) => self.get_func(*callee)?,
                    FuncOrigin::Lib { name, sig } => {
                        let id = self.declare_func(name, sig.clone(), Linkage::Import, Visibility::Default)?;
                        self.set_func_origin(id, origin.clone());
                        id
                    }
                };
                func_map.push(mapped);
            }
            for origin in &cached.datas {
                let mapped = match *origin {
                    DataOrigin::Alloc(alloc_id, mutability) => crate::constant::data_for_alloc(self, alloc_id, mutability)?,
                    DataOrigin::Static(def_id) => crate::constant::data_for_static(self, def_id)?,
                };
                data_map.push(mapped);
            }
            for sig in &cached.sigs {
                sig_map.push(self.module.add_sig(sig.clone()));
            }
            self.record_dep(cached.dep_node);
            let mut body = cached.body.clone();
            remap_body_ids(&mut body, &func_map, &data_map, &sig_map);
            self.module.funcs[func.index()].body = Some(body);
            Ok(())
        })();
        {
            let mut c = self.cache.borrow_mut();
            c.replay_funcs = func_map;
            c.replay_datas = data_map;
            c.replay_sigs = sig_map;
        }
        res?;
        self.mark_shared_func(func);
        Ok(true)
    }

    pub fn record_cached_body(&self, func: FuncId, instance: Instance<'tcx>, dep_node: DepNodeIndex) {
        let Some(cache) = self.lowered.as_ref() else {
            return;
        };
        if !cache.shared_instances.contains(&instance) || cache.bodies.get(&instance).is_some() {
            return;
        }
        let Some(orig_body) = self.module.funcs[func.index()].body.as_ref() else {
            return;
        };
        let mut body = orig_body.clone();
        let mut c = self.cache.borrow_mut();
        c.record_func_index.clear();
        c.record_data_index.clear();
        c.record_sig_index.clear();
        let mut funcs: Vec<FuncOrigin<'tcx>> = Vec::new();
        let mut datas: Vec<DataOrigin> = Vec::new();
        let mut sigs: Vec<Signature> = Vec::new();
        let mut ok = true;
        for inst in &mut body.insts {
            match inst {
                nanorust_ir::InstData::FuncAddr { func: id }
                | nanorust_ir::InstData::Call {
                    callee: nanorust_ir::Callee::Direct(id),
                    ..
                }
                | nanorust_ir::InstData::TailCall {
                    callee: nanorust_ir::Callee::Direct(id),
                    ..
                }
                | nanorust_ir::InstData::Invoke {
                    callee: nanorust_ir::Callee::Direct(id),
                    ..
                } => {
                    if let Some(&mapped) = c.record_func_index.get(id) {
                        *id = mapped;
                    } else if let Some(origin) = self.func_origins.get(id.index()).and_then(Option::as_ref) {
                        let mapped = FuncId::new(funcs.len());
                        funcs.push(origin.clone());
                        c.record_func_index.insert(*id, mapped);
                        *id = mapped;
                    } else {
                        ok = false;
                        break;
                    }
                }
                nanorust_ir::InstData::Call {
                    callee: nanorust_ir::Callee::Indirect(sig_id),
                    ..
                }
                | nanorust_ir::InstData::TailCall {
                    callee: nanorust_ir::Callee::Indirect(sig_id),
                    ..
                }
                | nanorust_ir::InstData::Invoke {
                    callee: nanorust_ir::Callee::Indirect(sig_id),
                    ..
                } => {
                    if let Some(&mapped) = c.record_sig_index.get(sig_id) {
                        *sig_id = mapped;
                    } else {
                        let mapped = nanorust_ir::SigId::new(sigs.len());
                        sigs.push(self.module.sig(*sig_id).clone());
                        c.record_sig_index.insert(*sig_id, mapped);
                        *sig_id = mapped;
                    }
                }
                nanorust_ir::InstData::DataAddr { data: id, .. } | nanorust_ir::InstData::TlsAddr { data: id } => {
                    if let Some(&mapped) = c.record_data_index.get(id) {
                        *id = mapped;
                    } else if let Some(&origin) = self.data_origins.get(id.index()).and_then(Option::as_ref) {
                        let mapped = DataId::new(datas.len());
                        datas.push(origin);
                        c.record_data_index.insert(*id, mapped);
                        *id = mapped;
                    } else {
                        ok = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        drop(c);
        if ok {
            cache.bodies.insert(
                instance,
                std::sync::Arc::new(CachedBody {
                    body,
                    funcs,
                    datas,
                    sigs,
                    dep_node,
                }),
            );
        }
    }

    #[inline]
    pub fn fn_abi(&self, instance: Instance<'tcx>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        self.cached_query(
            |c| &mut c.fn_abis,
            |s| &s.fn_abis,
            instance,
            || self.lcx.fn_abi_of_instance(instance, ty::List::empty()),
        )
    }

    pub fn fn_abi_extra(&self, instance: Instance<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        if extra.is_empty() {
            return self.fn_abi(instance);
        }
        self.local_query(
            |c| &mut c.fn_abi_extra,
            (instance, extra),
            || self.lcx.fn_abi_of_instance(instance, extra),
        )
    }

    pub fn fn_abi_of_fn_ptr(&self, sig: ty::PolyFnSig<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        self.cached_query(
            |c| &mut c.fn_ptr_abis,
            |s| &s.fn_ptr_abis,
            (sig, extra),
            || self.lcx.fn_abi_of_fn_ptr(sig, extra),
        )
    }

    #[inline]
    pub fn field_layout(&self, layout: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>, index: usize) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        match *layout.ty.kind() {
            ty::Tuple(elems) if index < elems.len() => return self.layout_of(elems[index]),
            ty::Array(elem, _) | ty::Slice(elem) => return self.layout_of(elem),
            ty::Str => return self.layout_of(self.tcx.types.u8),
            ty::Closure(_, args) => {
                if let ty::Tuple(elems) = *args.as_closure().tupled_upvars_ty().kind()
                    && index < elems.len()
                {
                    return self.layout_of(elems[index]);
                }
            }
            ty::CoroutineClosure(_, args) => {
                if let ty::Tuple(elems) = *args.as_coroutine_closure().tupled_upvars_ty().kind()
                    && index < elems.len()
                {
                    return self.layout_of(elems[index]);
                }
            }
            ty::Ref(_, pointee, _) => {
                if index == 0
                    && let Some(base) = self.prim_layouts[PRIM_THIN_REF]
                {
                    return rustc_abi::TyAndLayout {
                        ty: layout.ty,
                        layout: base.layout,
                    };
                }
                if index == 1
                    && matches!(pointee.kind(), ty::Slice(_) | ty::Str)
                    && let Some(usize_layout) = self.prim_layouts[8]
                {
                    return usize_layout;
                }
            }
            ty::RawPtr(pointee, _) => {
                if index == 0
                    && let Some(base) = self.prim_layouts[PRIM_THIN_PTR]
                {
                    return rustc_abi::TyAndLayout {
                        ty: layout.ty,
                        layout: base.layout,
                    };
                }
                if index == 1
                    && matches!(pointee.kind(), ty::Slice(_) | ty::Str)
                    && let Some(usize_layout) = self.prim_layouts[8]
                {
                    return usize_layout;
                }
            }
            _ => {}
        }
        if let ty::Adt(def, args) = *layout.ty.kind()
            && let rustc_abi::Variants::Single { index: variant_idx } = layout.variants
        {
            let field = &def.variant(variant_idx).fields[rustc_abi::FieldIdx::from_usize(index)];
            let field_ty = field.ty(self.tcx, args).skip_norm_wip();
            if !field_ty.flags().intersects(ty::TypeFlags::HAS_ALIAS) {
                let field_ty = if field_ty
                    .flags()
                    .intersects(ty::TypeFlags::HAS_FREE_REGIONS | ty::TypeFlags::HAS_RE_BOUND)
                {
                    self.erase_ty(field_ty)
                } else {
                    field_ty
                };
                return self.layout_of(field_ty);
            }
        }
        let key = (layout.ty, layout.layout, index);
        self.local_query(|c| &mut c.fields, key, || layout.field(&self.lcx, index))
    }

    pub fn variant_layout(
        &self,
        layout: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>,
        variant: VariantIdx,
    ) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        self.local_query(
            |c| &mut c.variants,
            (layout.ty, layout.layout, variant),
            || layout.for_variant(&self.lcx, variant),
        )
    }

    #[inline]
    pub fn layout_of(&self, ty: Ty<'tcx>) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        if let Some(index) = prim_layout_index(ty)
            && let Some(layout) = self.prim_layouts[index]
        {
            return layout;
        }
        match *ty.kind() {
            ty::FnDef(..) => {
                if let Some(unit) = self.prim_layouts[PRIM_UNIT] {
                    return rustc_abi::TyAndLayout { ty, layout: unit.layout };
                }
            }
            ty::FnPtr(..) => {
                if let Some(base) = self.prim_layouts[PRIM_FN_PTR] {
                    return rustc_abi::TyAndLayout { ty, layout: base.layout };
                }
            }
            ty::Ref(_, pointee, _) => {
                if matches!(pointee.kind(), ty::Slice(_) | ty::Str) {
                    if let Some(base) = self.prim_layouts[PRIM_SLICE_REF] {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                } else if is_trivially_sized(pointee) {
                    if let Some(base) = self.prim_layouts[PRIM_THIN_REF] {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                } else {
                    let mut cache = self.cache.borrow_mut();
                    if let Some(found) = cache.layouts.get(&ty, self.dep_epoch, self.tcx, self.incremental) {
                        return found;
                    }
                    if let Some(base) = self.prim_layouts[PRIM_THIN_REF]
                        && cache
                            .layouts
                            .get(&pointee, self.dep_epoch, self.tcx, self.incremental)
                            .is_some_and(|p| p.is_sized())
                    {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                }
            }
            ty::RawPtr(pointee, _) => {
                if matches!(pointee.kind(), ty::Slice(_) | ty::Str) {
                    if let Some(base) = self.prim_layouts[PRIM_SLICE_PTR] {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                } else if is_trivially_sized(pointee) {
                    if let Some(base) = self.prim_layouts[PRIM_THIN_PTR] {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                } else {
                    let mut cache = self.cache.borrow_mut();
                    if let Some(found) = cache.layouts.get(&ty, self.dep_epoch, self.tcx, self.incremental) {
                        return found;
                    }
                    if let Some(base) = self.prim_layouts[PRIM_THIN_PTR]
                        && cache
                            .layouts
                            .get(&pointee, self.dep_epoch, self.tcx, self.incremental)
                            .is_some_and(|p| p.is_sized())
                    {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                }
            }
            _ => {}
        }
        self.cached_query(
            |c| &mut c.layouts,
            |s| &s.layouts,
            ty,
            || rustc_middle::ty::layout::LayoutOf::layout_of(&self.lcx, ty),
        )
    }

    pub fn expect_resolve(&self, def_id: DefId, args: ty::GenericArgs<'tcx>, span: Span) -> Instance<'tcx> {
        self.cached_query(
            |c| &mut c.resolved,
            |s| &s.resolved,
            (def_id, args),
            || Instance::expect_resolve(self.tcx, ty::TypingEnv::fully_monomorphized(), def_id, args, span),
        )
    }

    pub fn resolve_drop_glue(&self, ty: Ty<'tcx>) -> Instance<'tcx> {
        self.cached_query(
            |c| &mut c.drop_glues,
            |s| &s.drop_glues,
            ty,
            || Instance::resolve_drop_glue(self.tcx, ty),
        )
    }

    #[inline]
    pub fn has_metadata(&self, ty: Ty<'tcx>) -> bool {
        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::RawPtr(..)
            | ty::Ref(..)
            | ty::FnDef(..)
            | ty::FnPtr(..)
            | ty::Never
            | ty::Array(..)
            | ty::Closure(..)
            | ty::CoroutineClosure(..)
            | ty::Coroutine(..)
            | ty::CoroutineWitness(..) => return false,
            ty::Str | ty::Slice(_) | ty::Dynamic(..) => return true,
            ty::Foreign(_) => return false,
            ty::Tuple(fields) if fields.last().is_none_or(|&last| is_trivially_sized(last)) => return false,
            ty::Adt(def, _) if def.is_enum() || def.is_union() || (def.is_struct() && def.non_enum_variant().fields.is_empty()) => {
                return false;
            }
            _ => {}
        }
        if let Some(layout) = self.cache.borrow_mut().layouts.get(&ty, self.dep_epoch, self.tcx, self.incremental)
            && layout.is_sized()
        {
            return false;
        }
        self.cached_query(
            |c| &mut c.has_meta,
            |s| &s.has_meta,
            ty,
            || {
                let env = ty::TypingEnv::fully_monomorphized();
                if ty.is_sized(self.tcx, env) {
                    false
                } else {
                    !matches!(self.tcx.struct_tail_for_codegen(ty, env).kind(), ty::Foreign(_))
                }
            },
        )
    }

    pub fn vtable_allocation(&self, ty: Ty<'tcx>, trait_ref: Option<ty::ExistentialTraitRef<'tcx>>) -> AllocId {
        self.local_query(|c| &mut c.vtables, (ty, trait_ref), || self.tcx.vtable_allocation((ty, trait_ref)))
    }

    #[inline]
    pub fn fn_attr_summary(&self, def: InstanceKind<'tcx>) -> FnAttrSummary {
        self.cached_query(
            |c| &mut c.attrs,
            |s| &s.attrs,
            def,
            || {
                let mut summary = summarize_attrs(&self.tcx.codegen_instance_attrs(def));
                if !summary.cold
                    && let InstanceKind::Item(def_id) | InstanceKind::Intrinsic(def_id) = def
                    && self.tcx.intrinsic(def_id).is_some()
                    && self.tcx.item_name(def_id) == rustc_span::sym::cold_path
                {
                    summary.cold = true;
                }
                summary
            },
        )
    }

    #[inline]
    pub fn codegen_fn_attrs(&self, def_id: DefId) -> &'tcx CodegenFnAttrs {
        self.cached_query(|c| &mut c.fn_attrs, |s| &s.fn_attrs, def_id, || self.tcx.codegen_fn_attrs(def_id))
    }

    pub fn fn_sig_info(&self, def_id: DefId) -> (bool, bool, usize) {
        self.local_query(
            |c| &mut c.fn_sig_info,
            def_id,
            || {
                let raw_sig = self.tcx.fn_sig(def_id).skip_binder().skip_binder();
                (
                    raw_sig.c_variadic(),
                    raw_sig.abi() == rustc_abi::ExternAbi::RustCall,
                    raw_sig.inputs().len(),
                )
            },
        )
    }

    #[inline]
    pub fn instance_mir(&self, def: InstanceKind<'tcx>) -> &'tcx rustc_middle::mir::Body<'tcx> {
        self.cached_query(|c| &mut c.instance_mirs, |s| &s.instance_mirs, def, || self.tcx.instance_mir(def))
    }

    #[inline]
    pub fn erase_ty(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if !ty.flags().intersects(ERASE_REGION_FLAGS) {
            return ty;
        }
        {
            let cache = self.cache.borrow();
            if let Some(&found) = cache.erased_tys.get(&ty) {
                return found;
            }
        }
        let found = query(|| self.tcx.erase_and_anonymize_regions(ty));
        self.cache.borrow_mut().erased_tys.insert(ty, found);
        found
    }

    pub fn instantiate_ty(&self, instance: Instance<'tcx>, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.local_query(
            |c| &mut c.instantiated_tys,
            (instance.args, ty),
            || {
                instance.instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    ty::TypingEnv::fully_monomorphized(),
                    ty::EarlyBinder::bind(self.tcx, ty),
                )
            },
        )
    }

    pub fn erase_const(&self, value: rustc_middle::mir::Const<'tcx>) -> rustc_middle::mir::Const<'tcx> {
        if let Some(&found) = self.cache.borrow().erased_consts.get(&value) {
            return found;
        }
        let found = query(|| self.tcx.erase_and_anonymize_regions(value));
        self.cache.borrow_mut().erased_consts.insert(value, found);
        found
    }

    pub fn require_lang_item(&self, item: LangItem, span: Span) -> DefId {
        self.local_query(|c| &mut c.lang_items, item, || self.tcx.require_lang_item(item, span))
    }

    pub fn caller_location_ty(&self) -> Ty<'tcx> {
        if let Some(ty) = self.cache.borrow().caller_location_ty {
            return ty;
        }
        let ty = query(|| self.tcx.caller_location_ty());
        self.cache.borrow_mut().caller_location_ty = Some(ty);
        ty
    }

    pub fn item_name(&self, def_id: DefId) -> rustc_span::Symbol {
        self.local_query(|c| &mut c.item_names, def_id, || self.tcx.item_name(def_id))
    }

    #[inline]
    pub fn swap_call_kind(&self, def_id: DefId) -> SwapCallKind {
        if def_id.is_local() {
            return SwapCallKind::None;
        }
        if let Some(&kind) = self.cache.borrow().swap_call_kinds.get(&def_id) {
            return kind;
        }
        let kind = match self.item_name(def_id).as_str() {
            "swap_nonoverlapping_bytes" | "swap_nonoverlapping" if self.tcx.crate_name(def_id.krate) == rustc_span::sym::core => {
                let is_core_ptr = self.tcx.opt_parent(def_id).is_some_and(|parent| {
                    self.item_name(parent).as_str() == "ptr" && self.tcx.opt_parent(parent).is_some_and(|grand| grand.is_crate_root())
                });
                if !is_core_ptr {
                    SwapCallKind::None
                } else if self.item_name(def_id).as_str() == "swap_nonoverlapping_bytes" {
                    SwapCallKind::Bytes
                } else {
                    SwapCallKind::Typed
                }
            }
            _ => SwapCallKind::None,
        };
        self.cache.borrow_mut().swap_call_kinds.insert(def_id, kind);
        kind
    }

    #[inline]
    pub fn type_needs_drop(&self, ty: Ty<'tcx>) -> bool {
        match *ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::RawPtr(..)
            | ty::FnPtr(..)
            | ty::FnDef(..)
            | ty::Never
            | ty::Ref(..)
            | ty::Str => false,
            ty::Tuple(fields) if fields.is_empty() => false,
            ty::Tuple(fields) => {
                for field in fields.iter() {
                    if self.type_needs_drop(field) {
                        return true;
                    }
                }
                false
            }
            ty::Array(elem, _) | ty::Slice(elem) => self.type_needs_drop(elem),
            _ => {
                if let Some(flags) = self
                    .cache
                    .borrow_mut()
                    .type_flags
                    .get(&ty, self.dep_epoch, self.tcx, self.incremental)
                {
                    return (flags & 2) != 0;
                }
                self.cached_query(
                    |c| &mut c.needs_drop,
                    |s| &s.needs_drop,
                    ty,
                    || ty.needs_drop(self.tcx, ty::TypingEnv::fully_monomorphized()),
                )
            }
        }
    }

    pub fn global_alloc(&self, alloc_id: AllocId) -> rustc_middle::mir::interpret::GlobalAlloc<'tcx> {
        self.local_query(|c| &mut c.global_allocs, alloc_id, || self.tcx.global_alloc(alloc_id))
    }

    pub fn eval_static_initializer(&self, def_id: DefId) -> Option<ConstAllocation<'tcx>> {
        self.local_query(|c| &mut c.static_inits, def_id, || self.tcx.eval_static_initializer(def_id).ok())
    }

    pub fn static_mutable(&self, def_id: DefId, alloc_mut: Mutability) -> bool {
        self.local_query(
            |c| &mut c.static_muts,
            (def_id, alloc_mut),
            || {
                let plain_static = matches!(self.tcx.def_kind(def_id), rustc_hir::def::DefKind::Static { nested: false, .. });
                let freeze = !plain_static
                    || self
                        .tcx
                        .type_of(def_id)
                        .skip_binder()
                        .is_freeze(self.tcx, ty::TypingEnv::fully_monomorphized());
                self.tcx.is_mutable_static(def_id) || !freeze || alloc_mut == Mutability::Mut
            },
        )
    }

    pub fn def_path_hash_parts(&self, def_id: DefId) -> (u64, u64) {
        if let Some(&found) = self.cache.borrow().def_path_hashes.get(&def_id) {
            return found;
        }
        if let Some(shared) = &self.pure_shared
            && let Some(found) = shared.def_path_hashes.get(&def_id)
        {
            self.cache.borrow_mut().def_path_hashes.insert(def_id, found);
            return found;
        }
        let (hi, lo) = self.tcx.def_path_hash(def_id).0.split();
        let found = (hi.as_u64(), lo.as_u64());
        if let Some(shared) = &self.pure_shared {
            shared.def_path_hashes.insert(def_id, found);
        }
        self.cache.borrow_mut().def_path_hashes.insert(def_id, found);
        found
    }

    pub fn needs_thread_local_shim(&self, def_id: DefId) -> bool {
        self.local_query(|c| &mut c.needs_tl_shim, def_id, || self.tcx.needs_thread_local_shim(def_id))
    }

    pub fn check_validity_requirement(&self, requirement: rustc_middle::ty::layout::ValidityRequirement, ty: Ty<'tcx>) -> bool {
        self.local_query(
            |c| &mut c.validity_reqs,
            (requirement, ty),
            || {
                let input = ty::TypingEnv::fully_monomorphized().as_query_input(ty);
                self.tcx.check_validity_requirement((requirement, input)).unwrap_or(true)
            },
        )
    }

    pub fn intrinsic_def(&self, def_id: DefId) -> Option<rustc_middle::ty::IntrinsicDef> {
        self.local_query(|c| &mut c.intrinsics, def_id, || self.tcx.intrinsic(def_id))
    }

    pub fn crate_hash_u128(&self, krate: rustc_hir::def_id::CrateNum) -> u128 {
        self.local_query(|c| &mut c.crate_hashes, krate, || self.tcx.crate_hash(krate).as_u128())
    }

    pub fn cached_mono_ty_hash(&self, ty: Ty<'tcx>) -> Option<Option<([u64; 2], u8)>> {
        self.cache.borrow().mono_ty_hashes.get(&ty).copied()
    }

    pub fn store_mono_ty_hash(&self, ty: Ty<'tcx>, value: Option<([u64; 2], u8)>) {
        self.cache.borrow_mut().mono_ty_hashes.insert(ty, value);
    }

    pub fn type_const_flags(&self, ty: Ty<'tcx>) -> u8 {
        if matches!(
            ty.kind(),
            ty::Bool
                | ty::Char
                | ty::Int(_)
                | ty::Uint(_)
                | ty::Float(_)
                | ty::RawPtr(..)
                | ty::FnPtr(..)
                | ty::FnDef(..)
                | ty::Never
                | ty::Ref(..)
                | ty::Str
        ) || matches!(ty.kind(), ty::Tuple(fields) if fields.is_empty())
        {
            return 1;
        }
        if let ty::Array(elem, _) | ty::Slice(elem) = *ty.kind() {
            return self.type_const_flags(elem);
        }
        self.cached_query(
            |c| &mut c.type_flags,
            |s| &s.type_flags,
            ty,
            || {
                let env = ty::TypingEnv::fully_monomorphized();
                u8::from(ty.is_freeze(self.tcx, env)) | (u8::from(ty.needs_drop(self.tcx, env)) << 1)
            },
        )
    }

    pub fn discriminant_for_variant(&self, ty: Ty<'tcx>, variant: VariantIdx) -> Option<u128> {
        self.local_query(
            |c| &mut c.discriminants,
            (ty, variant),
            || ty.discriminant_for_variant(self.tcx, variant).map(|discr| discr.val),
        )
    }

    pub fn struct_tail(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.local_query(
            |c| &mut c.struct_tails,
            ty,
            || self.tcx.struct_tail_for_codegen(ty, ty::TypingEnv::fully_monomorphized()),
        )
    }

    pub fn struct_lockstep_tails(&self, source: Ty<'tcx>, target: Ty<'tcx>) -> (Ty<'tcx>, Ty<'tcx>) {
        self.local_query(
            |c| &mut c.lockstep_tails,
            (source, target),
            || {
                self.tcx
                    .struct_lockstep_tails_for_codegen(source, target, ty::TypingEnv::fully_monomorphized())
            },
        )
    }

    pub fn fresh_anon_alloc_name(&mut self) -> String {
        loop {
            let idx = self.next_anon_alloc;
            self.next_anon_alloc += 1;
            let name = format!("{}{}m{}", crate::constant::ALLOC_NAME_PREFIX, self.local_prefix, idx);
            if !self.names.contains_key(name.as_str()) {
                return name;
            }
        }
    }

    pub fn cached_alloc_name(&self, alloc_id: AllocId) -> Option<Option<std::sync::Arc<str>>> {
        if let Some(found) = self.cache.borrow().alloc_names.get(&alloc_id) {
            return Some(found.clone());
        }
        if let Some(shared) = &self.shared
            && let Some(found) = shared.alloc_names.get(&alloc_id)
        {
            self.cache.borrow_mut().alloc_names.insert(alloc_id, found.clone());
            return Some(found);
        }
        None
    }

    pub fn store_alloc_name(&self, alloc_id: AllocId, name: Option<std::sync::Arc<str>>) {
        if let Some(shared) = &self.shared {
            shared.alloc_names.insert(alloc_id, name.clone());
        }
        self.cache.borrow_mut().alloc_names.insert(alloc_id, name);
    }

    pub fn requires_caller_location(&self, def: InstanceKind<'tcx>) -> bool {
        match def {
            InstanceKind::Item(_) => self.fn_attr_summary(def).track_caller,
            InstanceKind::Shim(ty::ShimKind::ClosureOnce { track_caller, .. }) => track_caller,
            InstanceKind::Intrinsic(_)
            | InstanceKind::Shim(ty::ShimKind::DropGlue(..) | ty::ShimKind::Clone(..) | ty::ShimKind::ThreadLocal(_)) => false,
            _ => def.requires_caller_location(self.tcx),
        }
    }

    #[inline]
    pub fn eval_const(&self, value: rustc_middle::mir::Const<'tcx>, span: Span) -> Option<ConstValue> {
        match value {
            rustc_middle::mir::Const::Val(v, _) => Some(v),
            rustc_middle::mir::Const::Unevaluated(uv, _) => {
                if let Some(cached) = self
                    .cache
                    .borrow_mut()
                    .eval_consts
                    .get(&uv, self.dep_epoch, self.tcx, self.incremental)
                {
                    return Some(cached);
                }
                let (evaluated, dep) = self.query_dep(|| value.eval(self.tcx, ty::TypingEnv::fully_monomorphized(), span).ok());
                let evaluated = evaluated?;
                self.cache.borrow_mut().eval_consts.insert(uv, evaluated, dep, self.dep_epoch);
                Some(evaluated)
            }
            rustc_middle::mir::Const::Ty(ty, ct) => {
                let key = (ty, ct);
                if let Some(cached) = self
                    .cache
                    .borrow_mut()
                    .eval_ty_consts
                    .get(&key, self.dep_epoch, self.tcx, self.incremental)
                {
                    return Some(cached);
                }
                let (evaluated, dep) = self.query_dep(|| value.eval(self.tcx, ty::TypingEnv::fully_monomorphized(), span).ok());
                let evaluated = evaluated?;
                self.cache.borrow_mut().eval_ty_consts.insert(key, evaluated, dep, self.dep_epoch);
                Some(evaluated)
            }
        }
    }

    pub fn resolve_for_fn_ptr(&self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Option<Instance<'tcx>> {
        self.cached_query(
            |c| &mut c.fn_ptr_instances,
            |s| &s.fn_ptr_instances,
            (def_id, args),
            || Instance::resolve_for_fn_ptr(self.tcx, ty::TypingEnv::fully_monomorphized(), def_id, args),
        )
    }

    pub fn resolve_closure(&self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Instance<'tcx> {
        self.cached_query(
            |c| &mut c.closure_instances,
            |s| &s.closure_instances,
            (def_id, args),
            || Instance::resolve_closure(self.tcx, def_id, args, ty::ClosureKind::FnOnce),
        )
    }

    pub fn supertrait_vtable_slot(&self, source: Ty<'tcx>, target: Ty<'tcx>) -> Option<usize> {
        self.local_query(
            |c| &mut c.supertrait_slots,
            (source, target),
            || self.tcx.supertrait_vtable_slot((source, target)),
        )
    }

    pub fn instantiate_const(&self, instance: Instance<'tcx>, value: rustc_middle::mir::Const<'tcx>) -> rustc_middle::mir::Const<'tcx> {
        self.local_query(
            |c| &mut c.instantiated_consts,
            (instance.args, value),
            || {
                instance.instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    ty::TypingEnv::fully_monomorphized(),
                    ty::EarlyBinder::bind(self.tcx, value),
                )
            },
        )
    }

    pub fn signature_of(&self, fn_abi: &'tcx FnAbi<'tcx, Ty<'tcx>>) -> R<Signature> {
        let key = fn_abi as *const FnAbi<'tcx, Ty<'tcx>> as usize;
        if let Some(sig) = self.cache.borrow().signatures.get(&key) {
            return Ok(sig.clone());
        }
        if let Some(shared) = &self.pure_shared
            && let Some(sig) = shared.signatures.get(&key)
        {
            self.cache.borrow_mut().signatures.insert(key, sig.clone());
            return Ok(sig);
        }
        let sig = crate::abi::signature(self.tcx, fn_abi)?;
        if let Some(shared) = &self.pure_shared {
            shared.signatures.insert(key, sig.clone());
        }
        self.cache.borrow_mut().signatures.insert(key, sig.clone());
        Ok(sig)
    }

    pub fn intern_sig_of(&mut self, fn_abi: &'tcx FnAbi<'tcx, Ty<'tcx>>) -> R<nanorust_ir::SigId> {
        let key = fn_abi as *const FnAbi<'tcx, Ty<'tcx>> as usize;
        if let Some(&id) = self.sig_ids.get(&key) {
            return Ok(id);
        }
        let sig = self.signature_of(fn_abi)?;
        let id = self.module.add_sig(sig);
        self.sig_ids.insert(key, id);
        Ok(id)
    }

    pub fn declare_func(&mut self, name: &str, sig: Signature, linkage: Linkage, visibility: Visibility) -> R<FuncId> {
        self.declare_func_cow(Cow::Owned(name.to_string()), sig, linkage, visibility)
    }

    fn declare_func_cow(&mut self, name: Cow<'tcx, str>, sig: Signature, linkage: Linkage, visibility: Visibility) -> R<FuncId> {
        match self.names.get(name.as_ref()) {
            Some(SymbolRef::Func(existing)) => {
                let existing = *existing;
                let function = &mut self.module.funcs[existing.index()];
                if function.linkage == Linkage::Import && linkage != Linkage::Import {
                    function.linkage = linkage;
                    function.visibility = visibility;
                    function.sig = sig;
                }
                return Ok(existing);
            }
            Some(SymbolRef::Data(_)) => return unsupported(format!("symbol {name} is both a function and data")),
            None => {}
        }
        let id = self.module.declare_func(name.as_ref(), sig, linkage, visibility);
        self.names.insert(name, SymbolRef::Func(id));
        Ok(id)
    }

    pub fn declare_data(&mut self, data: Data) -> R<DataId> {
        match self.names.get(data.name.as_str()) {
            Some(SymbolRef::Data(existing)) => return Ok(*existing),
            Some(SymbolRef::Func(_)) => return unsupported(format!("symbol {} is both a function and data", data.name)),
            None => {}
        }
        let name = data.name.clone();
        let id = self.module.declare_data(data);
        self.names.insert(Cow::Owned(name), SymbolRef::Data(id));
        Ok(id)
    }

    #[inline]
    pub fn symbol_name_str(&self, instance: Instance<'tcx>) -> &'tcx str {
        self.cached_query(|c| &mut c.symbols, |s| &s.symbols, instance, || self.tcx.symbol_name(instance).name)
    }

    pub fn symbol_name(&self, instance: Instance<'tcx>) -> String {
        self.symbol_name_str(instance).to_owned()
    }

    pub fn declare_instance(&mut self, instance: Instance<'tcx>, linkage: Linkage, visibility: Visibility) -> R<FuncId> {
        let summary = (linkage != Linkage::Import).then(|| self.fn_attr_summary(instance.def));
        self.declare_instance_with_summary(instance, linkage, visibility, summary)
    }

    fn declare_instance_with_summary(
        &mut self,
        instance: Instance<'tcx>,
        linkage: Linkage,
        visibility: Visibility,
        summary: Option<FnAttrSummary>,
    ) -> R<FuncId> {
        let name = self.symbol_name_str(instance);
        if linkage == Linkage::Import
            && let Some(found) = self.names.get(name)
        {
            return match *found {
                SymbolRef::Func(existing) => {
                    self.instances.insert(instance, existing);
                    Ok(existing)
                }
                SymbolRef::Data(_) => unsupported(format!("symbol {name} is both a function and data")),
            };
        }
        let fn_abi = self.fn_abi(instance);
        let sig = self.signature_of(fn_abi)?;
        let id = self.declare_func_cow(Cow::Borrowed(name), sig, linkage, visibility)?;
        self.instances.insert(instance, id);
        self.set_func_origin(id, FuncOrigin::Instance(instance));
        if let Some(summary) = summary {
            let function = &mut self.module.funcs[id.index()];
            function.target_features = self.base_features | summary.features;
            function.inline = summary.inline;
            function.cold = summary.cold;
            if summary.align != 0 {
                self.record_func_align(name, summary.align)?;
            }
        }
        Ok(id)
    }

    fn record_func_align(&mut self, name: &str, align: u32) -> R<()> {
        if align == 0 {
            return Ok(());
        }
        if u64::from(align) > nanorust_backend::FUNCTION_ALIGN_BYTES_MAX {
            return unsupported(format!("function alignment {align}"));
        }
        self.func_aligns
            .entry(name.to_string())
            .and_modify(|current| *current = (*current).max(align))
            .or_insert(align);
        Ok(())
    }

    fn emit_eii_aliases(&mut self, instance: Instance<'tcx>) -> R<()> {
        let ty::InstanceKind::Item(def_id) = instance.def else {
            return Ok(());
        };
        let attrs = self.codegen_fn_attrs(def_id);
        if attrs.foreign_item_symbol_aliases.is_empty() {
            return Ok(());
        }
        let Some(&target_func) = self.instances.get(&instance) else {
            return Ok(());
        };
        let target_name = self.module.func(target_func).name.clone();
        let target_sig = self.module.func(target_func).sig.clone();
        if target_sig.variadic.is_some() {
            return unsupported("extern item impl alias on variadic function");
        }
        let target_features = self.module.func(target_func).target_features;
        let target_align = self.func_aligns.get(&target_name).copied().unwrap_or(0);
        let aliases: Vec<_> = attrs.foreign_item_symbol_aliases.clone();
        for (alias_def_id, alias_linkage, alias_visibility) in aliases {
            let alias_name = self.symbol_name(Instance::mono(self.tcx, alias_def_id));
            if alias_name == target_name {
                continue;
            }
            let (linkage, visibility) = map_linkage(alias_linkage, alias_visibility)?;
            let builder_scratch = std::mem::take(&mut self.lower_scratch.builder);
            let mut b = nanorust_ir::FunctionBuilder::new_with_scratch(&target_sig, builder_scratch);
            let entry = b.entry_block();
            self.lower_scratch.entry_params.clear();
            self.lower_scratch.entry_params.extend_from_slice(b.block_params(entry));
            let mut ret_types_inline = [Type::I8; 8];
            let mut ret_types_heap = Vec::new();
            let ret_types: &[Type] = if target_sig.returns.len() <= 8 {
                for (slot, ret) in ret_types_inline.iter_mut().zip(&target_sig.returns) {
                    *slot = ret.ty;
                }
                &ret_types_inline[..target_sig.returns.len()]
            } else {
                ret_types_heap.extend(target_sig.returns.iter().map(|ret| ret.ty));
                &ret_types_heap
            };
            self.lower_scratch.call_results.clear();
            b.call_with_into(
                nanorust_ir::Callee::Direct(target_func),
                &self.lower_scratch.entry_params,
                ret_types,
                &mut self.lower_scratch.call_results,
            );
            b.ret(&self.lower_scratch.call_results);
            let (body, builder_scratch) = b.finish_with_scratch();
            self.lower_scratch.builder = builder_scratch;
            let alias_id = match self.names.get(alias_name.as_str()).copied() {
                Some(SymbolRef::Func(id)) => {
                    let function = &mut self.module.funcs[id.index()];
                    function.sig = target_sig.clone();
                    function.linkage = linkage;
                    function.visibility = if linkage == Linkage::Local {
                        Visibility::Default
                    } else {
                        visibility
                    };
                    function.target_features = target_features;
                    function.body = Some(body);
                    id
                }
                Some(SymbolRef::Data(_)) => return unsupported(format!("symbol {alias_name} is both a function and data")),
                None => {
                    let id = self.declare_func(&alias_name, target_sig.clone(), linkage, visibility)?;
                    let function = &mut self.module.funcs[id.index()];
                    function.target_features = target_features;
                    function.body = Some(body);
                    id
                }
            };
            self.set_func_origin(alias_id, FuncOrigin::Instance(instance));
            if target_align > 0 {
                self.record_func_align(&alias_name, target_align)?;
            }
        }
        Ok(())
    }

    fn emit_eii_static_aliases(&mut self, def_id: DefId) -> R<()> {
        let attrs = self.codegen_fn_attrs(def_id);
        if attrs.foreign_item_symbol_aliases.is_empty() {
            return Ok(());
        }
        let Some(&(target_id, _)) = self.statics.get(&def_id) else {
            return Ok(());
        };
        let target_data = self.module.data(target_id);
        if target_data.init.is_none() {
            return Ok(());
        }
        let target_name = target_data.name.clone();
        let target_align = target_data.align;
        let target_mutable = target_data.mutable;
        let target_tls = target_data.tls;
        let target_section = target_data.section.clone();
        let aliases: Vec<_> = attrs.foreign_item_symbol_aliases.clone();
        for (alias_def_id, alias_linkage, alias_visibility) in aliases {
            let alias_name = self.symbol_name(Instance::mono(self.tcx, alias_def_id));
            if alias_name == target_name {
                continue;
            }
            let (linkage, visibility) = map_linkage(alias_linkage, alias_visibility)?;
            let resolved_visibility = if linkage == Linkage::Local {
                Visibility::Default
            } else {
                visibility
            };
            let alias_id = match self.names.get(alias_name.as_str()).copied() {
                Some(SymbolRef::Data(id)) => {
                    let data = &mut self.module.datas[id.index()];
                    data.linkage = linkage;
                    data.visibility = resolved_visibility;
                    data.align = target_align;
                    data.mutable = target_mutable;
                    data.tls = target_tls;
                    data.section = target_section.clone();
                    data.init = Some(nanorust_ir::DataInit::Alias(target_id));
                    id
                }
                Some(SymbolRef::Func(_)) => return unsupported(format!("symbol {alias_name} is both a function and data")),
                None => self.declare_data(Data {
                    name: alias_name,
                    linkage,
                    visibility: resolved_visibility,
                    align: target_align,
                    mutable: target_mutable,
                    tls: target_tls,
                    section: target_section.clone(),
                    init: Some(nanorust_ir::DataInit::Alias(target_id)),
                })?,
            };
            self.statics.insert(alias_def_id, (alias_id, true));
            self.set_data_origin(alias_id, DataOrigin::Static(alias_def_id));
        }
        Ok(())
    }

    fn declare_instance_deferred(
        &mut self,
        instance: Instance<'tcx>,
        linkage: Linkage,
        visibility: Visibility,
        summary: FnAttrSummary,
    ) -> R<FuncId> {
        let name = self.symbol_name_str(instance);
        let sig = Signature {
            call_conv: CallConv::C,
            params: Vec::new(),
            returns: Vec::new(),
            variadic: None,
        };
        let id = self.declare_func_cow(Cow::Borrowed(name), sig, linkage, visibility)?;
        self.instances.insert(instance, id);
        self.set_func_origin(id, FuncOrigin::Instance(instance));
        let function = &mut self.module.funcs[id.index()];
        function.target_features = self.base_features | summary.features;
        function.inline = summary.inline;
        function.cold = summary.cold;
        if summary.align != 0 {
            self.record_func_align(name, summary.align)?;
        }
        Ok(id)
    }

    fn complete_instance_sig(&mut self, id: FuncId, instance: Instance<'tcx>) -> R<()> {
        let fn_abi = self.fn_abi(instance);
        let sig = self.signature_of(fn_abi)?;
        self.module.funcs[id.index()].sig = sig;
        Ok(())
    }

    pub fn get_func(&mut self, instance: Instance<'tcx>) -> R<FuncId> {
        if let Some(id) = self.instances.get(&instance) {
            return Ok(*id);
        }
        self.declare_instance(instance, Linkage::Import, Visibility::Default)
    }

    pub fn lib_func(&mut self, name: &str, params: &[Type], returns: &[Type]) -> R<FuncId> {
        if let Some(found) = self.names.get(name) {
            return match *found {
                SymbolRef::Func(existing) => Ok(existing),
                SymbolRef::Data(_) => unsupported(format!("symbol {name} is both a function and data")),
            };
        }
        let sig = Signature {
            call_conv: CallConv::C,
            params: params
                .iter()
                .map(|ty| AbiParam {
                    ty: *ty,
                    kind: if ty.is_int() && ty.bits() < 32 {
                        ParamKind::Zext
                    } else {
                        ParamKind::Plain
                    },
                })
                .collect(),
            returns: returns.iter().map(|ty| AbiParam::new(*ty)).collect(),
            variadic: None,
        };
        let origin = FuncOrigin::Lib {
            name: name.to_string(),
            sig: sig.clone(),
        };
        let id = self.declare_func(name, sig, Linkage::Import, Visibility::Default)?;
        self.set_func_origin(id, origin);
        Ok(id)
    }

    pub fn lower_items(&mut self, items: &[(MonoItem<'tcx>, MonoItemData)], primary: bool) -> R<()> {
        crate::export::note_lowered_items(self.tcx, items);
        self.instances.reserve(items.len());
        self.names.reserve(items.len());
        self.module.funcs.reserve(items.len());
        let mut naked = std::mem::take(&mut self.lower_scratch.naked);
        naked.clear();
        let mono_cfg = self.mono_prelower.take();
        let mut fn_meta = std::mem::take(&mut self.lower_scratch.fn_meta);
        fn_meta.clear();
        fn_meta.reserve(items.len());
        for (index, (item, data)) in items.iter().enumerate() {
            if let MonoItem::Fn(instance) = item {
                let mut summary = self.fn_attr_summary(instance.def);
                if matches!(data.linkage, RLinkage::WeakAny | RLinkage::LinkOnceAny) {
                    summary.inline = nanorust_ir::InlineHint::Never;
                }
                let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                if summary.naked {
                    self.declare_instance_with_summary(*instance, Linkage::Import, Visibility::Default, None)?;
                    naked.push(index);
                    continue;
                }
                let id = if mono_cfg.is_some() {
                    self.declare_instance_deferred(*instance, linkage, visibility, summary)?
                } else {
                    self.declare_instance_with_summary(*instance, linkage, visibility, Some(summary))?
                };
                fn_meta.push((index, id, linkage, visibility, summary));
            }
        }
        static SURVEY: std::sync::OnceLock<Option<std::ffi::OsString>> = std::sync::OnceLock::new();
        let survey = SURVEY.get_or_init(|| std::env::var_os("NANORUST_SURVEY"));
        let mut first_error: Option<Unsupported> = None;
        let mut mono_hit_mask = std::mem::take(&mut self.lower_scratch.mono_hit_mask);
        mono_hit_mask.clear();
        let mut mono_miss_keys = std::mem::take(&mut self.lower_scratch.mono_miss_keys);
        mono_miss_keys.clear();
        let mut mono_ir_deferred = std::mem::take(&mut self.lower_scratch.mono_ir_deferred);
        mono_ir_deferred.clear();
        let mut mono_ir_misses = std::mem::take(&mut self.lower_scratch.mono_ir_misses);
        mono_ir_misses.clear();
        let use_compiled = mono_cfg.as_ref().is_some_and(|cfg| !cfg.crate_info.ir_only);
        let use_ir = mono_cfg
            .as_ref()
            .is_some_and(|cfg| cfg.crate_info.ir_enabled && (cfg.crate_info.opt_speed || cfg.crate_info.ir_only));
        if let Some(cfg) = mono_cfg.as_ref() {
            mono_hit_mask.resize(items.len(), false);
            mono_miss_keys.resize(items.len(), None);
            let has_entries = crate::monoprelower::ir_store_has_entries(cfg);
            let check_compiled = use_compiled && has_entries;
            let check_ir = use_ir && has_entries;
            for &(index, func, linkage, visibility, summary) in &fn_meta {
                if let MonoItem::Fn(instance) = &items[index].0 {
                    if !check_compiled && !check_ir {
                        if !summary.naked && !instance.def_id().is_local() {
                            mono_ir_deferred.push((func, *instance, summary, linkage, visibility));
                        }
                        self.complete_instance_sig(func, *instance)?;
                        continue;
                    }
                    if let Some(key) = crate::monoprelower::mono_key(self, *instance, summary, linkage, visibility, &cfg.crate_info) {
                        if check_compiled && let Some(hit) = crate::monoprelower::try_hit(self, cfg, func, key, cfg.crate_info.opt_speed)? {
                            self.mono_hits.push(hit);
                            mono_hit_mask[index] = true;
                            continue;
                        }
                        if check_ir {
                            let ir_key = crate::monoprelower::ir_key_from_mono(key);
                            if crate::monoprelower::try_hit_ir(self, cfg, func, ir_key)? {
                                mono_hit_mask[index] = true;
                                if use_compiled {
                                    self.mono_misses.push((func, key));
                                }
                                continue;
                            }
                        }
                        mono_miss_keys[index] = Some((func, key));
                    }
                    self.complete_instance_sig(func, *instance)?;
                }
            }
        }
        for (index, (item, data)) in items.iter().enumerate() {
            match item {
                MonoItem::Fn(instance) => {
                    if !mono_hit_mask.is_empty() && mono_hit_mask[index] {
                        continue;
                    }
                    let lowered = if !naked.is_empty() && naked.binary_search(&index).is_ok() {
                        let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                        crate::asm::lower_naked(self, *instance, linkage, visibility)
                    } else {
                        let res = crate::lower::lower_fn(self, *instance);
                        if res.is_ok()
                            && let Some(Some((func, key))) = mono_miss_keys.get(index)
                        {
                            if use_ir && crate::monoprelower::should_record_ir(&self.module, *func) {
                                mono_ir_misses.push((*func, crate::monoprelower::ir_key_from_mono(*key)));
                            }
                            if use_compiled {
                                self.mono_misses.push((*func, *key));
                            }
                        }
                        res
                    };
                    let Err(error) = lowered else {
                        continue;
                    };
                    let error = Unsupported(format!("{} (in {})", error.0, self.symbol_name(*instance)));
                    let Some(path) = survey else {
                        self.mono_prelower = mono_cfg;
                        self.lower_scratch.fn_meta = fn_meta;
                        self.lower_scratch.naked = naked;
                        self.lower_scratch.mono_hit_mask = mono_hit_mask;
                        self.lower_scratch.mono_miss_keys = mono_miss_keys;
                        self.lower_scratch.mono_ir_deferred = mono_ir_deferred;
                        self.lower_scratch.mono_ir_misses = mono_ir_misses;
                        return Err(error);
                    };
                    survey_record(path, &error.0);
                    first_error.get_or_insert(error);
                }
                MonoItem::Static(def_id) => {
                    let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                    crate::constant::define_static(self, *def_id, linkage, visibility)?;
                }
                MonoItem::GlobalAsm(item_id) => crate::asm::lower_global_asm(self, *item_id)?,
            }
        }
        self.mono_prelower = mono_cfg;
        if let Some(error) = first_error {
            self.lower_scratch.fn_meta = fn_meta;
            self.lower_scratch.naked = naked;
            self.lower_scratch.mono_hit_mask = mono_hit_mask;
            self.lower_scratch.mono_miss_keys = mono_miss_keys;
            self.lower_scratch.mono_ir_deferred = mono_ir_deferred;
            self.lower_scratch.mono_ir_misses = mono_ir_misses;
            return Err(error);
        }
        for (item, _) in items {
            if let MonoItem::Fn(instance) = item {
                self.emit_eii_aliases(*instance)?;
            }
        }
        crate::shims::maybe_create_entry_wrapper(self, primary)?;
        crate::constant::define_all(self)?;
        for (item, _) in items {
            if let MonoItem::Static(def_id) = item {
                self.emit_eii_static_aliases(*def_id)?;
            }
        }
        if (use_ir || use_compiled)
            && let Some(cfg) = self.mono_prelower.as_ref()
        {
            if !mono_ir_deferred.is_empty() {
                for &(func, instance, summary, linkage, visibility) in &mono_ir_deferred {
                    let record_ir = use_ir && crate::monoprelower::should_record_ir(&self.module, func);
                    let record_compiled = use_compiled && self.module.funcs[func.index()].body.is_some();
                    if (record_ir || record_compiled)
                        && let Some(key) = crate::monoprelower::mono_key(self, instance, summary, linkage, visibility, &cfg.crate_info)
                    {
                        if record_ir {
                            mono_ir_misses.push((func, crate::monoprelower::ir_key_from_mono(key)));
                        }
                        if record_compiled {
                            self.mono_misses.push((func, key));
                        }
                    }
                }
            }
            if !mono_ir_misses.is_empty() {
                crate::monoprelower::record_ir_misses(self, cfg, &mono_ir_misses);
            }
        }
        self.lower_scratch.fn_meta = fn_meta;
        self.lower_scratch.naked = naked;
        self.lower_scratch.mono_hit_mask = mono_hit_mask;
        self.lower_scratch.mono_miss_keys = mono_miss_keys;
        self.lower_scratch.mono_ir_deferred = mono_ir_deferred;
        self.lower_scratch.mono_ir_misses = mono_ir_misses;
        Ok(())
    }

    pub fn is_thread_local(&self, def_id: DefId) -> bool {
        self.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::THREAD_LOCAL)
    }
}

pub(crate) fn remap_body_ids(body: &mut nanorust_ir::Body, func_map: &[FuncId], data_map: &[DataId], sig_map: &[nanorust_ir::SigId]) {
    for inst in &mut body.insts {
        match inst {
            nanorust_ir::InstData::FuncAddr { func }
            | nanorust_ir::InstData::Call {
                callee: nanorust_ir::Callee::Direct(func),
                ..
            }
            | nanorust_ir::InstData::TailCall {
                callee: nanorust_ir::Callee::Direct(func),
                ..
            }
            | nanorust_ir::InstData::Invoke {
                callee: nanorust_ir::Callee::Direct(func),
                ..
            } => {
                *func = func_map[func.index()];
            }
            nanorust_ir::InstData::Call {
                callee: nanorust_ir::Callee::Indirect(sig),
                ..
            }
            | nanorust_ir::InstData::TailCall {
                callee: nanorust_ir::Callee::Indirect(sig),
                ..
            }
            | nanorust_ir::InstData::Invoke {
                callee: nanorust_ir::Callee::Indirect(sig),
                ..
            } => {
                *sig = sig_map[sig.index()];
            }
            nanorust_ir::InstData::DataAddr { data, .. } | nanorust_ir::InstData::TlsAddr { data } => {
                *data = data_map[data.index()];
            }
            _ => {}
        }
    }
}

fn survey_record(path: &std::ffi::OsStr, line: &str) {
    use std::io::Write;
    let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) else {
        return;
    };
    let _ = writeln!(file, "{line}");
}

pub fn feature_bit(name: &str) -> u64 {
    use nanorust_ir::features::*;
    match name {
        "sse3" => SSE3,
        "ssse3" => SSSE3 | SSE3,
        "sse4.1" => SSE41 | SSSE3 | SSE3,
        "sse4.2" => SSE42 | SSE41 | SSSE3 | SSE3,
        "popcnt" => POPCNT,
        "avx" => AVX | SSE42 | SSE41 | SSSE3 | SSE3,
        "avx2" => AVX2 | AVX | SSE42 | SSE41 | SSSE3 | SSE3,
        "bmi1" => BMI1,
        "bmi2" => BMI2,
        "lzcnt" => LZCNT,
        "sha" => SHA,
        "aes" => AES,
        "pclmulqdq" => PCLMULQDQ,
        "fma" => FMA | AVX | SSE42 | SSE41 | SSSE3 | SSE3,
        "cmpxchg16b" | "cx16" => CX16,
        "neon" => NEON,
        _ => 0,
    }
}
