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
use rustc_middle::middle::codegen_fn_attrs::{CodegenFnAttrFlags, CodegenFnAttrs};
use rustc_middle::mir::interpret::AllocId;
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

pub fn query<T>(run: impl FnOnce() -> T) -> T {
    if !crate::driver::components() {
        return run();
    }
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

pub type FieldLayouts<'tcx> = FxHashMap<(Ty<'tcx>, rustc_abi::Layout<'tcx>, usize), rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>;
pub type VariantLayouts<'tcx> = FxHashMap<(Ty<'tcx>, rustc_abi::Layout<'tcx>, VariantIdx), rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>;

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
    fn shard(&self, key: &K) -> usize {
        use std::hash::Hasher;
        let mut h = FxHasher::default();
        key.hash(&mut h);
        ((h.finish() >> 48) as usize) & (CACHE_SHARDS - 1)
    }

    pub fn get(&self, key: &K) -> Option<V> {
        let map = self.shards[self.shard(key)]
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        map.get(key).cloned()
    }

    pub fn insert(&self, key: K, value: V) {
        let idx = self.shard(&key);
        let mut map = self.shards[idx].lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        map.insert(key, value);
    }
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
        | ty::CoroutineWitness(..) => true,
        ty::Tuple(fields) => fields.is_empty(),
        ty::Adt(def, _) => def.is_enum() || def.is_union(),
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
    pub layouts: ShardedMap<Ty<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub fn_abis: ShardedMap<Instance<'tcx>, &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub caller_locations: ShardedMap<Span, ConstValue>,
    pub fn_abi_extra: ShardedMap<(Instance<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fn_ptr_abis: ShardedMap<(ty::PolyFnSig<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fields: ShardedMap<(Ty<'tcx>, rustc_abi::Layout<'tcx>, usize), rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub variants: ShardedMap<(Ty<'tcx>, rustc_abi::Layout<'tcx>, VariantIdx), rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub symbols: ShardedMap<Instance<'tcx>, &'tcx str>,
    pub resolved: ShardedMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub drop_glues: ShardedMap<Ty<'tcx>, Instance<'tcx>>,
    pub has_meta: ShardedMap<Ty<'tcx>, bool>,
    pub vtables: ShardedMap<(Ty<'tcx>, Option<ty::ExistentialTraitRef<'tcx>>), AllocId>,
    pub signatures: ShardedMap<usize, Signature>,
    pub attrs: ShardedMap<InstanceKind<'tcx>, FnAttrSummary>,
    pub fn_attrs: ShardedMap<DefId, &'tcx CodegenFnAttrs>,
    pub fn_sig_info: ShardedMap<DefId, (bool, bool, usize)>,
    pub instance_mirs: ShardedMap<InstanceKind<'tcx>, &'tcx rustc_middle::mir::Body<'tcx>>,
    pub erased_tys: ShardedMap<Ty<'tcx>, Ty<'tcx>>,
    pub instantiated_tys: ShardedMap<(ty::GenericArgs<'tcx>, Ty<'tcx>), Ty<'tcx>>,
    pub erased_consts: ShardedMap<rustc_middle::mir::Const<'tcx>, rustc_middle::mir::Const<'tcx>>,
    pub instantiated_consts: ShardedMap<(ty::GenericArgs<'tcx>, rustc_middle::mir::Const<'tcx>), rustc_middle::mir::Const<'tcx>>,
    pub lang_items: ShardedMap<LangItem, DefId>,
    pub item_names: ShardedMap<DefId, rustc_span::Symbol>,
    pub type_flags: ShardedMap<Ty<'tcx>, u8>,
    pub alloc_names: ShardedMap<AllocId, Option<std::sync::Arc<str>>>,
    pub discriminants: ShardedMap<(Ty<'tcx>, VariantIdx), Option<u128>>,
    pub struct_tails: ShardedMap<Ty<'tcx>, Ty<'tcx>>,
    pub lockstep_tails: ShardedMap<(Ty<'tcx>, Ty<'tcx>), (Ty<'tcx>, Ty<'tcx>)>,
    pub eval_consts: ShardedMap<rustc_middle::mir::UnevaluatedConst<'tcx>, ConstValue>,
    pub eval_ty_consts: ShardedMap<(Ty<'tcx>, ty::Const<'tcx>), ConstValue>,
    pub fn_ptr_instances: ShardedMap<(DefId, ty::GenericArgs<'tcx>), Option<Instance<'tcx>>>,
    pub closure_instances: ShardedMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub supertrait_slots: ShardedMap<(Ty<'tcx>, Ty<'tcx>), Option<usize>>,
    pub global_allocs: ShardedMap<AllocId, rustc_middle::mir::interpret::GlobalAlloc<'tcx>>,
    pub def_path_hashes: ShardedMap<DefId, (u64, u64)>,
    pub needs_tl_shim: ShardedMap<DefId, bool>,
    pub needs_drop: ShardedMap<Ty<'tcx>, bool>,
    pub caller_location_ty: std::sync::Mutex<Option<Ty<'tcx>>>,
}

#[derive(Default)]
pub struct QueryCache<'tcx> {
    pub layouts: FxHashMap<Ty<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub fn_abis: FxHashMap<Instance<'tcx>, &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub caller_locations: FxHashMap<Span, ConstValue>,
    pub fn_abi_extra: FxHashMap<(Instance<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fn_ptr_abis: FxHashMap<(ty::PolyFnSig<'tcx>, &'tcx ty::List<Ty<'tcx>>), &'tcx FnAbi<'tcx, Ty<'tcx>>>,
    pub fields: FieldLayouts<'tcx>,
    pub variants: VariantLayouts<'tcx>,
    pub symbols: FxHashMap<Instance<'tcx>, &'tcx str>,
    pub resolved: FxHashMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub drop_glues: FxHashMap<Ty<'tcx>, Instance<'tcx>>,
    pub has_meta: FxHashMap<Ty<'tcx>, bool>,
    pub vtables: FxHashMap<(Ty<'tcx>, Option<ty::ExistentialTraitRef<'tcx>>), AllocId>,
    pub signatures: FxHashMap<usize, Signature>,
    pub attrs: FxHashMap<InstanceKind<'tcx>, FnAttrSummary>,
    pub fn_attrs: FxHashMap<DefId, &'tcx CodegenFnAttrs>,
    pub fn_sig_info: FxHashMap<DefId, (bool, bool, usize)>,
    pub instance_mirs: FxHashMap<InstanceKind<'tcx>, &'tcx rustc_middle::mir::Body<'tcx>>,
    pub erased_tys: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub instantiated_tys: FxHashMap<(ty::GenericArgs<'tcx>, Ty<'tcx>), Ty<'tcx>>,
    pub erased_consts: FxHashMap<rustc_middle::mir::Const<'tcx>, rustc_middle::mir::Const<'tcx>>,
    pub instantiated_consts: FxHashMap<(ty::GenericArgs<'tcx>, rustc_middle::mir::Const<'tcx>), rustc_middle::mir::Const<'tcx>>,
    pub lang_items: FxHashMap<LangItem, DefId>,
    pub item_names: FxHashMap<DefId, rustc_span::Symbol>,
    pub type_flags: FxHashMap<Ty<'tcx>, u8>,
    pub alloc_names: FxHashMap<AllocId, Option<std::sync::Arc<str>>>,
    pub discriminants: FxHashMap<(Ty<'tcx>, VariantIdx), Option<u128>>,
    pub struct_tails: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub lockstep_tails: FxHashMap<(Ty<'tcx>, Ty<'tcx>), (Ty<'tcx>, Ty<'tcx>)>,
    pub eval_consts: FxHashMap<rustc_middle::mir::UnevaluatedConst<'tcx>, ConstValue>,
    pub eval_ty_consts: FxHashMap<(Ty<'tcx>, ty::Const<'tcx>), ConstValue>,
    pub fn_ptr_instances: FxHashMap<(DefId, ty::GenericArgs<'tcx>), Option<Instance<'tcx>>>,
    pub closure_instances: FxHashMap<(DefId, ty::GenericArgs<'tcx>), Instance<'tcx>>,
    pub supertrait_slots: FxHashMap<(Ty<'tcx>, Ty<'tcx>), Option<usize>>,
    pub global_allocs: FxHashMap<AllocId, rustc_middle::mir::interpret::GlobalAlloc<'tcx>>,
    pub def_path_hashes: FxHashMap<DefId, (u64, u64)>,
    pub needs_tl_shim: FxHashMap<DefId, bool>,
    pub needs_drop: FxHashMap<Ty<'tcx>, bool>,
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
    pub fn clear_queries(&mut self) {
        self.layouts.clear();
        self.fn_abis.clear();
        self.caller_locations.clear();
        self.fn_abi_extra.clear();
        self.fn_ptr_abis.clear();
        self.fields.clear();
        self.variants.clear();
        self.symbols.clear();
        self.resolved.clear();
        self.drop_glues.clear();
        self.has_meta.clear();
        self.vtables.clear();
        self.attrs.clear();
        self.fn_attrs.clear();
        self.fn_sig_info.clear();
        self.instance_mirs.clear();
        self.instantiated_tys.clear();
        self.instantiated_consts.clear();
        self.lang_items.clear();
        self.item_names.clear();
        self.type_flags.clear();
        self.alloc_names.clear();
        self.discriminants.clear();
        self.struct_tails.clear();
        self.lockstep_tails.clear();
        self.eval_consts.clear();
        self.eval_ty_consts.clear();
        self.fn_ptr_instances.clear();
        self.closure_instances.clear();
        self.supertrait_slots.clear();
        self.global_allocs.clear();
        self.def_path_hashes.clear();
        self.needs_tl_shim.clear();
        self.needs_drop.clear();
        self.caller_location_ty = None;
    }
}

pub struct CachePool<'tcx> {
    caches: std::sync::Mutex<Vec<QueryCache<'tcx>>>,
    shared: std::sync::Arc<SharedQueryCache<'tcx>>,
    lowered: Option<std::sync::Arc<LoweredCache<'tcx>>>,
    mono_info: std::sync::OnceLock<Option<std::sync::Arc<crate::monoprelower::MonoCrateInfo>>>,
    incremental: bool,
}

impl<'tcx> CachePool<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        let incremental = tcx.dep_graph.is_fully_enabled();
        let mut base_features = 0u64;
        for feature in tcx.sess.internal_target_features.iter() {
            base_features |= feature_bit(feature.as_str());
        }
        let shared = SharedQueryCache {
            prim_layouts: build_prim_layouts(tcx),
            base_features,
            ..Default::default()
        };
        let lowered = (!incremental).then(|| LoweredCache::for_crate(tcx)).flatten();
        Self {
            caches: std::sync::Mutex::new(Vec::new()),
            shared: std::sync::Arc::new(shared),
            lowered,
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

    pub fn take(&self) -> QueryCache<'tcx> {
        self.caches
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .pop()
            .unwrap_or_default()
    }

    pub fn put(&self, mut cache: QueryCache<'tcx>) {
        if self.incremental {
            cache.clear_queries();
        }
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
    pub field_checks: Vec<(rustc_middle::mir::Local, rustc_abi::FieldIdx)>,
    pub locals: Vec<crate::place::CPlace<'tcx>>,
    pub layouts: Vec<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub needs_addr: Vec<bool>,
    pub const_stores: Vec<u32>,
    pub const_operands: Vec<Option<&'tcx rustc_middle::mir::ConstOperand<'tcx>>>,
    pub const_disqualified: Vec<bool>,
    pub entry_params: Vec<Value>,
    pub call_results: Vec<Value>,
    pub pads: Vec<Option<Block>>,
    pub terminate_pads: Vec<((u8, Option<rustc_span::Span>), Block)>,
    pub empty_cleanup: Vec<bool>,
    pub worklist: Vec<BasicBlock>,
    pub mono_tys: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub call_args: Vec<Value>,
    pub call_values: Vec<(crate::place::CValue<'tcx>, bool)>,
    pub switch_cases: Vec<(u128, Block)>,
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
    pub unwind: bool,
    pub fast_debug: bool,
    pub base_features: u64,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub mono_hits: Vec<crate::monoprelower::MonoHit>,
    pub mono_misses: Vec<(FuncId, nanorust_fncache::Key)>,
    pub mono_prelower: Option<crate::monoprelower::MonoConfig>,
    pub local_prefix: String,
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
        let shared = (use_shared && !pool.incremental).then(|| pool.shared());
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
            unwind: tcx.sess.panic_strategy().unwinds(),
            fast_debug: tcx.sess.opts.optimize == rustc_session::config::OptLevel::No,
            base_features,
            precompiled: std::collections::BTreeMap::new(),
            mono_hits: Vec::new(),
            mono_misses: Vec::new(),
            mono_prelower: None,
            local_prefix: String::new(),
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
        cache
    }

    pub fn caller_location_const(&self, span: Span) -> ConstValue {
        if let Some(&value) = self.cache.borrow().caller_locations.get(&span) {
            return value;
        }
        if let Some(shared) = &self.shared
            && let Some(value) = shared.caller_locations.get(&span)
        {
            self.cache.borrow_mut().caller_locations.insert(span, value);
            return value;
        }
        let value = query(|| self.tcx.span_as_caller_location(span));
        if let Some(shared) = &self.shared {
            shared.caller_locations.insert(span, value);
        }
        self.cache.borrow_mut().caller_locations.insert(span, value);
        value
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
        Ok(true)
    }

    pub fn record_cached_body(&self, func: FuncId, instance: Instance<'tcx>) {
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
            cache
                .bodies
                .insert(instance, std::sync::Arc::new(CachedBody { body, funcs, datas, sigs }));
        }
    }

    pub fn fn_abi(&self, instance: Instance<'tcx>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        if let Some(&fn_abi) = self.cache.borrow().fn_abis.get(&instance) {
            return fn_abi;
        }
        if let Some(shared) = &self.shared
            && let Some(fn_abi) = shared.fn_abis.get(&instance)
        {
            self.cache.borrow_mut().fn_abis.insert(instance, fn_abi);
            return fn_abi;
        }
        let fn_abi = query(|| self.lcx.fn_abi_of_instance(instance, ty::List::empty()));
        if let Some(shared) = &self.shared {
            shared.fn_abis.insert(instance, fn_abi);
        }
        self.cache.borrow_mut().fn_abis.insert(instance, fn_abi);
        fn_abi
    }

    pub fn fn_abi_extra(&self, instance: Instance<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        if extra.is_empty() {
            return self.fn_abi(instance);
        }
        let key = (instance, extra);
        if let Some(&fn_abi) = self.cache.borrow().fn_abi_extra.get(&key) {
            return fn_abi;
        }
        if let Some(shared) = &self.shared
            && let Some(fn_abi) = shared.fn_abi_extra.get(&key)
        {
            self.cache.borrow_mut().fn_abi_extra.insert(key, fn_abi);
            return fn_abi;
        }
        let fn_abi = query(|| self.lcx.fn_abi_of_instance(instance, extra));
        if let Some(shared) = &self.shared {
            shared.fn_abi_extra.insert(key, fn_abi);
        }
        self.cache.borrow_mut().fn_abi_extra.insert(key, fn_abi);
        fn_abi
    }

    pub fn fn_abi_of_fn_ptr(&self, sig: ty::PolyFnSig<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> &'tcx FnAbi<'tcx, Ty<'tcx>> {
        let key = (sig, extra);
        if let Some(&fn_abi) = self.cache.borrow().fn_ptr_abis.get(&key) {
            return fn_abi;
        }
        if let Some(shared) = &self.shared
            && let Some(fn_abi) = shared.fn_ptr_abis.get(&key)
        {
            self.cache.borrow_mut().fn_ptr_abis.insert(key, fn_abi);
            return fn_abi;
        }
        let fn_abi = query(|| self.lcx.fn_abi_of_fn_ptr(sig, extra));
        if let Some(shared) = &self.shared {
            shared.fn_ptr_abis.insert(key, fn_abi);
        }
        self.cache.borrow_mut().fn_ptr_abis.insert(key, fn_abi);
        fn_abi
    }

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
            ty::Adt(def, args) => {
                if let rustc_abi::Variants::Single { index: variant_idx } = layout.variants {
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
            }
            _ => {}
        }
        let key = (layout.ty, layout.layout, index);
        if let Some(&field) = self.cache.borrow().fields.get(&key) {
            return field;
        }
        if let Some(shared) = &self.shared
            && let Some(field) = shared.fields.get(&key)
        {
            self.cache.borrow_mut().fields.insert(key, field);
            return field;
        }
        let field = query(|| layout.field(&self.lcx, index));
        if let Some(shared) = &self.shared {
            shared.fields.insert(key, field);
        }
        self.cache.borrow_mut().fields.insert(key, field);
        field
    }

    pub fn variant_layout(
        &self,
        layout: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>,
        variant: VariantIdx,
    ) -> rustc_abi::TyAndLayout<'tcx, Ty<'tcx>> {
        let key = (layout.ty, layout.layout, variant);
        if let Some(&found) = self.cache.borrow().variants.get(&key) {
            return found;
        }
        if let Some(shared) = &self.shared
            && let Some(found) = shared.variants.get(&key)
        {
            self.cache.borrow_mut().variants.insert(key, found);
            return found;
        }
        let found = query(|| layout.for_variant(&self.lcx, variant));
        if let Some(shared) = &self.shared {
            shared.variants.insert(key, found);
        }
        self.cache.borrow_mut().variants.insert(key, found);
        found
    }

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
                    let cache = self.cache.borrow();
                    if let Some(&found) = cache.layouts.get(&ty) {
                        return found;
                    }
                    if let Some(base) = self.prim_layouts[PRIM_THIN_REF]
                        && cache.layouts.get(&pointee).is_some_and(|p| p.is_sized())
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
                    let cache = self.cache.borrow();
                    if let Some(&found) = cache.layouts.get(&ty) {
                        return found;
                    }
                    if let Some(base) = self.prim_layouts[PRIM_THIN_PTR]
                        && cache.layouts.get(&pointee).is_some_and(|p| p.is_sized())
                    {
                        return rustc_abi::TyAndLayout { ty, layout: base.layout };
                    }
                }
            }
            _ => {
                if let Some(&layout) = self.cache.borrow().layouts.get(&ty) {
                    return layout;
                }
            }
        }
        if let Some(shared) = &self.shared
            && let Some(layout) = shared.layouts.get(&ty)
        {
            self.cache.borrow_mut().layouts.insert(ty, layout);
            return layout;
        }
        let layout = query(|| rustc_middle::ty::layout::LayoutOf::layout_of(&self.lcx, ty));
        if let Some(shared) = &self.shared {
            shared.layouts.insert(ty, layout);
        }
        self.cache.borrow_mut().layouts.insert(ty, layout);
        layout
    }

    pub fn expect_resolve(&self, def_id: DefId, args: ty::GenericArgs<'tcx>, span: Span) -> Instance<'tcx> {
        let key = (def_id, args);
        if let Some(&instance) = self.cache.borrow().resolved.get(&key) {
            return instance;
        }
        if let Some(shared) = &self.shared
            && let Some(instance) = shared.resolved.get(&key)
        {
            self.cache.borrow_mut().resolved.insert(key, instance);
            return instance;
        }
        let instance = query(|| Instance::expect_resolve(self.tcx, ty::TypingEnv::fully_monomorphized(), def_id, args, span));
        if let Some(shared) = &self.shared {
            shared.resolved.insert(key, instance);
        }
        self.cache.borrow_mut().resolved.insert(key, instance);
        instance
    }

    pub fn resolve_drop_glue(&self, ty: Ty<'tcx>) -> Instance<'tcx> {
        if let Some(&instance) = self.cache.borrow().drop_glues.get(&ty) {
            return instance;
        }
        if let Some(shared) = &self.shared
            && let Some(instance) = shared.drop_glues.get(&ty)
        {
            self.cache.borrow_mut().drop_glues.insert(ty, instance);
            return instance;
        }
        let instance = query(|| Instance::resolve_drop_glue(self.tcx, ty));
        if let Some(shared) = &self.shared {
            shared.drop_glues.insert(ty, instance);
        }
        self.cache.borrow_mut().drop_glues.insert(ty, instance);
        instance
    }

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
            ty::Tuple(fields) if fields.is_empty() => return false,
            ty::Adt(def, _) if def.is_enum() || def.is_union() => return false,
            _ => {}
        }
        {
            let cache = self.cache.borrow();
            if let Some(&meta) = cache.has_meta.get(&ty) {
                return meta;
            }
            if let Some(layout) = cache.layouts.get(&ty)
                && layout.is_sized()
            {
                return false;
            }
        }
        if let Some(shared) = &self.shared
            && let Some(meta) = shared.has_meta.get(&ty)
        {
            self.cache.borrow_mut().has_meta.insert(ty, meta);
            return meta;
        }
        let meta = query(|| {
            let env = ty::TypingEnv::fully_monomorphized();
            if ty.is_sized(self.tcx, env) {
                false
            } else {
                !matches!(self.tcx.struct_tail_for_codegen(ty, env).kind(), ty::Foreign(_))
            }
        });
        if let Some(shared) = &self.shared {
            shared.has_meta.insert(ty, meta);
        }
        self.cache.borrow_mut().has_meta.insert(ty, meta);
        meta
    }

    pub fn vtable_allocation(&self, ty: Ty<'tcx>, trait_ref: Option<ty::ExistentialTraitRef<'tcx>>) -> AllocId {
        let key = (ty, trait_ref);
        if let Some(&alloc) = self.cache.borrow().vtables.get(&key) {
            return alloc;
        }
        if let Some(shared) = &self.shared
            && let Some(alloc) = shared.vtables.get(&key)
        {
            self.cache.borrow_mut().vtables.insert(key, alloc);
            return alloc;
        }
        let alloc = query(|| self.tcx.vtable_allocation(key));
        if let Some(shared) = &self.shared {
            shared.vtables.insert(key, alloc);
        }
        self.cache.borrow_mut().vtables.insert(key, alloc);
        alloc
    }

    pub fn fn_attr_summary(&self, def: InstanceKind<'tcx>) -> FnAttrSummary {
        if let Some(&summary) = self.cache.borrow().attrs.get(&def) {
            return summary;
        }
        if let Some(shared) = &self.shared
            && let Some(summary) = shared.attrs.get(&def)
        {
            self.cache.borrow_mut().attrs.insert(def, summary);
            return summary;
        }
        let summary = query(|| summarize_attrs(&self.tcx.codegen_instance_attrs(def)));
        if let Some(shared) = &self.shared {
            shared.attrs.insert(def, summary);
        }
        self.cache.borrow_mut().attrs.insert(def, summary);
        summary
    }

    pub fn codegen_fn_attrs(&self, def_id: DefId) -> &'tcx CodegenFnAttrs {
        if let Some(&attrs) = self.cache.borrow().fn_attrs.get(&def_id) {
            return attrs;
        }
        if let Some(shared) = &self.shared
            && let Some(attrs) = shared.fn_attrs.get(&def_id)
        {
            self.cache.borrow_mut().fn_attrs.insert(def_id, attrs);
            return attrs;
        }
        let attrs = self.tcx.codegen_fn_attrs(def_id);
        if let Some(shared) = &self.shared {
            shared.fn_attrs.insert(def_id, attrs);
        }
        self.cache.borrow_mut().fn_attrs.insert(def_id, attrs);
        attrs
    }

    pub fn fn_sig_info(&self, def_id: DefId) -> (bool, bool, usize) {
        if let Some(&info) = self.cache.borrow().fn_sig_info.get(&def_id) {
            return info;
        }
        if let Some(shared) = &self.shared
            && let Some(info) = shared.fn_sig_info.get(&def_id)
        {
            self.cache.borrow_mut().fn_sig_info.insert(def_id, info);
            return info;
        }
        let raw_sig = self.tcx.fn_sig(def_id).skip_binder().skip_binder();
        let info = (
            raw_sig.c_variadic(),
            raw_sig.abi() == rustc_abi::ExternAbi::RustCall,
            raw_sig.inputs().len(),
        );
        if let Some(shared) = &self.shared {
            shared.fn_sig_info.insert(def_id, info);
        }
        self.cache.borrow_mut().fn_sig_info.insert(def_id, info);
        info
    }

    pub fn instance_mir(&self, def: InstanceKind<'tcx>) -> &'tcx rustc_middle::mir::Body<'tcx> {
        if let Some(&mir) = self.cache.borrow().instance_mirs.get(&def) {
            return mir;
        }
        if let Some(shared) = &self.shared
            && let Some(mir) = shared.instance_mirs.get(&def)
        {
            self.cache.borrow_mut().instance_mirs.insert(def, mir);
            return mir;
        }
        let mir = query(|| self.tcx.instance_mir(def));
        if let Some(shared) = &self.shared {
            shared.instance_mirs.insert(def, mir);
        }
        self.cache.borrow_mut().instance_mirs.insert(def, mir);
        mir
    }

    pub fn erase_ty(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if !ty.flags().intersects(ERASE_REGION_FLAGS) {
            return ty;
        }
        if let Some(&mono) = self.cache.borrow().erased_tys.get(&ty) {
            return mono;
        }
        if let Some(shared) = &self.pure_shared
            && let Some(mono) = shared.erased_tys.get(&ty)
        {
            self.cache.borrow_mut().erased_tys.insert(ty, mono);
            return mono;
        }
        let mono = query(|| self.tcx.erase_and_anonymize_regions(ty));
        if let Some(shared) = &self.pure_shared {
            shared.erased_tys.insert(ty, mono);
        }
        self.cache.borrow_mut().erased_tys.insert(ty, mono);
        mono
    }

    pub fn instantiate_ty(&self, instance: Instance<'tcx>, ty: Ty<'tcx>) -> Ty<'tcx> {
        let key = (instance.args, ty);
        if let Some(&mono) = self.cache.borrow().instantiated_tys.get(&key) {
            return mono;
        }
        if let Some(shared) = &self.shared
            && let Some(mono) = shared.instantiated_tys.get(&key)
        {
            self.cache.borrow_mut().instantiated_tys.insert(key, mono);
            return mono;
        }
        let mono = query(|| {
            instance.instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                ty::TypingEnv::fully_monomorphized(),
                ty::EarlyBinder::bind(self.tcx, ty),
            )
        });
        if let Some(shared) = &self.shared {
            shared.instantiated_tys.insert(key, mono);
        }
        self.cache.borrow_mut().instantiated_tys.insert(key, mono);
        mono
    }

    pub fn erase_const(&self, value: rustc_middle::mir::Const<'tcx>) -> rustc_middle::mir::Const<'tcx> {
        if let Some(&mono) = self.cache.borrow().erased_consts.get(&value) {
            return mono;
        }
        if let Some(shared) = &self.pure_shared
            && let Some(mono) = shared.erased_consts.get(&value)
        {
            self.cache.borrow_mut().erased_consts.insert(value, mono);
            return mono;
        }
        let mono = query(|| self.tcx.erase_and_anonymize_regions(value));
        if let Some(shared) = &self.pure_shared {
            shared.erased_consts.insert(value, mono);
        }
        self.cache.borrow_mut().erased_consts.insert(value, mono);
        mono
    }

    pub fn require_lang_item(&self, item: LangItem, span: Span) -> DefId {
        if let Some(&def_id) = self.cache.borrow().lang_items.get(&item) {
            return def_id;
        }
        if let Some(shared) = &self.shared
            && let Some(def_id) = shared.lang_items.get(&item)
        {
            self.cache.borrow_mut().lang_items.insert(item, def_id);
            return def_id;
        }
        let def_id = self.tcx.require_lang_item(item, span);
        if let Some(shared) = &self.shared {
            shared.lang_items.insert(item, def_id);
        }
        self.cache.borrow_mut().lang_items.insert(item, def_id);
        def_id
    }

    pub fn caller_location_ty(&self) -> Ty<'tcx> {
        if let Some(ty) = self.cache.borrow().caller_location_ty {
            return ty;
        }
        if let Some(shared) = &self.shared
            && let Some(ty) = *shared.caller_location_ty.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
        {
            self.cache.borrow_mut().caller_location_ty = Some(ty);
            return ty;
        }
        let ty = self.tcx.caller_location_ty();
        if let Some(shared) = &self.shared {
            *shared.caller_location_ty.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(ty);
        }
        self.cache.borrow_mut().caller_location_ty = Some(ty);
        ty
    }

    pub fn item_name(&self, def_id: DefId) -> rustc_span::Symbol {
        if let Some(&name) = self.cache.borrow().item_names.get(&def_id) {
            return name;
        }
        if let Some(shared) = &self.shared
            && let Some(name) = shared.item_names.get(&def_id)
        {
            self.cache.borrow_mut().item_names.insert(def_id, name);
            return name;
        }
        let name = self.tcx.item_name(def_id);
        if let Some(shared) = &self.shared {
            shared.item_names.insert(def_id, name);
        }
        self.cache.borrow_mut().item_names.insert(def_id, name);
        name
    }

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
            ty::Array(elem, _) | ty::Slice(elem) => self.type_needs_drop(elem),
            _ => {
                {
                    let cache = self.cache.borrow();
                    if let Some(&needs) = cache.needs_drop.get(&ty) {
                        return needs;
                    }
                    if let Some(&flags) = cache.type_flags.get(&ty) {
                        return (flags & 2) != 0;
                    }
                }
                if let Some(shared) = &self.shared
                    && let Some(needs) = shared.needs_drop.get(&ty)
                {
                    self.cache.borrow_mut().needs_drop.insert(ty, needs);
                    return needs;
                }
                let needs = query(|| ty.needs_drop(self.tcx, ty::TypingEnv::fully_monomorphized()));
                if let Some(shared) = &self.shared {
                    shared.needs_drop.insert(ty, needs);
                }
                self.cache.borrow_mut().needs_drop.insert(ty, needs);
                needs
            }
        }
    }

    pub fn global_alloc(&self, alloc_id: AllocId) -> rustc_middle::mir::interpret::GlobalAlloc<'tcx> {
        if let Some(alloc) = self.cache.borrow().global_allocs.get(&alloc_id) {
            return alloc.clone();
        }
        if let Some(shared) = &self.shared
            && let Some(alloc) = shared.global_allocs.get(&alloc_id)
        {
            self.cache.borrow_mut().global_allocs.insert(alloc_id, alloc.clone());
            return alloc;
        }
        let alloc = query(|| self.tcx.global_alloc(alloc_id));
        if let Some(shared) = &self.shared {
            shared.global_allocs.insert(alloc_id, alloc.clone());
        }
        self.cache.borrow_mut().global_allocs.insert(alloc_id, alloc.clone());
        alloc
    }

    pub fn def_path_hash_parts(&self, def_id: DefId) -> (u64, u64) {
        if let Some(&parts) = self.cache.borrow().def_path_hashes.get(&def_id) {
            return parts;
        }
        if let Some(shared) = &self.shared
            && let Some(parts) = shared.def_path_hashes.get(&def_id)
        {
            self.cache.borrow_mut().def_path_hashes.insert(def_id, parts);
            return parts;
        }
        let (hi, lo) = self.tcx.def_path_hash(def_id).0.split();
        let parts = (hi.as_u64(), lo.as_u64());
        if let Some(shared) = &self.shared {
            shared.def_path_hashes.insert(def_id, parts);
        }
        self.cache.borrow_mut().def_path_hashes.insert(def_id, parts);
        parts
    }

    pub fn needs_thread_local_shim(&self, def_id: DefId) -> bool {
        if let Some(&needs) = self.cache.borrow().needs_tl_shim.get(&def_id) {
            return needs;
        }
        if let Some(shared) = &self.shared
            && let Some(needs) = shared.needs_tl_shim.get(&def_id)
        {
            self.cache.borrow_mut().needs_tl_shim.insert(def_id, needs);
            return needs;
        }
        let needs = self.tcx.needs_thread_local_shim(def_id);
        if let Some(shared) = &self.shared {
            shared.needs_tl_shim.insert(def_id, needs);
        }
        self.cache.borrow_mut().needs_tl_shim.insert(def_id, needs);
        needs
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
        if let Some(&flags) = self.cache.borrow().type_flags.get(&ty) {
            return flags;
        }
        if let Some(shared) = &self.shared
            && let Some(flags) = shared.type_flags.get(&ty)
        {
            self.cache.borrow_mut().type_flags.insert(ty, flags);
            return flags;
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let flags = u8::from(ty.is_freeze(self.tcx, env)) | (u8::from(ty.needs_drop(self.tcx, env)) << 1);
        if let Some(shared) = &self.shared {
            shared.type_flags.insert(ty, flags);
        }
        self.cache.borrow_mut().type_flags.insert(ty, flags);
        flags
    }

    pub fn discriminant_for_variant(&self, ty: Ty<'tcx>, variant: VariantIdx) -> Option<u128> {
        let key = (ty, variant);
        if let Some(&val) = self.cache.borrow().discriminants.get(&key) {
            return val;
        }
        if let Some(shared) = &self.shared
            && let Some(val) = shared.discriminants.get(&key)
        {
            self.cache.borrow_mut().discriminants.insert(key, val);
            return val;
        }
        let val = ty.discriminant_for_variant(self.tcx, variant).map(|discr| discr.val);
        if let Some(shared) = &self.shared {
            shared.discriminants.insert(key, val);
        }
        self.cache.borrow_mut().discriminants.insert(key, val);
        val
    }

    pub fn struct_tail(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if let Some(&tail) = self.cache.borrow().struct_tails.get(&ty) {
            return tail;
        }
        if let Some(shared) = &self.shared
            && let Some(tail) = shared.struct_tails.get(&ty)
        {
            self.cache.borrow_mut().struct_tails.insert(ty, tail);
            return tail;
        }
        let tail = self.tcx.struct_tail_for_codegen(ty, ty::TypingEnv::fully_monomorphized());
        if let Some(shared) = &self.shared {
            shared.struct_tails.insert(ty, tail);
        }
        self.cache.borrow_mut().struct_tails.insert(ty, tail);
        tail
    }

    pub fn struct_lockstep_tails(&self, source: Ty<'tcx>, target: Ty<'tcx>) -> (Ty<'tcx>, Ty<'tcx>) {
        let key = (source, target);
        if let Some(&tails) = self.cache.borrow().lockstep_tails.get(&key) {
            return tails;
        }
        if let Some(shared) = &self.shared
            && let Some(tails) = shared.lockstep_tails.get(&key)
        {
            self.cache.borrow_mut().lockstep_tails.insert(key, tails);
            return tails;
        }
        let tails = self
            .tcx
            .struct_lockstep_tails_for_codegen(source, target, ty::TypingEnv::fully_monomorphized());
        if let Some(shared) = &self.shared {
            shared.lockstep_tails.insert(key, tails);
        }
        self.cache.borrow_mut().lockstep_tails.insert(key, tails);
        tails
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

    pub fn eval_const(&self, value: rustc_middle::mir::Const<'tcx>, span: Span) -> Option<ConstValue> {
        match value {
            rustc_middle::mir::Const::Val(v, _) => Some(v),
            rustc_middle::mir::Const::Unevaluated(uv, _) => {
                if let Some(&cached) = self.cache.borrow().eval_consts.get(&uv) {
                    return Some(cached);
                }
                if let Some(shared) = &self.shared
                    && let Some(cached) = shared.eval_consts.get(&uv)
                {
                    self.cache.borrow_mut().eval_consts.insert(uv, cached);
                    return Some(cached);
                }
                let Ok(evaluated) = query(|| value.eval(self.tcx, ty::TypingEnv::fully_monomorphized(), span)) else {
                    return None;
                };
                if let Some(shared) = &self.shared {
                    shared.eval_consts.insert(uv, evaluated);
                }
                self.cache.borrow_mut().eval_consts.insert(uv, evaluated);
                Some(evaluated)
            }
            rustc_middle::mir::Const::Ty(ty, ct) => {
                let key = (ty, ct);
                if let Some(&cached) = self.cache.borrow().eval_ty_consts.get(&key) {
                    return Some(cached);
                }
                if let Some(shared) = &self.shared
                    && let Some(cached) = shared.eval_ty_consts.get(&key)
                {
                    self.cache.borrow_mut().eval_ty_consts.insert(key, cached);
                    return Some(cached);
                }
                let Ok(evaluated) = query(|| value.eval(self.tcx, ty::TypingEnv::fully_monomorphized(), span)) else {
                    return None;
                };
                if let Some(shared) = &self.shared {
                    shared.eval_ty_consts.insert(key, evaluated);
                }
                self.cache.borrow_mut().eval_ty_consts.insert(key, evaluated);
                Some(evaluated)
            }
        }
    }

    pub fn resolve_for_fn_ptr(&self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Option<Instance<'tcx>> {
        let key = (def_id, args);
        if let Some(&cached) = self.cache.borrow().fn_ptr_instances.get(&key) {
            return cached;
        }
        if let Some(shared) = &self.shared
            && let Some(cached) = shared.fn_ptr_instances.get(&key)
        {
            self.cache.borrow_mut().fn_ptr_instances.insert(key, cached);
            return cached;
        }
        let resolved = query(|| Instance::resolve_for_fn_ptr(self.tcx, ty::TypingEnv::fully_monomorphized(), def_id, args));
        if let Some(shared) = &self.shared {
            shared.fn_ptr_instances.insert(key, resolved);
        }
        self.cache.borrow_mut().fn_ptr_instances.insert(key, resolved);
        resolved
    }

    pub fn resolve_closure(&self, def_id: DefId, args: ty::GenericArgs<'tcx>) -> Instance<'tcx> {
        let key = (def_id, args);
        if let Some(&cached) = self.cache.borrow().closure_instances.get(&key) {
            return cached;
        }
        if let Some(shared) = &self.shared
            && let Some(cached) = shared.closure_instances.get(&key)
        {
            self.cache.borrow_mut().closure_instances.insert(key, cached);
            return cached;
        }
        let resolved = query(|| Instance::resolve_closure(self.tcx, def_id, args, ty::ClosureKind::FnOnce));
        if let Some(shared) = &self.shared {
            shared.closure_instances.insert(key, resolved);
        }
        self.cache.borrow_mut().closure_instances.insert(key, resolved);
        resolved
    }

    pub fn supertrait_vtable_slot(&self, source: Ty<'tcx>, target: Ty<'tcx>) -> Option<usize> {
        let key = (source, target);
        if let Some(&cached) = self.cache.borrow().supertrait_slots.get(&key) {
            return cached;
        }
        if let Some(shared) = &self.shared
            && let Some(cached) = shared.supertrait_slots.get(&key)
        {
            self.cache.borrow_mut().supertrait_slots.insert(key, cached);
            return cached;
        }
        let slot = query(|| self.tcx.supertrait_vtable_slot((source, target)));
        if let Some(shared) = &self.shared {
            shared.supertrait_slots.insert(key, slot);
        }
        self.cache.borrow_mut().supertrait_slots.insert(key, slot);
        slot
    }

    pub fn instantiate_const(&self, instance: Instance<'tcx>, value: rustc_middle::mir::Const<'tcx>) -> rustc_middle::mir::Const<'tcx> {
        let key = (instance.args, value);
        if let Some(&cached) = self.cache.borrow().instantiated_consts.get(&key) {
            return cached;
        }
        if let Some(shared) = &self.shared
            && let Some(cached) = shared.instantiated_consts.get(&key)
        {
            self.cache.borrow_mut().instantiated_consts.insert(key, cached);
            return cached;
        }
        let result = query(|| {
            instance.instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                ty::TypingEnv::fully_monomorphized(),
                ty::EarlyBinder::bind(self.tcx, value),
            )
        });
        if let Some(shared) = &self.shared {
            shared.instantiated_consts.insert(key, result);
        }
        self.cache.borrow_mut().instantiated_consts.insert(key, result);
        result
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

    pub fn symbol_name_str(&self, instance: Instance<'tcx>) -> &'tcx str {
        if let Some(&name) = self.cache.borrow().symbols.get(&instance) {
            return name;
        }
        if let Some(shared) = &self.shared
            && let Some(name) = shared.symbols.get(&instance)
        {
            self.cache.borrow_mut().symbols.insert(instance, name);
            return name;
        }
        let name = query(|| self.tcx.symbol_name(instance).name);
        if let Some(shared) = &self.shared {
            shared.symbols.insert(instance, name);
        }
        self.cache.borrow_mut().symbols.insert(instance, name);
        name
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
        }
        Ok(id)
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
        self.instances.reserve(items.len());
        self.names.reserve(items.len());
        self.module.funcs.reserve(items.len());
        let mut naked: Vec<usize> = Vec::new();
        let mono_cfg = self.mono_prelower.take();
        let mut fn_meta: Vec<(usize, FuncId, Linkage, Visibility, FnAttrSummary)> = Vec::with_capacity(items.len());
        for (index, (item, data)) in items.iter().enumerate() {
            if let MonoItem::Fn(instance) = item {
                let summary = self.fn_attr_summary(instance.def);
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
        let mut mono_hit_mask: Vec<bool> = Vec::new();
        let mut mono_miss_keys: Vec<Option<(FuncId, nanorust_fncache::Key)>> = Vec::new();
        if let Some(cfg) = mono_cfg.as_ref() {
            mono_hit_mask.resize(items.len(), false);
            mono_miss_keys.resize(items.len(), None);
            for &(index, func, linkage, visibility, summary) in &fn_meta {
                if let MonoItem::Fn(instance) = &items[index].0 {
                    if let Some(key) = crate::monoprelower::mono_key(self, *instance, summary, linkage, visibility, &cfg.crate_info) {
                        if let Some(hit) = crate::monoprelower::try_hit(self, cfg, func, key)? {
                            self.mono_hits.push(hit);
                            mono_hit_mask[index] = true;
                            continue;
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
                            self.mono_misses.push((*func, *key));
                        }
                        res
                    };
                    let Err(error) = lowered else {
                        continue;
                    };
                    let error = Unsupported(format!("{} (in {})", error.0, self.symbol_name(*instance)));
                    let Some(path) = survey else {
                        self.mono_prelower = mono_cfg;
                        return Err(error);
                    };
                    survey_record(path, &error.0);
                    first_error.get_or_insert(error);
                }
                MonoItem::Static(def_id) => {
                    let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                    crate::constant::define_static(self, *def_id, linkage, visibility)?;
                }
                MonoItem::GlobalAsm(_) => return unsupported("global_asm!"),
            }
        }
        self.mono_prelower = mono_cfg;
        if let Some(error) = first_error {
            return Err(error);
        }
        crate::shims::maybe_create_entry_wrapper(self, primary)?;
        crate::constant::define_all(self)
    }

    pub fn is_thread_local(&self, def_id: DefId) -> bool {
        self.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::THREAD_LOCAL)
    }
}

fn remap_body_ids(body: &mut nanorust_ir::Body, func_map: &[FuncId], data_map: &[DataId], sig_map: &[nanorust_ir::SigId]) {
    for inst in &mut body.insts {
        match inst {
            nanorust_ir::InstData::FuncAddr { func }
            | nanorust_ir::InstData::Call {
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
        "ssse3" => SSSE3,
        "sse4.1" => SSE41,
        "sse4.2" => SSE42,
        "popcnt" => POPCNT,
        "avx" => AVX,
        "avx2" => AVX2,
        "bmi1" => BMI1,
        "bmi2" => BMI2,
        "lzcnt" => LZCNT,
        "sha" => SHA,
        "aes" => AES,
        "pclmulqdq" => PCLMULQDQ,
        "fma" => FMA,
        "neon" => NEON,
        _ => 0,
    }
}
