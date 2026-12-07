use crate::lower::{R, Unsupported, unsupported};
use nanorust_ir::{
    AbiParam, Block, CallConv, Data, DataId, FuncId, Linkage, Module, ParamKind, Signature, SymbolRef, Type, Value, Visibility,
};
use rustc_abi::{HasDataLayout, TargetDataLayout, VariantIdx};
use rustc_attr_ir::LangItem;
use rustc_attr_ir::Linkage as RLinkage;
use rustc_data_structures::fx::{FxHashMap, FxHashSet, FxHasher};
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::{CodegenFnAttrFlags, CodegenFnAttrs};
use rustc_middle::mir::BasicBlock;
use rustc_middle::mir::interpret::AllocId;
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

const PRIM_LAYOUTS_LEN: usize = 18;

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
        ty::Tuple(fields) if fields.is_empty() => Some(17),
        _ => None,
    }
}

fn build_prim_layouts<'tcx>(tcx: TyCtxt<'tcx>) -> [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN] {
    let lcx = LayoutCx(tcx);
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
    pub lang_items: ShardedMap<LangItem, DefId>,
    pub item_names: ShardedMap<DefId, rustc_span::Symbol>,
    pub type_flags: ShardedMap<Ty<'tcx>, u8>,
    pub alloc_names: ShardedMap<AllocId, Option<String>>,
    pub discriminants: ShardedMap<(Ty<'tcx>, VariantIdx), Option<u128>>,
    pub struct_tails: ShardedMap<Ty<'tcx>, Ty<'tcx>>,
    pub lockstep_tails: ShardedMap<(Ty<'tcx>, Ty<'tcx>), (Ty<'tcx>, Ty<'tcx>)>,
    pub caller_location_ty: std::sync::Mutex<Option<Ty<'tcx>>>,
}

#[derive(Default)]
pub struct QueryCache<'tcx> {
    pub layouts: FxHashMap<Ty<'tcx>, rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub fn_abis: FxHashMap<Instance<'tcx>, &'tcx FnAbi<'tcx, Ty<'tcx>>>,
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
    pub lang_items: FxHashMap<LangItem, DefId>,
    pub item_names: FxHashMap<DefId, rustc_span::Symbol>,
    pub type_flags: FxHashMap<Ty<'tcx>, u8>,
    pub alloc_names: FxHashMap<AllocId, Option<String>>,
    pub discriminants: FxHashMap<(Ty<'tcx>, VariantIdx), Option<u128>>,
    pub struct_tails: FxHashMap<Ty<'tcx>, Ty<'tcx>>,
    pub lockstep_tails: FxHashMap<(Ty<'tcx>, Ty<'tcx>), (Ty<'tcx>, Ty<'tcx>)>,
    pub caller_location_ty: Option<Ty<'tcx>>,
    pub lower_scratch: LowerScratch<'tcx>,
    pub verify: nanorust_ir::VerifyScratch,
    pub instances: FxHashMap<Instance<'tcx>, FuncId>,
    pub names: FxHashMap<Cow<'tcx, str>, SymbolRef>,
    pub statics: FxHashMap<DefId, (DataId, bool)>,
    pub allocs: FxHashMap<AllocId, DataId>,
    pub todo: Vec<TodoItem>,
    pub done: FxHashSet<TodoItem>,
}

pub struct CachePool<'tcx> {
    caches: std::sync::Mutex<Vec<QueryCache<'tcx>>>,
    shared: std::sync::Arc<SharedQueryCache<'tcx>>,
}

impl<'tcx> CachePool<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        let mut base_features = 0u64;
        for feature in tcx.sess.internal_target_features.iter() {
            base_features |= feature_bit(feature.as_str());
        }
        let shared = SharedQueryCache {
            prim_layouts: build_prim_layouts(tcx),
            base_features,
            ..Default::default()
        };
        Self {
            caches: std::sync::Mutex::new(Vec::new()),
            shared: std::sync::Arc::new(shared),
        }
    }

    pub fn shared(&self) -> std::sync::Arc<SharedQueryCache<'tcx>> {
        std::sync::Arc::clone(&self.shared)
    }

    pub fn take(&self) -> QueryCache<'tcx> {
        self.caches
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .pop()
            .unwrap_or_default()
    }

    pub fn put(&self, cache: QueryCache<'tcx>) {
        self.caches.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(cache);
    }
}

#[derive(Default)]
pub struct LowerScratch<'tcx> {
    pub builder: nanorust_ir::FunctionBuilderScratch,
    pub blocks: Vec<Block>,
    pub locals: Vec<crate::place::CPlace<'tcx>>,
    pub layouts: Vec<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>,
    pub needs_addr: Vec<bool>,
    pub const_stores: Vec<u32>,
    pub const_operands: Vec<Option<&'tcx rustc_middle::mir::ConstOperand<'tcx>>>,
    pub const_disqualified: Vec<bool>,
    pub entry_params: Vec<Value>,
    pub call_results: Vec<Value>,
    pub pads: FxHashMap<BasicBlock, Block>,
    pub terminate_pads: FxHashMap<(u8, Option<rustc_span::Span>), Block>,
    pub empty_cleanup: Vec<bool>,
    pub const_locals: FxHashMap<rustc_middle::mir::Local, &'tcx rustc_middle::mir::ConstOperand<'tcx>>,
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
    pub unwind: bool,
    pub base_features: u64,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub local_prefix: String,
    pub verify: nanorust_ir::VerifyScratch,
    pub lower_scratch: LowerScratch<'tcx>,
    pub prim_layouts: [Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>>; PRIM_LAYOUTS_LEN],
    pub cache: std::cell::RefCell<QueryCache<'tcx>>,
    pub shared: Option<std::sync::Arc<SharedQueryCache<'tcx>>>,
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
        mut cache: QueryCache<'tcx>,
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
        let lower_scratch = std::mem::take(&mut cache.lower_scratch);
        let verify = std::mem::take(&mut cache.verify);
        let instances = std::mem::take(&mut cache.instances);
        let names = std::mem::take(&mut cache.names);
        let statics = std::mem::take(&mut cache.statics);
        let allocs = std::mem::take(&mut cache.allocs);
        let todo = std::mem::take(&mut cache.todo);
        let done = std::mem::take(&mut cache.done);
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
            unwind: tcx.sess.panic_strategy().unwinds(),
            base_features,
            precompiled: std::collections::BTreeMap::new(),
            local_prefix: String::new(),
            verify,
            lower_scratch,
            prim_layouts: match shared.as_ref() {
                Some(s) => s.prim_layouts,
                None => build_prim_layouts(tcx),
            },
            cache: std::cell::RefCell::new(cache),
            shared,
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
        cache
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
        if let Some(&layout) = self.cache.borrow().layouts.get(&ty) {
            return layout;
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
            _ => {}
        }
        if let Some(&meta) = self.cache.borrow().has_meta.get(&ty) {
            return meta;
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
        if let Some(shared) = &self.shared
            && let Some(mono) = shared.erased_tys.get(&ty)
        {
            self.cache.borrow_mut().erased_tys.insert(ty, mono);
            return mono;
        }
        let mono = query(|| self.tcx.erase_and_anonymize_regions(ty));
        if let Some(shared) = &self.shared {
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
        if let Some(shared) = &self.shared
            && let Some(mono) = shared.erased_consts.get(&value)
        {
            self.cache.borrow_mut().erased_consts.insert(value, mono);
            return mono;
        }
        let mono = query(|| self.tcx.erase_and_anonymize_regions(value));
        if let Some(shared) = &self.shared {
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
                | ty::Ref(_, _, rustc_ast::Mutability::Not)
        ) {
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

    pub fn cached_alloc_name(&self, alloc_id: AllocId) -> Option<Option<String>> {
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

    pub fn store_alloc_name(&self, alloc_id: AllocId, name: Option<String>) {
        if let Some(shared) = &self.shared {
            shared.alloc_names.insert(alloc_id, name.clone());
        }
        self.cache.borrow_mut().alloc_names.insert(alloc_id, name);
    }

    pub fn requires_caller_location(&self, def: InstanceKind<'tcx>) -> bool {
        match def {
            InstanceKind::Item(_) => self.fn_attr_summary(def).track_caller,
            InstanceKind::Shim(ty::ShimKind::ClosureOnce { track_caller, .. }) => track_caller,
            _ => def.requires_caller_location(self.tcx),
        }
    }

    pub fn signature_of(&self, fn_abi: &'tcx FnAbi<'tcx, Ty<'tcx>>) -> R<Signature> {
        let key = fn_abi as *const FnAbi<'tcx, Ty<'tcx>> as usize;
        if let Some(sig) = self.cache.borrow().signatures.get(&key) {
            return Ok(sig.clone());
        }
        if let Some(shared) = &self.shared
            && let Some(sig) = shared.signatures.get(&key)
        {
            self.cache.borrow_mut().signatures.insert(key, sig.clone());
            return Ok(sig);
        }
        let sig = crate::abi::signature(self.tcx, fn_abi)?;
        if let Some(shared) = &self.shared {
            shared.signatures.insert(key, sig.clone());
        }
        self.cache.borrow_mut().signatures.insert(key, sig.clone());
        Ok(sig)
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
        if linkage != Linkage::Import {
            let summary = self.fn_attr_summary(instance.def);
            let function = &mut self.module.funcs[id.index()];
            function.target_features = self.base_features | summary.features;
            function.inline = summary.inline;
            function.cold = summary.cold;
        }
        Ok(id)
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
        self.declare_func(name, sig, Linkage::Import, Visibility::Default)
    }

    pub fn lower_items(&mut self, items: &[(MonoItem<'tcx>, MonoItemData)], primary: bool) -> R<()> {
        self.instances.reserve(items.len());
        self.names.reserve(items.len());
        let mut naked: Vec<usize> = Vec::new();
        for (index, (item, data)) in items.iter().enumerate() {
            if let MonoItem::Fn(instance) = item {
                let summary = self.fn_attr_summary(instance.def);
                let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                if summary.naked {
                    self.declare_instance(*instance, Linkage::Import, Visibility::Default)?;
                    naked.push(index);
                    continue;
                }
                self.declare_instance(*instance, linkage, visibility)?;
            }
        }
        static SURVEY: std::sync::OnceLock<Option<std::ffi::OsString>> = std::sync::OnceLock::new();
        let survey = SURVEY.get_or_init(|| std::env::var_os("NANORUST_SURVEY"));
        let mut first_error: Option<Unsupported> = None;
        for (index, (item, data)) in items.iter().enumerate() {
            match item {
                MonoItem::Fn(instance) => {
                    let lowered = if !naked.is_empty() && naked.binary_search(&index).is_ok() {
                        let (linkage, visibility) = map_linkage(data.linkage, data.visibility)?;
                        crate::asm::lower_naked(self, *instance, linkage, visibility)
                    } else {
                        crate::lower::lower_fn(self, *instance)
                    };
                    let Err(error) = lowered else {
                        continue;
                    };
                    let error = Unsupported(format!("{} (in {})", error.0, self.symbol_name(*instance)));
                    let Some(path) = survey else {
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
