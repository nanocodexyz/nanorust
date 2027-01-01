use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Field, NONE, World};
use nanorust_export::Record;
use nanorust_export::schema::{self, TAG_CONST, TAG_REGION, TAG_TY, untag};
use nanorust_export::section::S;
use nanorust_index::IndexVec;
use nanorust_ir::{FastMap, FastSet, Kernel};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

pub type DynPred = (u8, u128, Vec<Ty>, Option<Ty>);
type TraitCandKey = (u128, u32, Option<u128>, bool, u8);
type ExtMethodEntry = (u32, Ty);

type ImplRowEntry = (u16, u32, bool);
type ImplSelfArgs = (u32, Ty, Vec<Ty>);
type ImplTraitPreds = Vec<(u128, Vec<Ty>)>;
type DefProjection = (u128, String, Vec<Ty>, Ty);

pub(crate) type ScopeTraitMethods = Rc<FastMap<u32, Vec<(u32, u32)>>>;

fn deps_strict() -> bool {
    static STRICT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *STRICT.get_or_init(|| std::env::var_os("NANORUST_FRONT_STRICT").is_some_and(|v| v == "1" || v == "true"))
}

#[derive(Default)]
pub struct Ext {
    pub recs: Vec<Record<'static>>,
    pub universe: Option<Arc<nanorust_export::Universe<'static>>>,
    pub impls_by_self: FastMap<u128, Vec<(u16, u32)>>,
    pub monos_by_def: FastMap<u128, Vec<(u16, u32)>>,
    pub lang: Arc<FastMap<String, u128>>,

    pub def_of_hash: FastMap<u128, u32>,
    pub def_src: FastMap<u32, (u16, u32)>,
    pub ty_memo: FastMap<(u16, u32), Ty>,
    pub adt_loaded: FastMap<u32, bool>,
    pub drop_memo: IndexVec<Ty, u8>,
    pub prelude: Arc<FastMap<(u32, bool), u32>>,
    pub local_rec: Option<u16>,
    pub local_shards: Arc<FastSet<u16>>,
    pub dyn_hashes: Vec<u128>,
    pub dyn_preds: Vec<Vec<DynPred>>,
    pub dyn_index: FastMap<u128, u32>,
    pub krates: Arc<FastSet<String>>,
    pub scope_traits: FastMap<u32, Rc<[u32]>>,
    pub blanket_cache: FastMap<u128, Rc<[(u16, u32)]>>,
    pub inherent: FastMap<u128, Rc<[(u16, u32)]>>,
    pub mono_index: FastMap<u128, FastMap<Ty, (u16, u32)>>,
    pub mono_recs: Arc<Vec<u16>>,
    pub layout_recs: Arc<Vec<u16>>,
    pub local_root_def: Option<u32>,
    pub local_mod_children: Option<Arc<FastMap<(u32, String), u32>>>,
    pub upstream_shard_dirs: Arc<Vec<std::path::PathBuf>>,
    pub upstream_next_dir: usize,
    cache_recs_len: usize,
    cache_local_impls: usize,
    impls_by_self_built: bool,
    pub(crate) impls_by_self_pool: Arc<[(u64, u16, u32)]>,
    pub(crate) impls_by_self_ranges: Arc<FastMap<u128, (u32, u32)>>,
    trait_item_cache: FastMap<(u32, u32), Option<(u32, bool)>>,
    trait_cand_cache: FastMap<TraitCandKey, Rc<[TraitCandidate]>>,
    ext_methods_cache: FastMap<(u128, u32, bool), Rc<[ExtMethodEntry]>>,
    deref_cache: FastMap<Ty, Option<(Ty, bool)>>,
    assoc_cache: FastMap<(u128, Ty, u32), Option<Ty>>,
    impl_rows_cache: FastMap<(u128, u128), Rc<[ImplRowEntry]>>,
    path_def_cache: FastMap<Box<str>, Option<u32>>,
    trait_method_cache: FastMap<(u32, u32), Option<u32>>,
    impl_self_args_cache: FastMap<(u16, u32), Option<Rc<ImplSelfArgs>>>,
    impl_preds_cache: FastMap<(u16, u32), Option<Rc<ImplTraitPreds>>>,
    def_projs_cache: FastMap<u32, Rc<[DefProjection]>>,
    pub(crate) implemented_cache: FastMap<(u32, Ty), bool>,
    prelude_sym_cache: FastMap<(u32, bool), Option<u32>>,
    pub(crate) lookup_cache: FastMap<(u32, u32, bool), Option<u32>>,
    pub(crate) lookup_stack: Vec<(u32, u32, bool)>,
    pub(crate) lookup_cache_gen: (usize, usize, usize),
    pub(crate) marker_hashes: [u128; 7],
    pub(crate) marker_hashes_len: usize,
    pub(crate) layout_miss: FastSet<Ty>,
    pub(crate) mono_miss: FastSet<(u32, Ty)>,
    pub(crate) mono_index_recs_len: usize,
    pub(crate) mono_by_def_sorted: Arc<[(u64, u16, u32)]>,
    pub(crate) layout_index_recs_len: usize,
    pub(crate) layout_by_key_sorted: Arc<[(u64, u16, u32)]>,
    pub(crate) scope_trait_methods: FastMap<u32, ScopeTraitMethods>,
    pub(crate) trait_self_methods: FastMap<u32, Rc<[(u32, u32)]>>,
    pub(crate) local_trait_methods_built: bool,
    pub(crate) local_trait_methods: FastMap<u32, Vec<(u32, u32)>>,
    pub(crate) param_kinds_pool: Vec<u8>,
    pub(crate) param_kinds_ranges: FastMap<u32, (u32, u16)>,
    resolve_trait_call_cache: FastMap<TraitCallKey, TraitCallResult>,
    pub(crate) nrx_meta_indexed_recs: usize,
    pub(crate) nrx_meta_by_def: Arc<FastMap<(u16, u32, u8), u32>>,
    nrx_rec_path_to_def: FastMap<u16, FastMap<Box<str>, u32>>,
    ext_const_miss: FastSet<u32>,
    pub(crate) ext_opaque_loaded: FastSet<u32>,
    pub(crate) ext_bounds_loaded: FastSet<u32>,
    pub(crate) ext_closure_by_sym: FastMap<Box<str>, u32>,
    lang_def_fast: [u32; 20],
    lang_def_fast_init: bool,
}

impl Ext {
    pub(crate) fn clear_nrx_meta_cache(&mut self) {
        self.nrx_meta_indexed_recs = 0;
        Arc::make_mut(&mut self.nrx_meta_by_def).clear();
        self.nrx_rec_path_to_def.clear();
        self.ext_const_miss.clear();
        self.ext_opaque_loaded.clear();
        self.ext_bounds_loaded.clear();
        self.ext_closure_by_sym.clear();
    }
}

type TraitCallKey = (u32, [Ty; 4], u8);
type TraitCallResult = Option<(u32, Rc<Vec<Ty>>)>;

pub type ExtImplMethod = (String, u32, bool, Option<(String, u32, u32)>);

#[derive(Clone)]
pub struct ExtImplInfo {
    pub impl_def: u32,
    pub self_ty: Ty,
    pub trait_def: Option<u32>,
    pub trait_args: Vec<Ty>,
    pub methods: Vec<ExtImplMethod>,
    pub consts: Vec<(String, u32)>,
}

#[derive(Clone, Debug)]
pub struct TraitCandidate {
    pub impl_rec: (u16, u32),
    pub impl_def: u32,
    pub trait_def: u32,
    pub method: u32,
    pub self_ty: Ty,
    pub trait_args: Vec<Ty>,
    pub from_trait: bool,
}

pub const PRELUDE_TYPES: &[(&str, &str)] = &[
    ("Option", "core::option::Option"),
    ("Result", "core::result::Result"),
    ("Vec", "alloc::vec::Vec"),
    ("String", "alloc::string::String"),
    ("Box", "alloc::boxed::Box"),
    ("From", "core::convert::From"),
    ("Into", "core::convert::Into"),
    ("TryFrom", "core::convert::TryFrom"),
    ("TryInto", "core::convert::TryInto"),
    ("AsRef", "core::convert::AsRef"),
    ("AsMut", "core::convert::AsMut"),
    ("Clone", "core::clone::Clone"),
    ("Copy", "core::marker::Copy"),
    ("Send", "core::marker::Send"),
    ("Sync", "core::marker::Sync"),
    ("Sized", "core::marker::Sized"),
    ("Unpin", "core::marker::Unpin"),
    ("Default", "core::default::Default"),
    ("PartialEq", "core::cmp::PartialEq"),
    ("Eq", "core::cmp::Eq"),
    ("PartialOrd", "core::cmp::PartialOrd"),
    ("Ord", "core::cmp::Ord"),
    ("Drop", "core::ops::Drop"),
    ("AsyncFn", "core::ops::AsyncFn"),
    ("AsyncFnMut", "core::ops::AsyncFnMut"),
    ("AsyncFnOnce", "core::ops::AsyncFnOnce"),
    ("Fn", "core::ops::Fn"),
    ("FnMut", "core::ops::FnMut"),
    ("FnOnce", "core::ops::FnOnce"),
    ("Future", "core::future::future::Future"),
    ("IntoFuture", "core::future::into_future::IntoFuture"),
    ("Iterator", "core::iter::Iterator"),
    ("IntoIterator", "core::iter::IntoIterator"),
    ("Extend", "core::iter::Extend"),
    ("FromIterator", "core::iter::FromIterator"),
    ("DoubleEndedIterator", "core::iter::DoubleEndedIterator"),
    ("ExactSizeIterator", "core::iter::ExactSizeIterator"),
    ("ToOwned", "alloc::borrow::ToOwned"),
    ("ToString", "alloc::string::ToString"),
];

pub const PRELUDE_VALUES: &[(&str, &str)] = &[
    ("Some", "core::option::Option::Some"),
    ("None", "core::option::Option::None"),
    ("Ok", "core::result::Result::Ok"),
    ("Err", "core::result::Result::Err"),
    ("drop", "core::mem::drop"),
    ("size_of", "core::mem::size_of"),
    ("size_of_val", "core::mem::size_of_val"),
    ("align_of", "core::mem::align_of"),
    ("align_of_val", "core::mem::align_of_val"),
];

fn map_kind(kind: u8) -> Option<DefKind> {
    use schema::DefKind as D;
    let kinds = [
        D::Other,
        D::Mod,
        D::Struct,
        D::Union,
        D::Enum,
        D::Variant,
        D::Trait,
        D::TyAlias,
        D::ForeignTy,
        D::TraitAlias,
        D::AssocTy,
        D::TyParam,
        D::Fn,
        D::Const,
        D::ConstParam,
        D::Static,
        D::Ctor,
        D::AssocFn,
        D::AssocConst,
        D::Macro,
        D::ExternCrate,
        D::Use,
        D::ForeignMod,
        D::AnonConst,
        D::InlineConst,
        D::OpaqueTy,
        D::Field,
        D::LifetimeParam,
        D::GlobalAsm,
        D::Impl,
    ];
    let kind = *kinds.get(kind as usize).unwrap_or(&D::Other);
    Some(match kind {
        D::Mod => DefKind::Mod,
        D::Struct => DefKind::Struct,
        D::Union => DefKind::Union,
        D::Enum => DefKind::Enum,
        D::Variant => DefKind::Variant,
        D::Trait => DefKind::Trait,
        D::TyAlias => DefKind::TyAlias,
        D::AssocTy => DefKind::AssocTy,
        D::Fn => DefKind::Fn,
        D::Const => DefKind::Const,
        D::Static => DefKind::Static,
        D::AssocFn => DefKind::AssocFn,
        D::AssocConst => DefKind::AssocConst,
        D::Impl => DefKind::Impl,
        D::OpaqueTy => DefKind::Opaque,
        _ => DefKind::Foreign,
    })
}

pub fn int_kind(code: u32, signed: bool) -> Option<K> {
    Some(match (code, signed) {
        (schema::INT_ISIZE, true) => K::Isize,
        (schema::INT_I8, true) => K::I8,
        (schema::INT_I16, true) => K::I16,
        (schema::INT_I32, true) => K::I32,
        (schema::INT_I64, true) => K::I64,
        (schema::INT_I128, true) => K::I128,
        (schema::INT_ISIZE, false) => K::Usize,
        (schema::INT_I8, false) => K::U8,
        (schema::INT_I16, false) => K::U16,
        (schema::INT_I32, false) => K::U32,
        (schema::INT_I64, false) => K::U64,
        (schema::INT_I128, false) => K::U128,
        _ => return None,
    })
}

const FP_SEED: u64 = 0xcbf2_9ce4_8422_2325;
const FP_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
fn fp_mix(h: u64, v: u64) -> u64 {
    (h ^ v).wrapping_mul(FP_PRIME)
}

#[inline]
fn fp_mix128(h: u64, v: u128) -> u64 {
    fp_mix(fp_mix(h, v as u64), (v >> 64) as u64)
}

fn rec_args_fp(rec: &Record<'_>, list: u32, depth: u32) -> Option<u64> {
    let mut h = fp_mix(fp_mix(FP_SEED, 9), rec.list_len(list) as u64);
    for item in rec.list(list) {
        let (tag, id) = untag(item);
        let elem = match tag {
            TAG_TY => rec_ty_fp(rec, id, depth + 1)?,
            TAG_REGION => fp_mix(FP_SEED, 8),
            TAG_CONST => {
                if rec.u8(S::ConstKind, id as usize) == schema::Const::Leaf as u8 {
                    let val = u32::try_from(rec.u128(S::ConstValue, id as usize)).ok()?;
                    fp_mix(fp_mix(FP_SEED, 25), val as u64)
                } else if rec.u8(S::ConstKind, id as usize) == schema::Const::Param as u8 {
                    fp_mix(fp_mix(FP_SEED, 19), rec.u32(S::ConstA, id as usize) as u64)
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        h = fp_mix(h, elem);
    }
    Some(h)
}

fn rec_ty_fp(rec: &Record<'_>, id: u32, depth: u32) -> Option<u64> {
    if depth > 64 {
        return None;
    }
    let [a, b, _] = rec.ty_ops(id);
    let list = rec.ty_list(id);
    Some(match rec.ty_kind(id) {
        schema::Ty::Bool => fp_mix(FP_SEED, 1),
        schema::Ty::Char => fp_mix(FP_SEED, 2),
        schema::Ty::Int => fp_mix(fp_mix(FP_SEED, 3), int_code(int_kind(a, true)?) as u64),
        schema::Ty::Uint => fp_mix(fp_mix(FP_SEED, 4), int_code(int_kind(a, false)?) as u64),
        schema::Ty::Float => match a {
            schema::FLOAT_F32 => fp_mix(fp_mix(FP_SEED, 5), 1),
            schema::FLOAT_F64 => fp_mix(fp_mix(FP_SEED, 5), 2),
            _ => return None,
        },
        schema::Ty::Str => fp_mix(FP_SEED, 6),
        schema::Ty::Never => fp_mix(FP_SEED, 7),
        schema::Ty::Tuple => rec_args_fp(rec, list, depth)?,
        schema::Ty::Ref => fp_mix(fp_mix(FP_SEED, if b != 0 { 11 } else { 10 }), rec_ty_fp(rec, a, depth + 1)?),
        schema::Ty::RawPtr => fp_mix(fp_mix(FP_SEED, if b != 0 { 13 } else { 12 }), rec_ty_fp(rec, a, depth + 1)?),
        schema::Ty::Slice => fp_mix(fp_mix(FP_SEED, 14), rec_ty_fp(rec, a, depth + 1)?),
        schema::Ty::Pat => rec_ty_fp(rec, a, depth + 1)?,
        schema::Ty::Array => {
            if rec.u8(S::ConstKind, b as usize) != schema::Const::Leaf as u8 {
                return None;
            }
            let len = u32::try_from(rec.u128(S::ConstValue, b as usize)).ok()?;
            fp_mix(fp_mix(fp_mix(FP_SEED, 15), len as u64), rec_ty_fp(rec, a, depth + 1)?)
        }
        schema::Ty::Adt => {
            if a == NONE {
                return None;
            }
            let def_hash = rec.def_hash(a);
            let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 16), def_hash), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        schema::Ty::FnDef => {
            if a == NONE {
                return None;
            }
            let def_hash = rec.def_hash(a);
            let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 17), def_hash), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        schema::Ty::FnPtr => {
            let mut h = fp_mix(fp_mix(FP_SEED, 18), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        schema::Ty::Param => fp_mix(fp_mix(FP_SEED, 19), a as u64),
        schema::Ty::Dynamic => fp_mix(FP_SEED, 20),
        schema::Ty::Alias if a == schema::ALIAS_PROJECTION => {
            if b == NONE {
                return None;
            }
            let def_hash = rec.def_hash(b);
            let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 21), def_hash), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        schema::Ty::Alias if a == schema::ALIAS_OPAQUE => {
            if b == NONE {
                return None;
            }
            let def_hash = rec.def_hash(b);
            let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 16), def_hash), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        schema::Ty::Closure | schema::Ty::Coroutine | schema::Ty::CoroutineWitness => {
            if a == NONE {
                return None;
            }
            let def_hash = rec.def_hash(a);
            let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 16), def_hash), rec.list_len(list) as u64);
            for item in rec.list(list) {
                let (tag, tid) = untag(item);
                let elem = match tag {
                    TAG_TY => rec_ty_fp(rec, tid, depth + 1)?,
                    TAG_REGION => fp_mix(FP_SEED, 8),
                    _ => return None,
                };
                h = fp_mix(h, elem);
            }
            h
        }
        _ => return None,
    })
}

fn int_code(kind: K) -> u128 {
    match kind {
        K::Isize | K::Usize => 0,
        K::I8 | K::U8 => 1,
        K::I16 | K::U16 => 2,
        K::I32 | K::U32 => 3,
        K::I64 | K::U64 => 4,
        _ => 5,
    }
}

impl World {
    pub fn load_records(&mut self, records: Vec<&'static [u8]>, local: Option<usize>) -> Result<(), String> {
        let universe = nanorust_export::Universe::open(&records).map_err(|error| format!("{error:?}"))?;
        for (index, rec) in universe.records.iter().enumerate() {
            let id = self.ext.recs.len() as u16;
            if Some(index) == local {
                self.ext.local_rec = Some(id);
            } else {
                Arc::make_mut(&mut self.ext.krates).insert(rec.krate().to_string());
            }
            if rec.rows(S::MonoDef) > 0 {
                Arc::make_mut(&mut self.ext.mono_recs).push(id);
            }
            for row in 0..rec.rows(S::LangName) {
                let name = rec.str(rec.u32(S::LangName, row)).to_string();
                let def = rec.u32(S::LangDef, row);
                Arc::make_mut(&mut self.ext.lang).entry(name).or_insert(rec.def_hash(def));
            }
            self.ext.recs.push(*rec);
        }
        self.ext.universe = Some(Arc::new(universe));
        self.refresh_marker_hashes();
        Ok(())
    }

    pub(crate) fn refresh_marker_hashes(&mut self) {
        if !self.ext.lang.contains_key("send")
            && let Some(h) = self.trait_hash_of("core::marker::Send")
        {
            Arc::make_mut(&mut self.ext.lang).insert("send".to_string(), h);
        }
        let mut out = [0u128; 7];
        let mut len = 0usize;
        for name in ["sized", "meta_sized", "pointee_sized", "send", "sync", "unpin", "freeze"] {
            if let Some(&h) = self.ext.lang.get(name) {
                out[len] = h;
                len += 1;
            }
        }
        self.ext.marker_hashes = out;
        self.ext.marker_hashes_len = len;
    }

    pub fn locate(&self, hash: u128) -> Option<(u16, u32)> {
        let universe = self.ext.universe.as_ref()?;
        let found = universe.find(hash)?;
        if self.ext.recs[found.record as usize].def_flags(found.def) & schema::DEF_FOREIGN != 0 {
            return None;
        }
        Some((found.record as u16, found.def))
    }

    pub fn inherent_rows(&mut self, simple: u128) -> Rc<[(u16, u32)]> {
        if let Some(found) = self.ext.inherent.get(&simple) {
            return Rc::clone(found);
        }
        let mut out = Vec::new();
        for (id, rec) in self.ext.recs.iter().enumerate() {
            for order in rec.inherent_impls(simple) {
                let row = rec.u32(S::ImplOrder, order);
                if rec.def_flags(rec.u32(S::ImplDef, row as usize)) & schema::DEF_FOREIGN == 0 {
                    out.push((id as u16, row));
                }
            }
        }
        let rc: Rc<[(u16, u32)]> = Rc::from(out);
        self.ext.inherent.insert(simple, Rc::clone(&rc));
        rc
    }

    #[inline]
    pub(crate) fn sync_ext_caches(&mut self) {
        let recs_len = self.ext.recs.len();
        if self.ext.cache_recs_len != recs_len {
            self.ext.cache_recs_len = recs_len;
            self.ext.impls_by_self_built = false;
            self.ext.impls_by_self_pool = Arc::from([]);
            self.ext.impls_by_self_ranges = Arc::new(FastMap::default());
            self.ext.trait_item_cache.clear();
            self.ext.trait_cand_cache.clear();
            self.ext.ext_methods_cache.clear();
            self.ext.deref_cache.clear();
            self.ext.assoc_cache.clear();
            self.ext.impl_rows_cache.clear();
            self.ext.path_def_cache.clear();
            self.ext.trait_method_cache.clear();
            self.ext.impl_self_args_cache.clear();
            self.ext.impl_preds_cache.clear();
            self.ext.def_projs_cache.clear();
            self.ext.implemented_cache.clear();
            self.ext.prelude_sym_cache.clear();
            self.ext.lookup_cache.clear();
            self.ext.layout_miss.clear();
            self.ext.mono_miss.clear();
            self.ext.param_kinds_pool.clear();
            self.ext.param_kinds_ranges.clear();
            self.ext.resolve_trait_call_cache.clear();
            self.ext.lang_def_fast_init = false;
            self.refresh_marker_hashes();
        }
        let local_impls = self.impl_self.len();
        if self.ext.cache_local_impls != local_impls {
            self.ext.cache_local_impls = local_impls;
            self.ext.resolve_trait_call_cache.clear();
            self.ext.deref_cache.clear();
            self.ext.assoc_cache.clear();
            self.ext.implemented_cache.clear();
        }
    }

    pub fn ty_all_hashed(&self, ty: Ty) -> bool {
        match self.tys.kind(ty) {
            K::Adt | K::Closure | K::FnDef => {
                if !self.def_hash.contains_key(&self.tys.a(ty)) {
                    return false;
                }
                for &arg in self.tys.args_of(ty) {
                    if !self.ty_all_hashed(arg) {
                        return false;
                    }
                }
                true
            }
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice => self.ty_all_hashed(self.tys.inner(ty)),
            K::Tuple | K::FnPtr | K::Alias => self.tys.args_of(ty).iter().all(|&arg| self.ty_all_hashed(arg)),
            _ => true,
        }
    }

    pub(crate) fn build_layout_index_data(recs: &[Record<'static>], layout_recs: &[u16]) -> Vec<(u64, u16, u32)> {
        let mut total = 0usize;
        for &rec_id in layout_recs {
            total += recs[rec_id as usize].rows(S::LayTy);
        }
        let mut sorted = Vec::with_capacity(total);
        for &rec_id in layout_recs {
            let rec = recs[rec_id as usize];
            let n = rec.rows(S::LayTy);
            for row in 0..n {
                let ty_id = rec.u32(S::LayTy, row);
                if ty_id == NONE {
                    continue;
                }
                if let Some(key) = rec_ty_fp(&rec, ty_id, 0) {
                    sorted.push((key, rec_id, row as u32));
                }
            }
        }
        sorted.sort_unstable();
        sorted
    }

    pub(crate) fn install_layout_index(&mut self, sorted: Vec<(u64, u16, u32)>, len: usize) {
        self.install_layout_index_arc(Arc::from(sorted), len);
    }

    pub(crate) fn install_layout_index_arc(&mut self, sorted: Arc<[(u64, u16, u32)]>, len: usize) {
        self.ext.layout_miss.clear();
        self.ext.layout_by_key_sorted = sorted;
        self.ext.layout_index_recs_len = len;
    }

    pub(crate) fn ensure_layout_index(&mut self) {
        let len = self.ext.layout_recs.len();
        if self.ext.layout_index_recs_len == len && (len == 0 || !self.ext.layout_by_key_sorted.is_empty()) {
            return;
        }
        let sorted = Self::build_layout_index_data(&self.ext.recs, &self.ext.layout_recs);
        self.install_layout_index(sorted, len);
    }

    pub(crate) fn ty_fp(&self, ty: Ty) -> Option<u64> {
        self.ty_fp_rec(ty, 0)
    }

    fn ty_fp_rec(&self, ty: Ty, depth: u32) -> Option<u64> {
        if depth > 64 {
            return None;
        }
        Some(match self.tys.kind(ty) {
            K::Bool => fp_mix(FP_SEED, 1),
            K::Char => fp_mix(FP_SEED, 2),
            k if k.is_signed() => fp_mix(fp_mix(FP_SEED, 3), int_code(k) as u64),
            k if k.is_int() => fp_mix(fp_mix(FP_SEED, 4), int_code(k) as u64),
            K::F32 => fp_mix(fp_mix(FP_SEED, 5), 1),
            K::F64 => fp_mix(fp_mix(FP_SEED, 5), 2),
            K::Str => fp_mix(FP_SEED, 6),
            K::Never => fp_mix(FP_SEED, 7),
            K::Region => fp_mix(FP_SEED, 8),
            K::Tuple => {
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix(FP_SEED, 9), args.len() as u64);
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            K::Ref => fp_mix(fp_mix(FP_SEED, 10), self.ty_fp_rec(self.tys.inner(ty), depth + 1)?),
            K::RefMut => fp_mix(fp_mix(FP_SEED, 11), self.ty_fp_rec(self.tys.inner(ty), depth + 1)?),
            K::Ptr => fp_mix(fp_mix(FP_SEED, 12), self.ty_fp_rec(self.tys.inner(ty), depth + 1)?),
            K::PtrMut => fp_mix(fp_mix(FP_SEED, 13), self.ty_fp_rec(self.tys.inner(ty), depth + 1)?),
            K::Slice => fp_mix(fp_mix(FP_SEED, 14), self.ty_fp_rec(self.tys.inner(ty), depth + 1)?),
            K::Array => fp_mix(
                fp_mix(fp_mix(FP_SEED, 15), self.tys.b(ty) as u64),
                self.ty_fp_rec(self.tys.inner(ty), depth + 1)?,
            ),
            K::Adt => {
                let def_hash = *self.def_hash.get(&self.tys.a(ty))?;
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 16), def_hash), args.len() as u64);
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            K::FnDef => {
                let def_hash = *self.def_hash.get(&self.tys.a(ty))?;
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 17), def_hash), args.len() as u64);
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            K::FnPtr => {
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix(FP_SEED, 18), args.len() as u64);
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            K::Param => fp_mix(fp_mix(FP_SEED, 19), self.tys.a(ty) as u64),
            K::ConstInt => fp_mix128(fp_mix(FP_SEED, 25), self.tys.const_int_val(ty)),
            K::ConstExpr => {
                let op = self.tys.a(ty);
                let b = self.tys.b(ty);
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix(fp_mix(FP_SEED, 26), op as u64), args.len() as u64);
                if op == crate::ty::CONST_OP_ASSOC {
                    let def_hash = *self.def_hash.get(&b)?;
                    h = fp_mix128(h, def_hash);
                } else {
                    h = fp_mix(h, b as u64);
                }
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            K::Dyn => fp_mix(FP_SEED, 20),
            K::Alias => {
                let def_hash = *self.def_hash.get(&self.tys.a(ty))?;
                let args = self.tys.args_of(ty);
                let mut h = fp_mix(fp_mix128(fp_mix(FP_SEED, 21), def_hash), args.len() as u64);
                for &arg in args {
                    h = fp_mix(h, self.ty_fp_rec(arg, depth + 1)?);
                }
                h
            }
            _ => return None,
        })
    }

    fn is_sysroot_krate(k: &str) -> bool {
        matches!(
            k,
            "core"
                | "alloc"
                | "std"
                | "proc_macro"
                | "test"
                | "addr2line"
                | "gimli"
                | "object"
                | "rustc_demangle"
                | "miniz_oxide"
                | "hashbrown"
                | "panic_unwind"
                | "unwind"
        )
    }

    fn mono_symbol_allowed(sym: &str, rec_krate: &str, loaded_crates: &BTreeSet<&str>, has_local: bool) -> bool {
        if sym.starts_with("__nr_m:") {
            return false;
        }
        let Some(inst) = crate::patch::v0_instantiating_crate(sym) else {
            return true;
        };
        if !has_local && Self::is_sysroot_krate(rec_krate) && !Self::is_sysroot_krate(inst) {
            return false;
        }
        Self::is_sysroot_krate(inst) || loaded_crates.contains(inst)
    }

    pub(crate) fn build_mono_index_data(
        recs: &[Record<'static>],
        mono_recs: &[u16],
        local: Option<u16>,
        local_shards: &FastSet<u16>,
    ) -> Vec<(u64, u16, u32)> {
        let has_local = local.is_some();
        let loaded_crates: BTreeSet<&str> = recs.iter().map(|r| r.krate()).collect();
        let mut order: Vec<u16> = mono_recs.to_vec();
        order.sort_by_key(|rec_id| Some(*rec_id) != local && !local_shards.contains(rec_id));
        let mut total = 0usize;
        for &rec_id in &order {
            total += recs[rec_id as usize].rows(S::MonoDef);
        }
        let mut sorted = Vec::with_capacity(total);
        for &rec_id in &order {
            let rec = recs[rec_id as usize];
            let rec_krate = rec.krate();
            let n = rec.rows(S::MonoDef);
            for row in 0..n {
                let kind = rec.u8(S::MonoKind, row);
                let drop_glue = kind == schema::MONO_SHIM && rec.u8(S::MonoShim, row) == 11;
                if kind != schema::MONO_ITEM && !drop_glue {
                    continue;
                }
                let sym = rec.str(rec.u32(S::MonoSymbol, row));
                if !Self::mono_symbol_allowed(sym, rec_krate, &loaded_crates, has_local) {
                    continue;
                }
                let def_row = rec.u32(S::MonoDef, row);
                if def_row == NONE {
                    continue;
                }
                let hash = rec.def_hash(def_row);
                let list_id = rec.u32(S::MonoList, row);
                if let Some(args_fp) = rec_args_fp(&rec, list_id, 0) {
                    let key = fp_mix(fp_mix128(FP_SEED, hash), args_fp);
                    sorted.push((key, rec_id, row as u32));
                }
            }
        }
        sorted.sort_by_key(|e| e.0);
        sorted
    }

    pub(crate) fn install_mono_index(&mut self, sorted: Vec<(u64, u16, u32)>, len: usize) {
        self.install_mono_index_arc(Arc::from(sorted), len);
    }

    pub(crate) fn install_mono_index_arc(&mut self, sorted: Arc<[(u64, u16, u32)]>, len: usize) {
        self.ext.mono_miss.clear();
        self.ext.mono_by_def_sorted = sorted;
        self.ext.mono_index_recs_len = len;
    }

    fn ensure_mono_index(&mut self) {
        let len = self.ext.mono_recs.len();
        if self.ext.mono_index_recs_len == len && (len == 0 || !self.ext.mono_by_def_sorted.is_empty()) {
            return;
        }
        let sorted = Self::build_mono_index_data(&self.ext.recs, &self.ext.mono_recs, self.ext.local_rec, &self.ext.local_shards);
        self.install_mono_index(sorted, len);
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn build_impls_by_self_data(recs: &[Record<'static>]) -> (Vec<(u64, u16, u32)>, FastMap<u128, (u32, u32)>) {
        let mut ranges: FastMap<u128, (u32, u32)> = FastMap::default();
        let mut total = 0usize;
        for rec in recs {
            let n = rec.rows(S::ImplDef);
            for row in 0..n {
                if rec.u32(S::ImplTrait, row) == NONE {
                    continue;
                }
                if rec.def_flags(rec.u32(S::ImplDef, row)) & schema::DEF_FOREIGN != 0 {
                    continue;
                }
                let simple = rec.u128(S::ImplSimple, row);
                if simple == 0 {
                    continue;
                }
                ranges.entry(simple).or_insert((0, 0)).1 += 1;
                total += 1;
            }
        }
        let mut pool = vec![(0u64, 0u16, 0u32); total];
        let mut cursor = 0u32;
        for range in ranges.values_mut() {
            let count = range.1;
            *range = (cursor, cursor);
            cursor += count;
        }
        for (id, rec) in recs.iter().enumerate() {
            let n = rec.rows(S::ImplDef);
            for row in 0..n {
                let trait_row = rec.u32(S::ImplTrait, row);
                if trait_row == NONE {
                    continue;
                }
                if rec.def_flags(rec.u32(S::ImplDef, row)) & schema::DEF_FOREIGN != 0 {
                    continue;
                }
                let simple = rec.u128(S::ImplSimple, row);
                if simple == 0 {
                    continue;
                }
                if let Some(range) = ranges.get_mut(&simple) {
                    let trait_lo = rec.def_hash(trait_row) as u64;
                    pool[range.1 as usize] = (trait_lo, id as u16, row as u32);
                    range.1 += 1;
                }
            }
        }
        for &(start, end) in ranges.values() {
            let s = start as usize;
            let e = end as usize;
            if e - s > 1 {
                pool[s..e].sort_unstable_by_key(|x| x.0);
            }
        }
        (pool, ranges)
    }

    pub(crate) fn install_impls_by_self_index_arc(&mut self, pool: Arc<[(u64, u16, u32)]>, ranges: Arc<FastMap<u128, (u32, u32)>>) {
        self.sync_ext_caches();
        self.ext.impls_by_self_pool = pool;
        self.ext.impls_by_self_ranges = ranges;
        self.ext.impls_by_self_built = true;
    }

    fn ensure_impls_by_self_index(&mut self) {
        self.sync_ext_caches();
        if self.ext.impls_by_self_built {
            return;
        }
        let (pool, ranges) = Self::build_impls_by_self_data(&self.ext.recs);
        self.ext.impls_by_self_pool = Arc::from(pool);
        self.ext.impls_by_self_ranges = Arc::new(ranges);
        self.ext.impls_by_self_built = true;
    }

    #[allow(clippy::type_complexity)]
    pub fn trait_impl_rows_by_self_slice(&mut self, simple: u128) -> (Arc<[(u64, u16, u32)]>, usize, usize) {
        self.ensure_impls_by_self_index();
        if let Some(&(start, end)) = self.ext.impls_by_self_ranges.get(&simple) {
            (Arc::clone(&self.ext.impls_by_self_pool), start as usize, end as usize)
        } else {
            (Arc::from([]), 0, 0)
        }
    }

    pub fn has_trait_impl(&self, trait_hash: u128, simple: u128) -> bool {
        if simple != 0 && self.ext.impls_by_self_built {
            if let Some(&(start, end)) = self.ext.impls_by_self_ranges.get(&simple) {
                let slice = &self.ext.impls_by_self_pool[start as usize..end as usize];
                let trait_lo = trait_hash as u64;
                let mut i = if slice.len() > 8 {
                    slice.partition_point(|e| e.0 < trait_lo)
                } else {
                    0
                };
                while i < slice.len() {
                    let (th, rec_id, row) = slice[i];
                    i += 1;
                    if th != trait_lo {
                        if th > trait_lo {
                            break;
                        }
                        continue;
                    }
                    let rec = self.ext.recs[rec_id as usize];
                    let trait_row = rec.u32(S::ImplTrait, row as usize);
                    if trait_row != NONE && rec.def_hash(trait_row) == trait_hash {
                        return true;
                    }
                }
            }
            return false;
        }
        self.ext.recs.iter().any(|rec| {
            rec.trait_impls(trait_hash)
                .any(|order| rec.u128(S::ImplSimple, rec.u32(S::ImplOrder, order) as usize) == simple)
        })
    }

    pub fn ext_module_traits(&mut self, module_def: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let Some(&(rec_id, row)) = self.ext.def_src.get(&module_def) else {
            return out;
        };
        let Some(universe) = self.ext.universe.as_ref().map(Arc::clone) else {
            return out;
        };
        let home = universe.home(nanorust_export::Def {
            record: rec_id as u32,
            def: row,
        });
        let rec = &universe.records[home.record as usize];
        let mut hashes: Vec<u128> = Vec::new();
        for crow in rec.children(home.def) {
            if rec.u8(S::ChildFlags, crow) & schema::CHILD_NS_TYPE == 0 {
                continue;
            }
            let res = rec.u32(S::ChildRes, crow);
            if res == NONE {
                continue;
            }
            let target = universe.home(nanorust_export::Def {
                record: home.record,
                def: res,
            });
            let trec = &universe.records[target.record as usize];
            if map_kind(trec.def_kind(target.def)) == Some(DefKind::Trait) {
                hashes.push(trec.def_hash(target.def));
            }
        }
        for hash in hashes {
            if let Some(def) = self.def_for_hash(hash) {
                out.push(def);
            }
        }
        out
    }

    pub fn ext_crate_source_root(&self, rec_id: u16) -> Option<std::path::PathBuf> {
        let rec = self.ext.recs.get(rec_id as usize)?;
        let krate = rec.krate();
        if matches!(
            krate,
            "core"
                | "alloc"
                | "std"
                | "proc_macro"
                | "test"
                | "panic_unwind"
                | "panic_abort"
                | "unwind"
                | "compiler_builtins"
                | "rustc_std_workspace_core"
                | "rustc_std_workspace_alloc"
                | "rustc_std_workspace_std"
        ) {
            return None;
        }
        if matches!(
            krate,
            "libc"
                | "hashbrown"
                | "std_detect"
                | "object"
                | "gimli"
                | "addr2line"
                | "adler2"
                | "miniz_oxide"
                | "memchr"
                | "rustc_demangle"
                | "cfg_if"
        ) && rec.meta(schema::META_CFG_LIST).is_none()
        {
            return None;
        }
        if rec.rows(S::DefSpanFile) == 0 {
            return None;
        }
        let mut best_lib: Option<(usize, std::path::PathBuf)> = None;
        let mut first_existing: Option<std::path::PathBuf> = None;
        let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for row in 0..rec.defs() {
            let Some((file, _, _)) = rec.def_span(row as u32) else {
                continue;
            };
            if file.is_empty() || file.starts_with('<') || file.starts_with("/rustc/") || !seen.insert(file.to_string()) {
                continue;
            }
            let p = std::path::PathBuf::from(file);
            if !p.is_file() {
                continue;
            }
            if p.file_name().and_then(|n| n.to_str()) == Some("lib.rs") {
                let flen = file.len();
                if best_lib.as_ref().is_none_or(|(bl, _)| flen < *bl) {
                    best_lib = Some((flen, p.clone()));
                }
            }
            if first_existing.is_none() {
                first_existing = Some(p);
            }
        }
        if let Some((_, b)) = best_lib {
            return Some(b);
        }
        if let Some(p) = first_existing {
            let mut cur = p.parent();
            while let Some(dir) = cur {
                let candidate = dir.join("lib.rs");
                if candidate.is_file() {
                    return Some(candidate);
                }
                let src_candidate = dir.join("src").join("lib.rs");
                if src_candidate.is_file() {
                    return Some(src_candidate);
                }
                cur = dir.parent();
            }
            return Some(p);
        }
        None
    }

    pub fn ext_param_syms(&mut self, def: u32) -> Vec<u32> {
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return Vec::new();
        };
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        let total = generics_count(&rec, generics) as usize;
        if total == 0 {
            return Vec::new();
        }
        let mut collected: Vec<(usize, Option<String>)> = Vec::with_capacity(total);
        fn gather(rec: &Record, g: u32, out: &mut Vec<(usize, Option<String>)>) {
            if g == NONE {
                return;
            }
            gather(rec, gen_effective_parent(rec, g), out);
            for at in rec.csr(S::GenParamStart, g as usize) {
                let idx = rec.u32(S::ParamIndex, at) as usize;
                let kind = rec.u8(S::ParamKind, at);
                if kind == schema::PARAM_LIFETIME {
                    out.push((idx, None));
                } else {
                    out.push((idx, Some(rec.str(rec.u32(S::ParamName, at)).to_string())));
                }
            }
        }
        gather(&rec, generics, &mut collected);
        let mut out = vec![NONE; total];
        for (idx, name_opt) in collected {
            if idx < out.len()
                && let Some(name) = name_opt
            {
                out[idx] = self.syms.intern(&name);
            }
        }
        if !self.def_param_kinds.contains_key(&def)
            && let Some(ks) = self.param_kinds(def)
            && ks.iter().any(|&k| k != schema::PARAM_TYPE)
        {
            Arc::make_mut(&mut self.def_param_kinds).insert(def, ks);
        }
        out
    }

    pub fn ext_rec_impls(&mut self, rec_id: u16) -> Vec<ExtImplInfo> {
        let mut out = Vec::new();
        let Some(&rec) = self.ext.recs.get(rec_id as usize) else {
            return out;
        };
        let rows = rec.rows(S::ImplDef);
        for row in 0..rows {
            let impl_row = rec.u32(S::ImplDef, row);
            if rec.def_flags(impl_row) & schema::DEF_FOREIGN != 0 {
                continue;
            }
            let Some(impl_def) = self.def_for_hash(rec.def_hash(impl_row)) else {
                continue;
            };
            let Some(self_ty) = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row)) else {
                continue;
            };
            let tr_row = rec.u32(S::ImplTrait, row);
            let trait_def = if tr_row == NONE {
                None
            } else {
                self.def_for_hash(rec.def_hash(tr_row))
            };
            let trait_args = if let Some(tdef) = trait_def {
                let list_id = rec.u32(S::ImplList, row);
                if list_id == NONE {
                    Vec::new()
                } else {
                    self.rec_args_for_def(rec_id, tdef, list_id)
                        .map(|a| a.into_iter().skip(1).collect())
                        .unwrap_or_default()
                }
            } else {
                Vec::new()
            };
            let mut methods = Vec::new();
            let mut consts = Vec::new();
            let assoc_list = rec.u32(S::ImplAssoc, row);
            if assoc_list != NONE {
                for item in rec.list(assoc_list) {
                    let item = item as usize;
                    let assoc_kind = rec.u8(S::AssocKind, item);
                    let name = rec.str(rec.u32(S::AssocName, item)).to_string();
                    let def_row = rec.u32(S::AssocDef, item);
                    if assoc_kind == schema::ASSOC_FN {
                        let has_self = rec.u8(S::AssocFlags, item) & schema::ASSOC_HAS_SELF != 0;
                        let span = rec.def_span(def_row).map(|(f, lo, hi)| (f.to_string(), lo, hi));
                        if let Some(fn_def) = self.def_for_hash(rec.def_hash(def_row)) {
                            methods.push((name, fn_def, has_self, span));
                        }
                    } else if assoc_kind == schema::ASSOC_CONST
                        && let Some(cdef) = self.def_for_hash(rec.def_hash(def_row))
                    {
                        consts.push((name, cdef));
                    }
                }
            }
            out.push(ExtImplInfo {
                impl_def,
                self_ty,
                trait_def,
                trait_args,
                methods,
                consts,
            });
        }
        out
    }

    pub fn ext_child(&mut self, module: u32, name: &str, types: bool) -> Option<u32> {
        let &(rec_id, row) = self.ext.def_src.get(&module)?;
        let namespace = if types { schema::CHILD_NS_TYPE } else { schema::CHILD_NS_VALUE };
        let universe = self.ext.universe.as_ref()?;
        let found = universe.child(
            nanorust_export::Def {
                record: rec_id as u32,
                def: row,
            },
            name,
            namespace,
        )?;
        self.def_for_found(found)
    }

    fn def_for_found(&mut self, found: nanorust_export::Def) -> Option<u32> {
        let rec = self.ext.recs[found.record as usize];
        let mut row = found.def;
        if rec.def_kind(row) == schema::DefKind::Ctor as u8 {
            row = rec.def_parent(row);
        }
        let hash = rec.def_hash(row);
        self.def_for_hash(hash)
    }

    pub fn ext_defs_same_path(&self, da: u32, db: u32) -> bool {
        if da == db {
            return true;
        }
        let a_ext = self.ext.def_src.contains_key(&da) || self.def_hash.contains_key(&da);
        let b_ext = self.ext.def_src.contains_key(&db) || self.def_hash.contains_key(&db);
        if !a_ext || !b_ext {
            return false;
        }
        if self.kind(da) != self.kind(db) || self.def_name[da as usize] != self.def_name[db as usize] {
            return false;
        }
        if self.ext_defs_same_span(da, db) {
            return true;
        }
        let pa = self.def_parent[da as usize];
        let pb = self.def_parent[db as usize];
        if pa == pb {
            return true;
        }
        if pa == NONE || pb == NONE {
            return false;
        }
        if self.def_parent[pa as usize] == NONE && self.def_parent[pb as usize] == NONE {
            return self.ext_crate_roots_same(pa, pb);
        }
        self.ext_defs_same_path(pa, pb)
    }

    fn ext_defs_same_span(&self, da: u32, db: u32) -> bool {
        if let (Some(&(ra, row_a)), Some(&(rb, row_b))) = (self.ext.def_src.get(&da), self.ext.def_src.get(&db))
            && (ra as usize) < self.ext.recs.len()
            && (rb as usize) < self.ext.recs.len()
            && let (Some(sa), Some(sb)) = (
                self.ext.recs[ra as usize].def_span(row_a),
                self.ext.recs[rb as usize].def_span(row_b),
            )
            && !sa.0.is_empty()
        {
            return sa == sb;
        }
        false
    }

    fn ext_root_crate_name(&self, root: u32) -> &str {
        let name = self.syms.str(self.def_name[root as usize]);
        if name != "crate" && !name.is_empty() {
            return name;
        }
        if let Some(&(rec_id, _)) = self.ext.def_src.get(&root)
            && (rec_id as usize) < self.ext.recs.len()
        {
            let k = self.ext.recs[rec_id as usize].krate();
            if !k.is_empty() {
                return k;
            }
        }
        name
    }

    fn ext_crate_roots_same(&self, a: u32, b: u32) -> bool {
        let ka = self.ext_root_crate_name(a);
        let kb = self.ext_root_crate_name(b);
        !ka.is_empty() && ka == kb
    }

    pub fn path_def(&mut self, path: &str) -> Option<u32> {
        self.sync_ext_caches();
        if let Some(&cached) = self.ext.path_def_cache.get(path) {
            return cached;
        }
        let found = self.ext.universe.as_ref().and_then(|u| u.resolve(path));
        let found = match found {
            Some(found) => Some(found),
            None => path.strip_prefix("std::").and_then(|rest| {
                let universe = self.ext.universe.as_ref()?;
                universe
                    .resolve(&format!("core::{rest}"))
                    .or_else(|| universe.resolve(&format!("alloc::{rest}")))
            }),
        };
        let res = found
            .and_then(|f| self.def_for_found(f))
            .or_else(|| {
                let (prefix, last) = path.rsplit_once("::")?;
                let parent = self.path_def(prefix)?;
                if self.kind(parent) == DefKind::Trait {
                    return self.trait_assoc_def(parent, last).or_else(|| self.trait_method(parent, last));
                }
                None
            })
            .or_else(|| {
                if self.def_kind.first() != Some(&DefKind::Crate) {
                    return None;
                }
                let segs: Vec<&str> = path.split("::").collect();
                if segs.len() < 2 {
                    return None;
                }
                let first = segs[0];
                if self.ext.krates.contains(first) {
                    return None;
                }
                let mut cur = 0u32;
                for &seg in &segs[1..segs.len() - 1] {
                    let sym = self.syms.intern(seg);
                    let next = self.types_ns.get(&(cur, sym)).copied()?;
                    cur = next;
                }
                let last_sym = self.syms.intern(segs[segs.len() - 1]);
                if let Some(&d) = self.types_ns.get(&(cur, last_sym)) {
                    return Some(d);
                }
                if let Some(&d) = self.values_ns.get(&(cur, last_sym)) {
                    return Some(d);
                }
                if self.kind(cur) == DefKind::Enum {
                    for &v in &self.def_variants[cur as usize] {
                        if self.def_name[v as usize] == last_sym {
                            return Some(v);
                        }
                    }
                }
                None
            });
        let first_seg = path.split("::").next().unwrap_or("");
        if res.is_some() || self.ext.krates.contains(first_seg) {
            self.ext.path_def_cache.insert(path.into(), res);
        }
        res
    }

    pub fn ext_def_by_path(&mut self, path: &str) -> Option<u32> {
        if let Some(d) = self.path_def(path) {
            return Some(d);
        }
        let segs: Vec<&str> = path.split("::").collect();
        let last = *segs.last()?;
        let crate_name = *segs.first()?;
        let n_recs = self.ext.recs.len();
        for rec_id in 0..n_recs {
            let rec = self.ext.recs[rec_id];
            if rec.krate() != crate_name {
                continue;
            }
            let n_defs = rec.rows(S::DefHash);
            for row in 0..n_defs {
                let row = row as u32;
                if rec.def_name(row) != last {
                    continue;
                }
                let mut parts: Vec<&str> = Vec::new();
                let mut cur = row;
                let mut guard = 0usize;
                while cur != NONE && guard < 32 {
                    let parent = rec.def_parent(cur);
                    if parent == NONE {
                        break;
                    }
                    let seg = rec.def_segment(cur);
                    if !seg.is_empty() {
                        parts.push(seg);
                    }
                    cur = parent;
                    guard += 1;
                }
                parts.push(crate_name);
                parts.reverse();
                if parts.len() == segs.len()
                    && parts.iter().zip(segs.iter()).all(|(a, b)| a == b)
                    && let Some(def) = self.def_for_rec_def(rec_id as u16, row)
                {
                    self.ext.path_def_cache.insert(path.into(), Some(def));
                    return Some(def);
                }
            }
        }
        None
    }

    pub fn prelude_def(&mut self, name: &str, types: bool) -> Option<u32> {
        if types {
            if name == "Future" {
                return self
                    .lang_def("future_trait")
                    .or_else(|| self.path_def("core::future::future::Future"));
            }
            if name == "IntoFuture" {
                return self
                    .lang_def("into_future")
                    .or_else(|| self.path_def("core::future::into_future::IntoFuture"));
            }
        }
        let table = if types { PRELUDE_TYPES } else { PRELUDE_VALUES };
        let path = table.iter().find(|(short, _)| *short == name)?.1;
        let def = self.path_def(path)?;
        if !types {
            let parent = self.def_parent[def as usize];
            self.load_adt(parent);
        }
        Some(def)
    }

    pub fn def_for_hash(&mut self, hash: u128) -> Option<u32> {
        if let Some(def) = self.ext.def_of_hash.get(&hash) {
            return Some(*def);
        }
        let (rec_id, row) = self.locate(hash)?;
        let rec = self.ext.recs[rec_id as usize];
        let kind = map_kind(rec.def_kind(row))?;
        let parent_row = rec.def_parent(row);
        let parent = if parent_row == NONE {
            NONE
        } else {
            self.def_for_hash(rec.def_hash(parent_row)).unwrap_or(NONE)
        };
        let name = self.syms.intern(rec.def_name(row));
        let def = self.add_def(kind, name, parent, NONE);
        self.ext.def_of_hash.insert(hash, def);
        self.ext.def_src.insert(def, (rec_id, row));
        self.def_hash.insert(def, hash);
        if let Some(kernel) = Kernel::from_export_code(rec.def_kernel(row)) {
            Arc::make_mut(&mut self.kernel_defs).insert(def, kernel);
        }
        self.def_params[def as usize] = generics_count(&rec, rec.def_generics(row));
        if kind == DefKind::Opaque {
            self.tys.opaque_defs.insert(def);
            self.load_ext_opaque_meta(def);
        } else if kind == DefKind::TyAlias {
            self.tys.opaque_defs.insert(def);
        }
        self.load_ext_bounds_meta(def);
        Some(def)
    }

    pub fn def_for_rec_def(&mut self, rec_id: u16, row: u32) -> Option<u32> {
        let rec = self.ext.recs[rec_id as usize];
        let hash = rec.def_hash(row);
        if let Some(def) = self.def_for_hash(hash) {
            return Some(def);
        }
        let kind = map_kind(rec.def_kind(row)).unwrap_or(DefKind::Foreign);
        let name = self.syms.intern(rec.def_name(row));
        let def = self.add_def(kind, name, NONE, NONE);
        self.ext.def_of_hash.insert(hash, def);
        self.def_hash.insert(def, hash);
        if let Some(kernel) = Kernel::from_export_code(rec.def_kernel(row)) {
            Arc::make_mut(&mut self.kernel_defs).insert(def, kernel);
        }
        Some(def)
    }

    pub fn param_kinds_range(&mut self, def: u32) -> Option<(u32, u16)> {
        if let Some(&range) = self.ext.param_kinds_ranges.get(&def) {
            return Some(range);
        }
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        if let Some(meta_kinds) = self.ext_param_kinds_meta(rec_id, row) {
            let start = self.ext.param_kinds_pool.len() as u32;
            self.ext.param_kinds_pool.extend_from_slice(&meta_kinds);
            let len = meta_kinds.len() as u16;
            self.ext.param_kinds_ranges.insert(def, (start, len));
            return Some((start, len));
        }
        let rec = self.ext.recs[rec_id as usize];
        let start = self.ext.param_kinds_pool.len() as u32;
        generics_kinds(&rec, rec.def_generics(row), &mut self.ext.param_kinds_pool);
        let len = (self.ext.param_kinds_pool.len() - start as usize) as u16;
        self.ext.param_kinds_ranges.insert(def, (start, len));
        Some((start, len))
    }

    pub fn param_kinds(&mut self, def: u32) -> Option<Vec<u8>> {
        let (start, len) = self.param_kinds_range(def)?;
        let s = start as usize;
        Some(self.ext.param_kinds_pool[s..s + len as usize].to_vec())
    }

    pub fn param_default(&mut self, def: u32, index: usize) -> Option<Ty> {
        let (rec_id, row) = *self.ext.def_src.get(&def)?;
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        if generics == NONE {
            return None;
        }
        for at in rec.csr(S::GenParamStart, generics as usize) {
            if rec.u32(S::ParamIndex, at) as usize == index {
                let default = rec.u32(S::ParamDefault, at);
                if default == NONE {
                    return None;
                }
                let (tag, id) = untag(default);
                return match tag {
                    TAG_TY => self.rec_ty(rec_id, id),
                    TAG_CONST => self.rec_const(rec_id, id),
                    _ => None,
                };
            }
        }
        None
    }

    pub fn load_adt(&mut self, def: u32) -> bool {
        if def == NONE {
            return false;
        }
        if let Some(done) = self.ext.adt_loaded.get(&def) {
            return *done;
        }
        if self.kind(def) == DefKind::Opaque {
            self.load_ext_opaque_meta(def);
            if self.opaque_concrete.contains_key(&def) {
                self.ext.adt_loaded.insert(def, true);
                return true;
            }
            self.load_ext_async_meta(def);
            if self.async_meta.contains_key(&def) {
                self.ext.adt_loaded.insert(def, true);
                return true;
            }
        } else if self.kind(def) == DefKind::TyAlias {
            let aliased = self.ext_def_ty(def);
            if !aliased.is_none() && aliased != Tys::ERROR {
                self.ext.adt_loaded.insert(def, true);
                return true;
            }
        }
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return false;
        };
        self.ext.adt_loaded.insert(def, false);
        let rec = self.ext.recs[rec_id as usize];
        let adt_row = rec.def_extra(row);
        if adt_row == NONE || adt_row as usize >= rec.rows(S::AdtDef) || rec.u32(S::AdtDef, adt_row as usize) != row {
            return false;
        }
        let repr_bits = rec.u32(S::AdtRepr, adt_row as usize);
        if repr_bits != 0 {
            let mut repr = crate::world::AdtRepr::default();
            let mut has_adt_repr = false;
            if repr_bits & schema::REPR_C != 0 {
                repr.is_c = true;
                has_adt_repr = true;
            }
            if repr_bits & schema::REPR_TRANSPARENT != 0 {
                repr.is_transparent = true;
                has_adt_repr = true;
            }
            if repr_bits & schema::REPR_PACKED != 0 {
                let p = (repr_bits >> schema::REPR_PACK_SHIFT) & 0xff;
                if p > 0 && p <= 31 {
                    repr.packed = Some(1u32 << (p - 1));
                    has_adt_repr = true;
                }
            }
            if repr_bits & schema::REPR_ALIGN != 0 {
                let a = (repr_bits >> schema::REPR_ALIGN_SHIFT) & 0xff;
                if a > 0 && a <= 31 {
                    repr.align = Some(1u32 << (a - 1));
                    has_adt_repr = true;
                }
            }
            if has_adt_repr {
                Arc::make_mut(&mut self.def_adt_repr).insert(def, repr);
            }
            if repr_bits & schema::REPR_INT != 0 {
                let code = (repr_bits >> schema::REPR_INT_SHIFT) & 0xff;
                let signed = (code & 0x80) != 0;
                let prim = match code & 0x7f {
                    0 => Some(crate::world::Prim::I8),
                    1 => Some(crate::world::Prim::I16),
                    2 => Some(crate::world::Prim::I32),
                    3 => Some(crate::world::Prim::I64),
                    4 => Some(crate::world::Prim::I128),
                    _ => None,
                };
                if let Some(p) = prim {
                    Arc::make_mut(&mut self.def_repr).insert(def, (p, signed));
                }
            }
        }
        let is_enum = rec.u8(S::AdtKind, adt_row as usize) == schema::ADT_ENUM;
        let mut ok = true;
        let mut variants = Vec::new();
        for variant_row in rec.csr(S::AdtVariantStart, adt_row as usize) {
            let mut fields = Vec::new();
            for field_row in rec.csr(S::VarFieldStart, variant_row) {
                let name = self.syms.intern(rec.str(rec.u32(S::FieldName, field_row)));
                match self.rec_ty(rec_id, rec.u32(S::FieldTy, field_row)) {
                    Some(ty) => fields.push(Field { name, ty, def: NONE }),
                    None => ok = false,
                }
            }
            let discr = rec.u128(S::VarDiscr, variant_row);
            let ctor_fn = rec.u8(S::VarCtor, variant_row) == schema::CTOR_FN;
            if is_enum {
                let variant_hash = rec.def_hash(rec.u32(S::VarDef, variant_row));
                let Some(variant) = self.def_for_hash(variant_hash) else {
                    ok = false;
                    continue;
                };
                self.def_fields[variant as usize] = fields;
                self.def_discr[variant as usize] = discr;
                self.def_ctor_fn.set(variant, ctor_fn);
                variants.push(variant);
            } else {
                self.def_fields[def as usize] = fields;
                self.def_ctor_fn.set(def, ctor_fn);
            }
        }
        if is_enum {
            for (i, &v) in variants.iter().enumerate() {
                self.def_variant_idx.insert(v, i as u32);
            }
            self.def_variants[def as usize] = variants;
        }
        if !ok && self.load_ext_adt_fields_meta(def, rec_id, row, is_enum) {
            ok = true;
        }
        if !ok {
            self.def_ty[def as usize] = Tys::ERROR;
        } else if rec.krate() == "std" && self.kind(def) == DefKind::Struct && self.def_params[def as usize] == 0 {
            let path = self.path(def);
            if cfg!(target_os = "linux") && path.ends_with("fs::unix::DirEntry") && self.def_fields[def as usize].len() == 3 {
                let mut offsets = vec![0u64; 3];
                let mut matched = true;
                for (idx, f) in self.def_fields[def as usize].iter().enumerate() {
                    offsets[idx] = match self.syms.str(f.name) {
                        "dir" => 0,
                        "name" => 8,
                        "entry" => 24,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let adt_ty = self.tys.adt(def, &[]);
                    let lay = crate::world::Layout {
                        size: 40,
                        align: 8,
                        repr: crate::world::Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = self.layouts.len() as u32;
                    self.layouts.push(Arc::new(lay));
                    self.set_layout_id(adt_ty, id);
                }
            } else if path.ends_with("fs::unix::InnerReadDir") && self.def_fields[def as usize].len() == 2 {
                let mut offsets = vec![0u64; 2];
                let mut matched = true;
                for (idx, f) in self.def_fields[def as usize].iter().enumerate() {
                    offsets[idx] = match self.syms.str(f.name) {
                        "root" => 0,
                        "dirp" => 24,
                        _ => {
                            matched = false;
                            break;
                        }
                    };
                }
                if matched {
                    let adt_ty = self.tys.adt(def, &[]);
                    let lay = crate::world::Layout {
                        size: 32,
                        align: 8,
                        repr: crate::world::Repr::Memory,
                        offsets,
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: None,
                    };
                    let id = self.layouts.len() as u32;
                    self.layouts.push(Arc::new(lay));
                    self.set_layout_id(adt_ty, id);
                }
            }
        }
        self.ext.adt_loaded.insert(def, ok);
        ok
    }

    fn rec_args_with_kinds(&mut self, rec_id: u16, list: u32, kinds: Option<&[u8]>) -> Option<Vec<Ty>> {
        let rec = self.ext.recs[rec_id as usize];
        let items: Vec<u32> = rec.list(list).collect();
        let mut out = Vec::with_capacity(items.len());
        for (idx, item) in items.into_iter().enumerate() {
            let (tag, id) = untag(item);
            match tag {
                TAG_TY => {
                    if rec.ty_kind(id) == schema::Ty::Error && kinds.and_then(|k| k.get(idx).copied()) == Some(schema::PARAM_LIFETIME) {
                        out.push(Tys::REGION);
                    } else {
                        out.push(self.rec_ty(rec_id, id)?);
                    }
                }
                TAG_REGION => out.push(Tys::REGION),
                TAG_CONST => {
                    out.push(self.rec_const(rec_id, id)?);
                }
                _ => return None,
            }
        }
        Some(out)
    }

    fn rec_args_for_def(&mut self, rec_id: u16, def: u32, list: u32) -> Option<Vec<Ty>> {
        let kinds = self.param_kinds(def);
        self.rec_args_with_kinds(rec_id, list, kinds.as_deref())
    }

    fn alias_param_kinds(&mut self, assoc_def: u32) -> Option<Vec<u8>> {
        let parent = self.def_parent[assoc_def as usize];
        let own = self.param_kinds(assoc_def);
        if parent != NONE && self.kind(parent) == DefKind::Trait {
            let pk = self.param_kinds(parent).unwrap_or_default();
            match own {
                Some(ok) if !pk.is_empty() && ok.len() >= pk.len() && ok[..pk.len()] == pk[..] => Some(ok),
                Some(ok) if !pk.is_empty() => {
                    let mut combined = pk;
                    combined.extend_from_slice(&ok);
                    Some(combined)
                }
                Some(ok) => Some(ok),
                None => (!pk.is_empty()).then_some(pk),
            }
        } else {
            own
        }
    }

    fn rec_alias_args(&mut self, rec_id: u16, assoc_def: u32, list: u32) -> Option<Vec<Ty>> {
        let kinds = self.alias_param_kinds(assoc_def);
        self.rec_args_with_kinds(rec_id, list, kinds.as_deref())
    }

    fn rec_dyn_pred_args(&mut self, rec_id: u16, pdef_hash: u128, is_proj: bool, list: u32) -> Option<Vec<Ty>> {
        let kinds = self.def_for_hash(pdef_hash).and_then(|d| {
            let full = if is_proj { self.alias_param_kinds(d) } else { self.param_kinds(d) }?;
            (full.len() > 1).then(|| full[1..].to_vec())
        });
        self.rec_args_with_kinds(rec_id, list, kinds.as_deref())
    }

    fn rec_args(&mut self, rec_id: u16, list: u32) -> Option<Vec<Ty>> {
        self.rec_args_with_kinds(rec_id, list, None)
    }

    fn rec_const(&mut self, rec_id: u16, id: u32) -> Option<Ty> {
        let rec = self.ext.recs[rec_id as usize];
        let ck = rec.u8(S::ConstKind, id as usize);
        if ck == schema::Const::Leaf as u8 {
            return Some(self.tys.const_int_u128(rec.u128(S::ConstValue, id as usize)));
        }
        if ck == schema::Const::Param as u8 {
            let idx = rec.u32(S::ConstA, id as usize);
            return Some(self.tys.param(idx));
        }
        if ck == schema::Const::Unevaluated as u8 {
            let cdef_row = rec.u32(S::ConstA, id as usize);
            if let Some(cdef) = self.def_for_rec_def(rec_id, cdef_row) {
                if let Some(crate::world::ConstVal::Int(n)) = self.const_values.get(&cdef).cloned().or_else(|| self.ext_const_val(cdef)) {
                    return Some(self.tys.const_int_u128(n));
                }
                if let Some((mrec_id, mc_row)) = self.ext_const_mir(cdef) {
                    let mrec = self.ext.recs[mrec_id as usize];
                    if mrec.u8(S::McKind, mc_row as usize) == schema::MC_INT {
                        return Some(self.tys.const_int_u128(mrec.u128(S::McValue, mc_row as usize)));
                    }
                }
            }
            if let Some(n) = self.eval_rec_anon_const(rec_id, cdef_row, 0) {
                return Some(self.tys.const_int_u128(n));
            }
            let mut path = String::new();
            rec.def_path(cdef_row, &mut path);
            if path.contains("to_be_bytes")
                || path.contains("to_le_bytes")
                || path.contains("to_ne_bytes")
                || path.contains("from_be_bytes")
                || path.contains("from_le_bytes")
                || path.contains("from_ne_bytes")
            {
                let parent = rec.u32(S::DefParent, cdef_row as usize);
                if parent != NONE {
                    let impl_row = rec.u32(S::DefParent, parent as usize);
                    if impl_row != NONE {
                        let mut ppath = String::new();
                        rec.def_path(impl_row, &mut ppath);
                        let bytes = if ppath.contains("u8") || ppath.contains("i8") {
                            Some(1u32)
                        } else if ppath.contains("u16") || ppath.contains("i16") {
                            Some(2u32)
                        } else if ppath.contains("u32") || ppath.contains("i32") || ppath.contains("f32") {
                            Some(4u32)
                        } else if ppath.contains("u64")
                            || ppath.contains("i64")
                            || ppath.contains("f64")
                            || ppath.contains("usize")
                            || ppath.contains("isize")
                        {
                            Some(8u32)
                        } else if ppath.contains("u128") || ppath.contains("i128") {
                            Some(16u32)
                        } else {
                            None
                        };
                        if let Some(v) = bytes {
                            return Some(self.tys.const_int(v));
                        }
                    }
                }
            }
        }
        None
    }

    fn eval_rec_mir_const_u128(&mut self, rec_id: u16, mc_id: u32, depth: u32) -> Option<u128> {
        if depth > 16 {
            return None;
        }
        let rec = self.ext.recs[rec_id as usize];
        let row = mc_id as usize;
        if row >= rec.rows(S::McKind) {
            return None;
        }
        match rec.u8(S::McKind, row) {
            schema::MC_INT => Some(rec.u128(S::McValue, row)),
            schema::MC_TY => {
                let cty = self.rec_const(rec_id, rec.u32(S::McA, row))?;
                (self.tys.kind(cty) == K::ConstInt).then(|| self.tys.const_int_val(cty))
            }
            schema::MC_UNEVALUATED => {
                let def_row = rec.u32(S::McA, row);
                if let Some(cdef) = self.def_for_rec_def(rec_id, def_row) {
                    if let Some(crate::world::ConstVal::Int(n)) = self.const_values.get(&cdef).cloned().or_else(|| self.ext_const_val(cdef))
                    {
                        return Some(n);
                    }
                    if let Some((mrec_id, mrow)) = self.ext_const_mir(cdef)
                        && let Some(n) = self.eval_rec_mir_const_u128(mrec_id, mrow, depth + 1)
                    {
                        return Some(n);
                    }
                }
                self.eval_rec_anon_const(rec_id, def_row, depth + 1)
            }
            _ => None,
        }
    }

    fn eval_rec_anon_const(&mut self, rec_id: u16, cdef_row: u32, depth: u32) -> Option<u128> {
        if depth > 16 {
            return None;
        }
        let rec = self.ext.recs[rec_id as usize];
        let mir_row = (0..rec.rows(S::MirDef)).find(|&r| rec.u32(S::MirDef, r) == cdef_row)?;
        let body = nanorust_export::mir::Body::new(&rec, mir_row);
        if !body.supported() || body.block_count() == 0 {
            return None;
        }
        let local_count = body.locals().count();
        if local_count == 0 || local_count > 64 {
            return None;
        }
        let mut locals: Vec<Option<u128>> = vec![None; local_count];
        let mut cur_bb = 0u32;
        for _ in 0..32 {
            if (cur_bb as usize) >= body.block_count() {
                return None;
            }
            let block = body.block(cur_bb);
            let mut next_bb: Option<u32> = None;
            for op in block.ops() {
                match op {
                    nanorust_export::mir::Op::Statement(nanorust_export::mir::Statement::Assign { place, rvalue }) => {
                        let dst = place.local as usize;
                        if dst >= locals.len() || place.projections().next().is_some() {
                            continue;
                        }
                        let eval_op =
                            |w: &mut Self, operand: &nanorust_export::mir::Operand<'_, '_>, locs: &[Option<u128>]| -> Option<u128> {
                                match operand {
                                    nanorust_export::mir::Operand::Copy(p) | nanorust_export::mir::Operand::Move(p) => {
                                        if p.projections().next().is_none() {
                                            locs.get(p.local as usize).copied().flatten()
                                        } else {
                                            None
                                        }
                                    }
                                    nanorust_export::mir::Operand::Const(mc) => w.eval_rec_mir_const_u128(rec_id, *mc, depth + 1),
                                    _ => None,
                                }
                            };
                        let val = match rvalue {
                            nanorust_export::mir::Rvalue::Use { operand, .. } => eval_op(self, &operand, &locals),
                            nanorust_export::mir::Rvalue::Cast { operand, .. } => eval_op(self, &operand, &locals),
                            nanorust_export::mir::Rvalue::Binary { op, left, right } => {
                                let l = eval_op(self, &left, &locals);
                                let r = eval_op(self, &right, &locals);
                                match (l, r, schema::BIN_NAMES.get(op as usize).copied()) {
                                    (Some(a), Some(b), Some("Add" | "AddUnchecked" | "AddWithOverflow")) => Some(a.wrapping_add(b)),
                                    (Some(a), Some(b), Some("Sub" | "SubUnchecked" | "SubWithOverflow")) => Some(a.wrapping_sub(b)),
                                    (Some(a), Some(b), Some("Mul" | "MulUnchecked" | "MulWithOverflow")) => Some(a.wrapping_mul(b)),
                                    (Some(a), Some(b), Some("Div")) if b != 0 => Some(a / b),
                                    (Some(a), Some(b), Some("Rem")) if b != 0 => Some(a % b),
                                    (Some(a), Some(b), Some("BitXor")) => Some(a ^ b),
                                    (Some(a), Some(b), Some("BitAnd")) => Some(a & b),
                                    (Some(a), Some(b), Some("BitOr")) => Some(a | b),
                                    (Some(a), Some(b), Some("Shl" | "ShlUnchecked")) => Some(a.wrapping_shl(b as u32)),
                                    (Some(a), Some(b), Some("Shr" | "ShrUnchecked")) => Some(a.wrapping_shr(b as u32)),
                                    _ => None,
                                }
                            }
                            nanorust_export::mir::Rvalue::Unary { op, operand } => {
                                let v = eval_op(self, &operand, &locals);
                                match (v, schema::UN_NAMES.get(op as usize).copied()) {
                                    (Some(a), Some("Neg")) => Some(a.wrapping_neg()),
                                    (Some(a), Some("Not")) => Some(!a),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        locals[dst] = val;
                    }
                    nanorust_export::mir::Op::Terminator(term) => match term {
                        nanorust_export::mir::Terminator::Return => return locals[0],
                        nanorust_export::mir::Terminator::Goto { target } | nanorust_export::mir::Terminator::Assert { target, .. } => {
                            next_bb = Some(target);
                        }
                        _ => return None,
                    },
                    _ => {}
                }
            }
            cur_bb = next_bb?;
        }
        None
    }

    pub fn rec_ty(&mut self, rec_id: u16, id: u32) -> Option<Ty> {
        if let Some(ty) = self.ext.ty_memo.get(&(rec_id, id)) {
            return Some(*ty);
        }
        thread_local! {
            static REC_TY_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = REC_TY_DEPTH.with(|c| c.get());
        if d > 64 {
            return None;
        }
        REC_TY_DEPTH.with(|c| c.set(d + 1));
        let res = self.rec_ty_inner(rec_id, id);
        REC_TY_DEPTH.with(|c| c.set(d));
        res
    }

    fn rec_ty_inner(&mut self, rec_id: u16, id: u32) -> Option<Ty> {
        let rec = self.ext.recs[rec_id as usize];
        let [a, b, _c] = rec.ty_ops(id);
        let list = rec.ty_list(id);
        let ty = match rec.ty_kind(id) {
            schema::Ty::Bool => Tys::BOOL,
            schema::Ty::Char => Tys::CHAR,
            schema::Ty::Int => Tys::prim(int_kind(a, true)?),
            schema::Ty::Uint => Tys::prim(int_kind(a, false)?),
            schema::Ty::Float => match a {
                schema::FLOAT_F32 => Tys::prim(K::F32),
                schema::FLOAT_F64 => Tys::F64,
                _ => return None,
            },
            schema::Ty::Str => Tys::STR,
            schema::Ty::Never => Tys::NEVER,
            schema::Ty::Tuple => {
                let elems = self.rec_args(rec_id, list)?;
                self.tys.tuple(&elems)
            }
            schema::Ty::Ref => {
                let inner = self.rec_ty(rec_id, a)?;
                self.tys.reference(inner, b != 0)
            }
            schema::Ty::RawPtr => {
                let inner = self.rec_ty(rec_id, a)?;
                self.tys.ptr(inner, b != 0)
            }
            schema::Ty::Slice => {
                let inner = self.rec_ty(rec_id, a)?;
                self.tys.slice(inner)
            }
            schema::Ty::Pat => self.rec_ty(rec_id, a)?,
            schema::Ty::Array => {
                let inner = self.rec_ty(rec_id, a)?;
                let cty = self.rec_const(rec_id, b)?;
                self.tys.array_const(inner, cty)
            }
            schema::Ty::Adt => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args_for_def(rec_id, def, list)?;
                if matches!(self.kind(def), DefKind::Opaque | DefKind::TyAlias) {
                    self.tys.opaque_defs.insert(def);
                    if self.kind(def) == DefKind::Opaque {
                        self.load_ext_opaque_meta(def);
                    }
                }
                self.tys.adt(def, &args)
            }
            schema::Ty::FnDef => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args_for_def(rec_id, def, list)?;
                self.tys.fn_def(def, &args)
            }
            schema::Ty::FnPtr => {
                let parts = self.rec_args(rec_id, list)?;
                let flags = if a & schema::FN_PTR_VARIADIC != 0 {
                    crate::ty::FN_PTR_VARIADIC
                } else {
                    0
                };
                self.tys.fn_ptr(&parts, flags)
            }
            schema::Ty::Param => self.tys.param(a),
            schema::Ty::Dynamic => {
                let items: Vec<u32> = rec.list(list).collect();
                let mut preds: Vec<(u8, u128, Vec<Ty>, Option<Ty>)> = Vec::with_capacity(items.len());
                for item in items {
                    let (_, pid) = untag(item);
                    let pkind = rec.u8(S::PredKind, pid as usize);
                    let pdef = rec.u32(S::PredDef, pid as usize);
                    let pdef_hash = rec.def_hash(pdef);
                    let plist = rec.u32(S::PredList, pid as usize);
                    let mut pargs = Vec::new();
                    if plist != 0
                        && let Some(args) = self.rec_dyn_pred_args(rec_id, pdef_hash, pkind == schema::Pred::ExProjection as u8, plist)
                    {
                        for arg in args {
                            if self.tys.kind(arg) != K::Region {
                                pargs.push(arg);
                            }
                        }
                    }
                    let pterm = rec.u32(S::PredTerm, pid as usize);
                    let (canon_kind, term_ty) = if pkind == schema::Pred::ExProjection as u8 {
                        let (ttag, tid) = untag(pterm);
                        let tty = if ttag == TAG_TY { self.rec_ty(rec_id, tid) } else { None };
                        (1u8, tty)
                    } else {
                        (0u8, None)
                    };
                    preds.push((canon_kind, pdef_hash, pargs, term_ty));
                }
                self.intern_dyn(preds)
            }
            schema::Ty::Closure => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args(rec_id, list)?;
                self.tys.ext_closure_defs.insert(def);
                self.tys.adt(def, &args)
            }
            schema::Ty::Alias if a == schema::ALIAS_PROJECTION => {
                let def = self.def_for_hash(rec.def_hash(b))?;
                let args = self.rec_alias_args(rec_id, def, list)?;
                self.tys.intern(K::Alias, def, 0, &args)
            }
            schema::Ty::Alias if a == schema::ALIAS_OPAQUE => {
                let def = self.def_for_rec_def(rec_id, b)?;
                let args = self.rec_args_for_def(rec_id, def, list)?;
                self.tys.opaque_defs.insert(def);
                self.load_ext_opaque_meta(def);
                self.tys.adt(def, &args)
            }
            schema::Ty::Alias if a == schema::ALIAS_FREE || a == schema::ALIAS_INHERENT => {
                let def = self.def_for_rec_def(rec_id, b)?;
                let args = self.rec_args_for_def(rec_id, def, list)?;
                self.tys.intern(K::Alias, def, 0, &args)
            }
            schema::Ty::Coroutine => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args(rec_id, list)?;
                self.tys.coroutine_defs.insert(def);
                self.tys.adt(def, &args)
            }
            schema::Ty::CoroutineWitness => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args(rec_id, list)?;
                self.tys.adt(def, &args)
            }
            _ => return None,
        };
        self.ext.ty_memo.insert((rec_id, id), ty);
        Some(ty)
    }

    pub fn intern_dyn(&mut self, mut preds: Vec<(u8, u128, Vec<Ty>, Option<Ty>)>) -> Ty {
        preds.sort();
        preds.dedup();
        let mut hash = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58du128;
        let mix = |h: u128, v: u128| (h ^ v).wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        for (pkind, pdef_hash, pargs, term) in &preds {
            hash = mix(hash, *pkind as u128);
            hash = mix(hash, *pdef_hash);
            for arg in pargs {
                hash = mix(hash, arg.0 as u128);
            }
            if let Some(tty) = term {
                hash = mix(hash, tty.0 as u128);
            }
        }
        let mut extra = 0u8;
        for (_, _, pargs, term) in &preds {
            for &a in pargs {
                extra |= self.tys.flags_of(a);
            }
            if let Some(tty) = *term {
                extra |= self.tys.flags_of(tty);
            }
        }
        if (extra & crate::ty::FLAG_INFER) != 0 && self.tys.has_scratch() {
            let dyn_id = self.tys.intern_scratch_dyn_preds(hash, preds);
            return self.tys.dyn_ty(dyn_id, extra);
        }
        let dyn_id = if let Some(&existing) = self.ext.dyn_index.get(&hash) {
            existing
        } else {
            let next = self.ext.dyn_hashes.len() as u32;
            self.ext.dyn_hashes.push(hash);
            self.ext.dyn_preds.push(preds);
            self.ext.dyn_index.insert(hash, next);
            next
        };
        self.tys.dyn_ty(dyn_id, extra)
    }

    pub fn subst_ty(&mut self, ty: Ty, args: &[Ty]) -> Ty {
        if args.is_empty() || !self.tys.has_param(ty) {
            return ty;
        }
        if !self.tys.has_dyn(ty) {
            return self.tys.subst(ty, args);
        }
        let kind = self.tys.kind(ty);
        match kind {
            K::Param => {
                let index = self.tys.a(ty) as usize;
                if index < args.len() { args[index] } else { ty }
            }
            K::Dyn => {
                let dyn_id = self.tys.a(ty);
                let preds = self.dyn_preds_of(dyn_id).expect("dyn preds").to_vec();
                let mut changed = false;
                let mut new_preds = Vec::with_capacity(preds.len());
                for (pkind, pdef_hash, pargs, term) in preds {
                    let mut new_pargs = Vec::with_capacity(pargs.len());
                    for a in pargs {
                        let na = self.subst_ty(a, args);
                        if na != a {
                            changed = true;
                        }
                        new_pargs.push(na);
                    }
                    let new_term = term.map(|t| {
                        let nt = self.subst_ty(t, args);
                        if nt != t {
                            changed = true;
                        }
                        nt
                    });
                    new_preds.push((pkind, pdef_hash, new_pargs, new_term));
                }
                if !changed {
                    return ty;
                }
                self.intern_dyn(new_preds)
            }
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old_inner = self.tys.inner(ty);
                let inner = self.subst_ty(old_inner, args);
                if inner == old_inner {
                    return ty;
                }
                let b = self.tys.b(ty);
                self.tys.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.tys.inner(ty);
                let old_len = Ty(self.tys.b(ty));
                let inner = self.subst_ty(old_inner, args);
                let len = self.subst_ty(old_len, args);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.tys.array_const(inner, len)
            }
            K::ConstExpr => {
                let old_args = self.tys.args_of(ty).to_vec();
                let mut new_args = Vec::with_capacity(old_args.len());
                let mut changed = false;
                for a in old_args {
                    let na = self.subst_ty(a, args);
                    if na != a {
                        changed = true;
                    }
                    new_args.push(na);
                }
                if !changed {
                    return ty;
                }
                let (a, b) = (self.tys.a(ty), self.tys.b(ty));
                self.tys.const_expr(a, b, &new_args)
            }
            K::Adt | K::FnDef | K::Tuple | K::FnPtr | K::Closure | K::Alias => {
                let old_args = self.tys.args_of(ty).to_vec();
                if old_args.is_empty() {
                    return ty;
                }
                let mut new_args = Vec::with_capacity(old_args.len());
                let mut changed = false;
                for a in old_args {
                    let na = self.subst_ty(a, args);
                    if na != a {
                        changed = true;
                    }
                    new_args.push(na);
                }
                if !changed {
                    return ty;
                }
                let (a, b) = (self.tys.a(ty), self.tys.b(ty));
                self.tys.intern(kind, a, b, &new_args)
            }
            _ => ty,
        }
    }

    pub(crate) fn dyn_auto_bound(&self, hash: u128) -> bool {
        self.ext.marker_hashes[..self.ext.marker_hashes_len].contains(&hash)
            || self.ext.def_of_hash.get(&hash).is_some_and(|&def| {
                self.path_eq(def, "core::panic::unwind_safe::UnwindSafe") || self.path_eq(def, "core::panic::unwind_safe::RefUnwindSafe")
            })
    }

    fn dyn_principal_predicate(&self, dyn_id: u32) -> Option<&DynPred> {
        self.dyn_preds_of(dyn_id)?
            .iter()
            .find(|(kind, hash, _, _)| *kind == 0 && !self.dyn_auto_bound(*hash))
    }

    pub fn dyn_principal_trait(&mut self, dyn_id: u32) -> Option<(u32, Vec<Ty>)> {
        let (_, pdef_hash, pargs, _) = self.dyn_principal_predicate(dyn_id)?.clone();
        if let Some(def) = self.def_for_hash(pdef_hash) {
            return Some((def, pargs));
        }
        if (pdef_hash as usize) < self.def_kind.len() && self.def_kind[pdef_hash as usize] == DefKind::Trait {
            return Some((pdef_hash as u32, pargs));
        }
        None
    }

    pub fn dyn_fn_sig(&mut self, dyn_id: u32) -> Option<(crate::world::ClosureKind, Vec<Ty>, Ty)> {
        let preds = self.dyn_preds_of(dyn_id)?.to_vec();
        let fn_h = self.ext.lang.get("fn").copied();
        let fn_mut_h = self.ext.lang.get("fn_mut").copied();
        let fn_once_h = self.ext.lang.get("fn_once").copied();
        let mut kind_and_inputs: Option<(crate::world::ClosureKind, Vec<Ty>)> = None;
        let mut output: Option<Ty> = None;
        for (pkind, pdef_hash, pargs, term) in preds {
            if pkind == 0 {
                let ck = if Some(pdef_hash) == fn_h {
                    Some(crate::world::ClosureKind::Fn)
                } else if Some(pdef_hash) == fn_mut_h {
                    Some(crate::world::ClosureKind::FnMut)
                } else if Some(pdef_hash) == fn_once_h {
                    Some(crate::world::ClosureKind::FnOnce)
                } else {
                    None
                };
                if let Some(ck) = ck
                    && let Some(&arg0) = pargs.first()
                {
                    let inputs = if self.tys.kind(arg0) == K::Tuple {
                        self.tys.args_of(arg0).to_vec()
                    } else {
                        vec![arg0]
                    };
                    kind_and_inputs = Some((ck, inputs));
                }
            } else if pkind == 1
                && let Some(tty) = term
            {
                output = Some(tty);
            }
        }
        let (ck, inputs) = kind_and_inputs?;
        Some((ck, inputs, output.unwrap_or(Tys::UNIT)))
    }

    fn ext_method_vtable_dispatchable(&mut self, rec_id: u16, method_row: u32) -> bool {
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(method_row);
        if generics == NONE {
            return true;
        }
        let own = rec.csr(S::GenParamStart, generics as usize);
        let parent_gen = rec.u32(S::GenParent, generics as usize);
        let skip_parent = if !own.is_empty() && rec.u32(S::ParamIndex, own.start) == 0 {
            if parent_gen != NONE {
                generics_count(&rec, parent_gen)
            } else {
                let pdef = rec.def_parent(method_row);
                if pdef != NONE && rec.def_generics(pdef) != NONE {
                    generics_count(&rec, rec.def_generics(pdef))
                } else {
                    1
                }
            }
        } else {
            0
        };
        for at in own {
            if rec.u32(S::ParamIndex, at) < skip_parent {
                continue;
            }
            if rec.u8(S::ParamKind, at) != schema::PARAM_LIFETIME {
                return false;
            }
        }
        let sized_hash = self.ext.lang.get("sized").copied();
        if let Some(sh) = sized_hash {
            let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
            for item in preds {
                let (_, pid) = untag(item);
                let pid = pid as usize;
                if rec.u8(S::PredKind, pid) != schema::Pred::Trait as u8 {
                    continue;
                }
                if rec.u32(S::PredTerm, pid) != schema::POLARITY_POSITIVE {
                    continue;
                }
                let pdef_row = rec.u32(S::PredDef, pid);
                if rec.def_hash(pdef_row) != sh {
                    continue;
                }
                let plist = rec.u32(S::PredList, pid);
                if let Some(pargs) = self.rec_args(rec_id, plist)
                    && pargs.first().copied() == Some(self.tys.param(0))
                {
                    return false;
                }
            }
        }
        true
    }

    pub fn trait_assoc_def(&mut self, trait_def: u32, name: &str) -> Option<u32> {
        let sym = self.syms.intern(name);
        if let Some(&def) = self.trait_items.get(&(trait_def, sym)) {
            return Some(def);
        }
        let &(rec_id, row) = self.ext.def_src.get(&trait_def)?;
        let rec = self.ext.recs[rec_id as usize];
        let trait_row = rec.def_extra(row);
        if trait_row == NONE || (trait_row as usize) >= rec.rows(S::TraitDef) {
            return None;
        }
        let mut found_hash = None;
        for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
            let assoc = assoc as usize;
            if rec.u8(S::AssocKind, assoc) == schema::ASSOC_TYPE && rec.str(rec.u32(S::AssocName, assoc)) == name {
                found_hash = Some(rec.def_hash(rec.u32(S::AssocDef, assoc)));
                break;
            }
        }
        let def = self.def_for_hash(found_hash?)?;
        Arc::make_mut(&mut self.trait_items).insert((trait_def, sym), def);
        Some(def)
    }

    pub(crate) fn is_owning_pointer(&mut self, adt: u32) -> bool {
        self.ext.def_src.contains_key(&adt)
            && (self.lang_def("owned_box") == Some(adt)
                || matches!(
                    self.path_small(adt).as_str(),
                    "alloc::sync::Arc" | "alloc::rcs::arc::Arc" | "alloc::rc::Rc" | "alloc::rcs::rc::Rc"
                ))
    }

    pub fn trait_vtable_methods(&mut self, trait_def: u32) -> Vec<u32> {
        let mut methods: Vec<u32> = Vec::new();
        if self.path_eq(trait_def, "core::error::Error") {
            for path in ["core::fmt::Debug", "core::fmt::Display"] {
                if let Some(fmt) = self.path_def(path).and_then(|tr| self.trait_method(tr, "fmt")) {
                    methods.push(fmt);
                }
            }
        }
        let mut seen_names: FastSet<u32> = FastSet::default();
        if let Some(&(rec_id, row)) = self.ext.def_src.get(&trait_def) {
            let rec = self.ext.recs[rec_id as usize];
            let trait_row = rec.def_extra(row);
            if trait_row != NONE && (trait_row as usize) < rec.rows(S::TraitDef) {
                let items: Vec<u32> = rec.list(rec.u32(S::TraitAssoc, trait_row as usize)).collect();
                for assoc in items {
                    let assoc = assoc as usize;
                    if rec.u8(S::AssocKind, assoc) != schema::ASSOC_FN {
                        continue;
                    }
                    let flags = rec.u8(S::AssocFlags, assoc);
                    if flags & schema::ASSOC_HAS_SELF == 0 {
                        continue;
                    }
                    let assoc_def_row = rec.u32(S::AssocDef, assoc);
                    if !self.ext_method_vtable_dispatchable(rec_id, assoc_def_row) {
                        continue;
                    }
                    let hash = rec.def_hash(assoc_def_row);
                    if let Some(def) = self.def_for_hash(hash)
                        && self.kind(def) == DefKind::AssocFn
                    {
                        self.def_has_self.insert(def);
                        if seen_names.insert(self.def_name[def as usize]) {
                            methods.push(def);
                        }
                    }
                }
            }
            return methods;
        }
        let trait_params = self.def_params[trait_def as usize];
        let sized_def = self.lang_def("sized");
        for item in 0..self.def_kind.len() as u32 {
            if self.def_parent[item as usize] == trait_def && self.kind(item) == DefKind::AssocFn && self.def_has_self.contains(item) {
                if self.def_params[item as usize] > trait_params {
                    continue;
                }
                if let Some(sd) = sized_def
                    && self
                        .bounds
                        .get(&item)
                        .is_some_and(|b| b.iter().any(|(bty, td, _)| *bty == self.tys.param(0) && *td == sd))
                {
                    continue;
                }
                if seen_names.insert(self.def_name[item as usize]) {
                    methods.push(item);
                }
            }
        }
        methods
    }

    pub fn supertraits(&mut self, trait_def: u32, args: &[Ty]) -> Vec<(u32, Vec<Ty>)> {
        let mut out: Vec<(u32, Vec<Ty>)> = Vec::new();
        const SUPERTRAIT_DEPTH_MAX: usize = 64;
        let mut queue = std::collections::VecDeque::from([(trait_def, args.to_vec(), 0)]);
        while let Some((cur, cur_args, depth)) = queue.pop_front() {
            if depth >= SUPERTRAIT_DEPTH_MAX {
                break;
            }
            let mut enqueue = |parent, prefix: Vec<Ty>| {
                if parent != trait_def && !out.iter().any(|(def, known)| *def == parent && *known == prefix) {
                    out.push((parent, prefix.clone()));
                    queue.push_back((parent, prefix, depth + 1));
                }
            };
            if let Some(local_bounds) = self.bounds.get(&cur).cloned() {
                for (bty, super_def, bargs) in local_bounds {
                    if bty == self.tys.param(0) && super_def != cur {
                        let mut sargs = Vec::with_capacity(bargs.len() + 1);
                        sargs.push(cur_args.first().copied().unwrap_or_else(|| self.tys.param(0)));
                        for a in bargs {
                            sargs.push(self.tys.subst(a, &cur_args));
                        }
                        enqueue(super_def, sargs);
                    }
                }
            }
            let Some(&(rec_id, row)) = self.ext.def_src.get(&cur) else {
                continue;
            };
            let rec = self.ext.recs[rec_id as usize];
            let generics = rec.def_generics(row);
            if generics == NONE {
                continue;
            }
            let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
            let self_param = self.tys.param(0);
            for item in preds {
                let (_, pid) = untag(item);
                let pid = pid as usize;
                if rec.u8(S::PredKind, pid) != schema::Pred::Trait as u8 {
                    continue;
                }
                let pdef_row = rec.u32(S::PredDef, pid);
                if pdef_row == NONE {
                    continue;
                }
                let pdef_hash = rec.def_hash(pdef_row);
                let Some(super_def) = self.def_for_hash(pdef_hash) else {
                    continue;
                };
                if super_def == cur {
                    continue;
                }
                let Some(pargs) = self.rec_args_for_def(rec_id, super_def, rec.u32(S::PredList, pid)) else {
                    continue;
                };
                if pargs.first().copied() != Some(self_param) {
                    continue;
                }
                let sargs: Vec<Ty> = pargs.iter().map(|&a| self.tys.subst(a, &cur_args)).collect();
                enqueue(super_def, sargs);
            }
        }
        out
    }

    pub fn ext_fn_bound(&mut self, def: u32, param_ty: Ty) -> Option<(crate::world::ClosureKind, Vec<Ty>, Ty)> {
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        if generics == NONE {
            return None;
        }
        let fn_h = self.ext.lang.get("fn").copied();
        let fn_mut_h = self.ext.lang.get("fn_mut").copied();
        let fn_once_h = self.ext.lang.get("fn_once").copied();
        let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
        let mut found: Option<(crate::world::ClosureKind, Vec<Ty>)> = None;
        let mut output: Option<Ty> = None;
        for item in preds {
            let (_, pid) = untag(item);
            let pid = pid as usize;
            let pkind = rec.u8(S::PredKind, pid);
            let pdef_row = rec.u32(S::PredDef, pid);
            if pdef_row == NONE {
                continue;
            }
            let pdef_hash = rec.def_hash(pdef_row);
            let plist = rec.u32(S::PredList, pid);
            if pkind == schema::Pred::Trait as u8 {
                let ck = if Some(pdef_hash) == fn_h {
                    Some(crate::world::ClosureKind::Fn)
                } else if Some(pdef_hash) == fn_mut_h {
                    Some(crate::world::ClosureKind::FnMut)
                } else if Some(pdef_hash) == fn_once_h {
                    Some(crate::world::ClosureKind::FnOnce)
                } else {
                    None
                };
                if let Some(ck) = ck
                    && let Some(args) = self.rec_args(rec_id, plist)
                    && args.len() >= 2
                    && args[0] == param_ty
                {
                    let inputs_tuple = args[1];
                    let inputs = if self.tys.kind(inputs_tuple) == K::Tuple {
                        self.tys.args_of(inputs_tuple).to_vec()
                    } else {
                        vec![inputs_tuple]
                    };
                    found = Some((ck, inputs));
                }
            } else if pkind == schema::Pred::Projection as u8
                && let Some(args) = self
                    .def_for_hash(pdef_hash)
                    .and_then(|adef| self.rec_alias_args(rec_id, adef, plist))
                    .or_else(|| self.rec_args(rec_id, plist))
                && args.first().copied() == Some(param_ty)
            {
                let (ttag, tid) = untag(rec.u32(S::PredTerm, pid));
                if ttag == TAG_TY
                    && let Some(tty) = self.rec_ty(rec_id, tid)
                {
                    output = Some(tty);
                }
            }
        }
        if let Some((ck, inputs)) = found {
            return Some((ck, inputs, output.unwrap_or(Tys::UNIT)));
        }
        self.load_ext_bounds_meta(def);
        if let Some(blist) = self.bounds.get(&def).cloned() {
            for (bty, trait_def, bargs) in blist {
                if bty != param_ty || bargs.is_empty() {
                    continue;
                }
                let th = self.def_hash.get(&trait_def).copied();
                let ck = if th == fn_h {
                    Some(crate::world::ClosureKind::Fn)
                } else if th == fn_mut_h {
                    Some(crate::world::ClosureKind::FnMut)
                } else if th == fn_once_h {
                    Some(crate::world::ClosureKind::FnOnce)
                } else {
                    None
                };
                if let Some(ck) = ck {
                    let inputs_tuple = bargs[0];
                    let inputs = if self.tys.kind(inputs_tuple) == K::Tuple {
                        self.tys.args_of(inputs_tuple).to_vec()
                    } else {
                        vec![inputs_tuple]
                    };
                    let out_ty = bargs
                        .get(1)
                        .copied()
                        .or_else(|| {
                            let out_sym = self.syms.get("Output")?;
                            self.proj_bounds
                                .get(&def)?
                                .iter()
                                .find_map(|&(pty, td, asym, eq)| (pty == param_ty && td == trait_def && asym == out_sym).then_some(eq))
                        })
                        .unwrap_or(Tys::UNIT);
                    return Some((ck, inputs, out_ty));
                }
            }
        }
        None
    }

    pub fn ext_def_projections(&mut self, def: u32) -> Rc<[DefProjection]> {
        self.sync_ext_caches();
        if let Some(cached) = self.ext.def_projs_cache.get(&def) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return Rc::from([]);
        };
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        if generics == NONE {
            let empty: Rc<[DefProjection]> = Rc::from([]);
            self.ext.def_projs_cache.insert(def, Rc::clone(&empty));
            return empty;
        }
        let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
        for item in preds {
            let (_, pid) = untag(item);
            let pid = pid as usize;
            if rec.u8(S::PredKind, pid) != schema::Pred::Projection as u8 {
                continue;
            }
            let assoc_row = rec.u32(S::PredDef, pid);
            let Some(assoc_def) = self.def_for_hash(rec.def_hash(assoc_row)) else {
                continue;
            };
            let trait_def = self.def_parent[assoc_def as usize];
            if trait_def == NONE {
                continue;
            }
            let Some(&trait_hash) = self.def_hash.get(&trait_def) else {
                continue;
            };
            let assoc_name = self.name(assoc_def).to_string();
            let Some(pred_args) = self.rec_alias_args(rec_id, assoc_def, rec.u32(S::PredList, pid)) else {
                continue;
            };
            let (ttag, tid) = untag(rec.u32(S::PredTerm, pid));
            if ttag != TAG_TY {
                continue;
            }
            let Some(term_ty) = self.rec_ty(rec_id, tid) else {
                continue;
            };
            out.push((trait_hash, assoc_name, pred_args, term_ty));
        }
        if out.is_empty() {
            self.load_ext_bounds_meta(def);
            if let Some(plist) = self.proj_bounds.get(&def).cloned() {
                for (pty, trait_def, asym, eq_ty) in plist {
                    if let Some(&trait_hash) = self.def_hash.get(&trait_def) {
                        let aname = self.syms.str(asym).to_string();
                        out.push((trait_hash, aname, vec![pty], eq_ty));
                    }
                }
            }
        }
        let rc: Rc<[DefProjection]> = Rc::from(out);
        self.ext.def_projs_cache.insert(def, Rc::clone(&rc));
        rc
    }

    fn ensure_nrx_meta_indexed(&mut self) {
        let total = self.ext.recs.len();
        if self.ext.nrx_meta_indexed_recs >= total {
            return;
        }
        for rec_id in self.ext.nrx_meta_indexed_recs..total {
            let rec = self.ext.recs[rec_id];
            if Self::is_sysroot_krate(rec.krate()) && rec.meta(schema::META_CFG_LIST).is_none() {
                continue;
            }
            let n = rec.rows(S::MonoDef);
            for row in 0..n {
                let sym = rec.str(rec.u32(S::MonoSymbol, row));
                let bytes = sym.as_bytes();
                if bytes.len() >= 9 && &bytes[..7] == b"__nr_m:" && bytes[8] == b':' {
                    let def_row = rec.u32(S::MonoDef, row);
                    if def_row != NONE {
                        Arc::make_mut(&mut self.ext.nrx_meta_by_def).insert((rec_id as u16, def_row, bytes[7]), row as u32);
                    }
                }
            }
        }
        self.ext.nrx_meta_indexed_recs = total;
    }

    pub fn preload_ext_opaque_meta(&mut self) {
        self.ensure_nrx_meta_indexed();
        let mut keys: Vec<(u16, u32, u8)> = self
            .ext
            .nrx_meta_by_def
            .keys()
            .filter_map(
                |&(rec_id, def_row, tag)| {
                    if tag == b'a' { Some((rec_id, def_row, tag)) } else { None }
                },
            )
            .collect();
        keys.sort_unstable();
        for (rec_id, def_row, tag) in keys {
            let hash = self.ext.recs[rec_id as usize].def_hash(def_row);
            if let Some(def) = self.def_for_hash(hash)
                && tag == b'a'
            {
                self.load_ext_async_meta(def);
            }
        }
    }

    fn nrx_meta_payload(&mut self, rec_id: u16, def_row: u32, tag: u8) -> Option<&'static str> {
        self.ensure_nrx_meta_indexed();
        let mono_row = *self.ext.nrx_meta_by_def.get(&(rec_id, def_row, tag))?;
        let rec = self.ext.recs[rec_id as usize];
        let sym = rec.str(rec.u32(S::MonoSymbol, mono_row as usize));
        let eq = sym.find('=')?;
        Some(&sym[eq + 1..])
    }

    fn nrx_rec_local_def(&mut self, rec_id: u16, rel_path: &str) -> Option<u32> {
        if !self.ext.nrx_rec_path_to_def.contains_key(&rec_id) {
            let rec = self.ext.recs[rec_id as usize];
            let krate = rec.krate();
            let prefix_len = krate.len() + 2;
            let n_defs = rec.rows(S::DefHash);
            let mut map: FastMap<Box<str>, u32> = FastMap::default();
            for row in 0..n_defs {
                let r = row as u32;
                if rec.def_flags(r) & schema::DEF_FOREIGN != 0 {
                    continue;
                }
                let path = rec.str(rec.u32(S::DefPath, row));
                if path.len() >= prefix_len && path.starts_with(krate) && path.as_bytes().get(krate.len()..prefix_len) == Some(b"::") {
                    map.entry(path[prefix_len..].into()).or_insert(r);
                } else if path == krate {
                    map.entry("".into()).or_insert(r);
                }
            }
            self.ext.nrx_rec_path_to_def.insert(rec_id, map);
        }
        let row = *self.ext.nrx_rec_path_to_def.get(&rec_id)?.get(rel_path)?;
        let hash = self.ext.recs[rec_id as usize].def_hash(row);
        self.def_for_hash(hash)
    }

    pub fn const_expr_for(&mut self, def: u32) -> Option<Ty> {
        if let Some(&expr) = self.const_exprs.get(&def) {
            return Some(expr);
        }
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        let payload = self.nrx_meta_payload(rec_id, row, b'e')?;
        let mut cur = NrxDec::new(payload.as_bytes());
        let expr = self.decode_nrx_ty(rec_id, &mut cur, 0)?;
        if !expr.is_scratch() {
            Arc::make_mut(&mut self.const_exprs).insert(def, expr);
        }
        Some(expr)
    }

    pub fn ext_const_val(&mut self, def: u32) -> Option<crate::world::ConstVal> {
        if let Some(val) = self.const_values.get(&def) {
            return Some(val.clone());
        }
        if self.ext.ext_const_miss.contains(&def) {
            return None;
        }
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        if let Some(payload) = self.nrx_meta_payload(rec_id, row, b'c') {
            let mut cur = NrxDec::new(payload.as_bytes());
            if let Some(v) = self.decode_nrx_const_val(rec_id, &mut cur, 0) {
                Arc::make_mut(&mut self.const_values).insert(def, v.clone());
                return Some(v);
            }
        }
        if let Some((mrec_id, mc_row)) = self.ext_const_mir(def) {
            let rec = self.ext.recs[mrec_id as usize];
            if rec.u8(S::McKind, mc_row as usize) == schema::MC_INDIRECT {
                let row = mc_row as usize;
                let ga = rec.u32(S::McA, row) as usize;
                if rec.u8(S::GaKind, ga) & 7 == schema::GA_MEMORY {
                    let alloc = rec.u32(S::GaA, ga) as usize;
                    if rec.csr(S::AllocProvStart, alloc).is_empty() {
                        let ty = self.rec_ty(mrec_id, rec.u32(S::McTy, row))?;
                        let layout = crate::layout::layout(self, ty).ok()?;
                        let len = usize::try_from(self.layouts[layout as usize].size).ok()?;
                        let bytes = rec.csr(S::AllocByteStart, alloc);
                        let start = bytes.start.checked_add(usize::try_from(rec.u128(S::McValue, row)).ok()?)?;
                        let end = start.checked_add(len)?;
                        if end <= bytes.end {
                            let data = (start..end).map(|at| rec.u8(S::AllocBytes, at)).collect();
                            let value = crate::world::ConstVal::RawBytes(data);
                            Arc::make_mut(&mut self.const_values).insert(def, value.clone());
                            return Some(value);
                        }
                    }
                }
            }
            if rec.u8(S::McKind, mc_row as usize) == schema::MC_INT {
                let raw = rec.u128(S::McValue, mc_row as usize);
                let cty = if self.def_ty[def as usize].is_none() {
                    self.rec_ty(mrec_id, rec.u32(S::McTy, mc_row as usize)).unwrap_or(Ty::NONE)
                } else {
                    self.def_ty[def as usize]
                };
                let v = if cty.is_none() {
                    crate::world::ConstVal::Int(raw)
                } else {
                    match self.tys.kind(cty) {
                        K::Bool => crate::world::ConstVal::Bool(raw != 0),
                        K::Char => crate::world::ConstVal::Char(raw as u32),
                        K::F32 => crate::world::ConstVal::Float((f32::from_bits(raw as u32) as f64).to_bits()),
                        K::F64 => crate::world::ConstVal::Float(raw as u64),
                        _ => crate::world::ConstVal::Int(raw),
                    }
                };
                Arc::make_mut(&mut self.const_values).insert(def, v.clone());
                return Some(v);
            }
        }
        self.ext.ext_const_miss.insert(def);
        None
    }

    fn ext_param_kinds_meta(&mut self, rec_id: u16, row: u32) -> Option<Vec<u8>> {
        let payload = self.nrx_meta_payload(rec_id, row, b'p')?;
        let mut out = Vec::with_capacity(payload.len());
        for b in payload.bytes() {
            out.push(match b {
                b'L' => schema::PARAM_LIFETIME,
                b'C' => schema::PARAM_CONST,
                _ => schema::PARAM_TYPE,
            });
        }
        Some(out)
    }

    fn ext_def_ty_meta(&mut self, rec_id: u16, row: u32) -> Option<Ty> {
        let payload = self.nrx_meta_payload(rec_id, row, b't')?;
        let mut cur = NrxDec::new(payload.as_bytes());
        self.decode_nrx_ty(rec_id, &mut cur, 0)
    }

    fn load_ext_adt_fields_meta(&mut self, def: u32, rec_id: u16, row: u32, is_enum: bool) -> bool {
        let Some(payload) = self.nrx_meta_payload(rec_id, row, b'f') else {
            return false;
        };
        let mut cur = NrxDec::new(payload.as_bytes());
        let Some(n_vars) = cur.read_u32() else {
            return false;
        };
        if !cur.eat(b'[') {
            return false;
        }
        let mut variants = Vec::with_capacity(n_vars as usize);
        for vi in 0..n_vars {
            if vi > 0 && !cur.eat(b',') {
                return false;
            }
            let Some(vdef) = self.decode_nrx_def_ref(rec_id, &mut cur) else {
                return false;
            };
            if !cur.eat(b',') {
                return false;
            }
            let Some(n_fields) = cur.read_u32() else {
                return false;
            };
            if !cur.eat(b'[') {
                return false;
            }
            let mut fields = Vec::with_capacity(n_fields as usize);
            for fi in 0..n_fields {
                if fi > 0 && !cur.eat(b',') {
                    return false;
                }
                let Some(fname) = cur.read_len_str() else {
                    return false;
                };
                if !cur.eat(b',') {
                    return false;
                }
                let Some(fty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                    return false;
                };
                let name = self.syms.intern(fname);
                fields.push(Field { name, ty: fty, def: NONE });
            }
            if !cur.eat(b']') {
                return false;
            }
            if is_enum {
                self.def_fields[vdef as usize] = fields;
                variants.push(vdef);
            } else {
                self.def_fields[def as usize] = fields;
            }
        }
        if !cur.eat(b']') {
            return false;
        }
        if is_enum && self.def_variants[def as usize].is_empty() {
            for (i, &v) in variants.iter().enumerate() {
                self.def_variant_idx.insert(v, i as u32);
            }
            self.def_variants[def as usize] = variants;
        }
        true
    }

    pub fn load_ext_opaque_meta(&mut self, def: u32) {
        if !self.ext.ext_opaque_loaded.insert(def) {
            return;
        }
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return;
        };
        let Some(payload) = self.nrx_meta_payload(rec_id, row, b'o') else {
            let rec = self.ext.recs[rec_id as usize];
            let bounds_list = rec.def_extra(row);
            let mut bounds: Vec<(u32, Vec<Ty>)> = Vec::new();
            let mut projs: Vec<(u32, u32, Ty)> = Vec::new();
            if bounds_list != 0 && bounds_list != NONE {
                let items: Vec<u32> = rec.list(bounds_list).collect();
                for item in items {
                    let (tag, pid) = untag(item);
                    if tag != schema::TAG_PRED {
                        continue;
                    }
                    let pid = pid as usize;
                    let pkind = rec.u8(S::PredKind, pid);
                    if pkind == schema::Pred::Trait as u8 {
                        let trow = rec.u32(S::PredDef, pid);
                        if let Some(tdef) = self.def_for_hash(rec.def_hash(trow)) {
                            let plist = rec.u32(S::PredList, pid);
                            let mut bargs = Vec::new();
                            if plist != 0
                                && let Some(pargs) = self.rec_args_for_def(rec_id, tdef, plist)
                            {
                                for arg in pargs.into_iter().skip(1) {
                                    if self.tys.kind(arg) != K::Region {
                                        bargs.push(arg);
                                    }
                                }
                            }
                            bounds.push((tdef, bargs));
                        }
                    } else if pkind == schema::Pred::Projection as u8 {
                        let arow = rec.u32(S::PredDef, pid);
                        if let Some(adef) = self.def_for_hash(rec.def_hash(arow)) {
                            let tdef = self.def_parent[adef as usize];
                            if tdef != NONE {
                                let (ttag, tid) = untag(rec.u32(S::PredTerm, pid));
                                if ttag == TAG_TY
                                    && let Some(eq_ty) = self.rec_ty(rec_id, tid)
                                {
                                    let asym = self.def_name[adef as usize];
                                    projs.push((tdef, asym, eq_ty));
                                }
                            }
                        }
                    }
                }
            }
            let ty_id = rec.def_type(row);
            let cty_opt = if ty_id != NONE { self.rec_ty(rec_id, ty_id) } else { None };
            if let Some(cty) = cty_opt
                && cty != Tys::ERROR
            {
                Arc::make_mut(&mut self.opaque_concrete).insert(def, cty);
            }
            if !bounds.is_empty() {
                Arc::make_mut(&mut self.opaque_bounds).insert(def, bounds);
            }
            if !projs.is_empty() {
                Arc::make_mut(&mut self.opaque_proj).insert(def, projs);
            }
            return;
        };
        let mut cur = NrxDec::new(payload.as_bytes());
        let first_byte = cur.next_byte();
        let concrete = match first_byte {
            Some(b'Y') => self.decode_nrx_ty(rec_id, &mut cur, 0),
            Some(b'N') => None,
            _ => return,
        };
        if !cur.eat(b';') {
            return;
        }
        let Some(nb) = cur.read_u32() else {
            return;
        };
        if !cur.eat(b'[') {
            return;
        }
        let mut bounds = Vec::with_capacity(nb as usize);
        for bi in 0..nb {
            if bi > 0 && !cur.eat(b',') {
                return;
            }
            let Some(tdef) = self.decode_nrx_def_ref(rec_id, &mut cur) else {
                return;
            };
            if !cur.eat(b'(') {
                return;
            }
            let Some(na) = cur.read_u32() else {
                return;
            };
            if !cur.eat(b':') {
                return;
            }
            let mut bargs = Vec::with_capacity(na as usize);
            for ai in 0..na {
                if ai > 0 && !cur.eat(b',') {
                    return;
                }
                let Some(arg) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                    return;
                };
                bargs.push(arg);
            }
            if !cur.eat(b')') {
                return;
            }
            bounds.push((tdef, bargs));
        }
        if !cur.eat(b']') || !cur.eat(b';') {
            return;
        }
        let Some(np) = cur.read_u32() else {
            return;
        };
        if !cur.eat(b'[') {
            return;
        }
        let mut projs = Vec::with_capacity(np as usize);
        for pi in 0..np {
            if pi > 0 && !cur.eat(b',') {
                return;
            }
            let Some(tdef) = self.decode_nrx_def_ref(rec_id, &mut cur) else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(aname) = cur.read_len_str() else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(eq_ty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                return;
            };
            let asym = self.syms.intern(aname);
            projs.push((tdef, asym, eq_ty));
        }
        if !cur.eat(b']') {
            return;
        }
        if let Some(cty) = concrete
            && !(self.tys.kind(cty) == K::Closure && self.closures[self.tys.a(cty) as usize].kind == crate::world::ClosureKind::Async)
        {
            Arc::make_mut(&mut self.opaque_concrete).insert(def, cty);
        }
        if !bounds.is_empty() {
            Arc::make_mut(&mut self.opaque_bounds).insert(def, bounds);
        }
        if !projs.is_empty() {
            Arc::make_mut(&mut self.opaque_proj).insert(def, projs);
        }
    }

    fn load_ext_async_meta(&mut self, def: u32) {
        if self.async_meta.contains_key(&def) {
            return;
        }
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return;
        };
        let Some(payload) = self.nrx_meta_payload(rec_id, row, b'a') else {
            return;
        };
        let parts: Vec<&str> = payload.split('~').collect();
        let mut pi = 0usize;
        let next_str = |p: &mut usize| -> Option<&str> {
            if *p < parts.len() {
                let s = parts[*p];
                *p += 1;
                Some(s)
            } else {
                None
            }
        };
        let next_u32 = |p: &mut usize| -> Option<u32> { next_str(p).and_then(|s| s.parse::<u32>().ok()) };
        let Some(param_count) = next_u32(&mut pi) else { return };
        let owner_def = {
            let Some(os) = next_str(&mut pi) else { return };
            let mut oc = NrxDec::new(os.as_bytes());
            match oc.peek_byte() {
                Some(b'h') => {
                    oc.pos += 1;
                    if let Some(hash) = oc.read_hex_u128_fixed() {
                        self.def_for_hash(hash).unwrap_or(def)
                    } else {
                        def
                    }
                }
                Some(b'l') => {
                    oc.pos += 1;
                    if let Some(rel) = oc.read_len_str() {
                        self.nrx_rec_local_def(rec_id, rel).unwrap_or(def)
                    } else {
                        def
                    }
                }
                _ => def,
            }
        };
        let Some(n_locals) = next_u32(&mut pi) else { return };
        let mut local_tys = Vec::with_capacity(n_locals as usize);
        for _ in 0..n_locals {
            let Some(s) = next_str(&mut pi) else { return };
            let mut cur = NrxDec::new(s.as_bytes());
            let Some(ty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                return;
            };
            local_tys.push(ty);
        }
        let Some(n_awaits) = next_u32(&mut pi) else { return };
        let mut awaits = Vec::with_capacity(n_awaits as usize);
        for _ in 0..n_awaits {
            let Some(fs) = next_str(&mut pi) else { return };
            let mut fc = NrxDec::new(fs.as_bytes());
            let Some(fut_ty) = self.decode_nrx_ty(rec_id, &mut fc, 0) else {
                return;
            };
            let Some(os) = next_str(&mut pi) else { return };
            let mut oc = NrxDec::new(os.as_bytes());
            let Some(out_ty) = self.decode_nrx_ty(rec_id, &mut oc, 0) else {
                return;
            };
            let Some(n_borrow) = next_u32(&mut pi) else { return };
            let mut borrowed = Vec::with_capacity(n_borrow as usize);
            for _ in 0..n_borrow {
                let Some(bs) = next_str(&mut pi) else { return };
                let mut bc = NrxDec::new(bs.as_bytes());
                let Some(bty) = self.decode_nrx_ty(rec_id, &mut bc, 0) else {
                    return;
                };
                borrowed.push((0u32, bty));
            }
            awaits.push(crate::world::AsyncAwaitMeta {
                expr: 0,
                inner: 0,
                fut_ty,
                out_ty,
                borrowed,
            });
        }
        let Some(n_extra) = next_u32(&mut pi) else { return };
        let mut extra_slots = Vec::with_capacity(n_extra as usize);
        for _ in 0..n_extra {
            let Some(es) = next_str(&mut pi) else { return };
            let mut ec = NrxDec::new(es.as_bytes());
            let Some(ety) = self.decode_nrx_ty(rec_id, &mut ec, 0) else {
                return;
            };
            extra_slots.push((0u32, ety));
        }
        let Some(outs) = next_str(&mut pi) else { return };
        let mut outc = NrxDec::new(outs.as_bytes());
        let Some(output_ty) = self.decode_nrx_ty(rec_id, &mut outc, 0) else {
            return;
        };
        let local_ids: Vec<u32> = (0..local_tys.len() as u32).collect();
        let meta = crate::world::AsyncBodyMeta {
            block_ord: next_u32(&mut pi),
            owner_def,
            body_node: 0,
            param_count: param_count as usize,
            local_tys,
            local_ids,
            awaits,
            extra_slots,
            output_ty,
        };
        std::sync::Arc::make_mut(&mut self.async_meta).insert(def, meta);
        if owner_def != def {
            std::sync::Arc::make_mut(&mut self.opaque_owner).insert(def, owner_def);
            if self.name(def).starts_with("__async_") {
                std::sync::Arc::make_mut(&mut self.async_opaque).insert(owner_def, def);
                std::sync::Arc::make_mut(&mut self.async_fns).insert(owner_def);
            }
        }
    }

    fn load_assoc_predicates(&mut self, def: u32, rec_id: u16, row: u32) {
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        if generics == NONE {
            return;
        }
        let mut bounds = Vec::new();
        for item in rec.list(rec.u32(S::GenPreds, generics as usize)) {
            let (tag, pred) = untag(item);
            let pred = pred as usize;
            if tag != schema::TAG_PRED
                || rec.u8(S::PredKind, pred) != schema::Pred::Trait as u8
                || rec.u32(S::PredTerm, pred) != schema::POLARITY_POSITIVE
            {
                continue;
            }
            let trait_row = rec.u32(S::PredDef, pred);
            if trait_row != NONE
                && let Some(bound) = self.def_for_hash(rec.def_hash(trait_row))
                && let Some(args) = self.rec_args_for_def(rec_id, bound, rec.u32(S::PredList, pred))
                && let &[subject, ref rest @ ..] = args.as_slice()
                && (subject == self.tys.param(0) || (self.tys.kind(subject) == K::Alias && self.tys.a(subject) == def))
            {
                bounds.push((subject, bound, rest.to_vec()));
            }
        }
        if !bounds.is_empty() {
            Arc::make_mut(&mut self.bounds).insert(def, bounds);
        }
    }

    pub fn load_ext_bounds_meta(&mut self, def: u32) {
        if !self.ext.ext_bounds_loaded.insert(def) {
            return;
        }
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return;
        };
        let Some(payload) = self.nrx_meta_payload(rec_id, row, b'b') else {
            if self.kind(def) == DefKind::AssocTy {
                self.load_assoc_predicates(def, rec_id, row);
            }
            return;
        };
        let mut cur = NrxDec::new(payload.as_bytes());
        let Some(nb) = cur.read_u32() else {
            return;
        };
        if !cur.eat(b'[') {
            return;
        }
        let mut blist = Vec::with_capacity(nb as usize);
        for bi in 0..nb {
            if bi > 0 && !cur.eat(b',') {
                return;
            }
            let Some(bty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(tdef) = self.decode_nrx_def_ref(rec_id, &mut cur) else {
                return;
            };
            if !cur.eat(b'(') {
                return;
            }
            let Some(na) = cur.read_u32() else {
                return;
            };
            if !cur.eat(b':') {
                return;
            }
            let mut bargs = Vec::with_capacity(na as usize);
            for ai in 0..na {
                if ai > 0 && !cur.eat(b',') {
                    return;
                }
                let Some(arg) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                    return;
                };
                bargs.push(arg);
            }
            if !cur.eat(b')') {
                return;
            }
            blist.push((bty, tdef, bargs));
        }
        if !cur.eat(b']') || !cur.eat(b';') {
            return;
        }
        let Some(np) = cur.read_u32() else {
            return;
        };
        if !cur.eat(b'[') {
            return;
        }
        let mut plist = Vec::with_capacity(np as usize);
        for pi in 0..np {
            if pi > 0 && !cur.eat(b',') {
                return;
            }
            let Some(pty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(tdef) = self.decode_nrx_def_ref(rec_id, &mut cur) else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(aname) = cur.read_len_str() else {
                return;
            };
            if !cur.eat(b',') {
                return;
            }
            let Some(eq_ty) = self.decode_nrx_ty(rec_id, &mut cur, 0) else {
                return;
            };
            let asym = self.syms.intern(aname);
            plist.push((pty, tdef, asym, eq_ty));
        }
        if !cur.eat(b']') {
            return;
        }
        if !blist.is_empty() {
            std::sync::Arc::make_mut(&mut self.bounds).insert(def, blist);
        }
        if !plist.is_empty() {
            std::sync::Arc::make_mut(&mut self.proj_bounds).insert(def, plist);
        }
    }

    fn decode_nrx_def_ref(&mut self, rec_id: u16, cur: &mut NrxDec<'_>) -> Option<u32> {
        match cur.next_byte()? {
            b'h' => {
                let hash = cur.read_hex_u128_fixed()?;
                self.def_for_hash(hash)
            }
            b'l' => {
                let rel = cur.read_len_str()?;
                self.nrx_rec_local_def(rec_id, rel)
            }
            _ => None,
        }
    }

    fn decode_nrx_ty(&mut self, rec_id: u16, cur: &mut NrxDec<'_>, depth: u8) -> Option<Ty> {
        if depth > 32 {
            return None;
        }
        match cur.next_byte()? {
            b'b' => Some(Tys::BOOL),
            b'c' => Some(Tys::CHAR),
            b'S' => Some(Tys::STR),
            b'!' => Some(Tys::NEVER),
            b'g' => Some(Tys::REGION),
            b'E' => Some(Tys::ERROR),
            b's' => match cur.next_byte()? {
                b'0' => Some(Tys::prim(K::Isize)),
                b'1' => Some(Tys::prim(K::I8)),
                b'2' => Some(Tys::prim(K::I16)),
                b'3' => Some(Tys::prim(K::I32)),
                b'4' => Some(Tys::prim(K::I64)),
                b'5' => Some(Tys::prim(K::I128)),
                _ => None,
            },
            b'u' => match cur.next_byte()? {
                b'0' => Some(Tys::prim(K::Usize)),
                b'1' => Some(Tys::prim(K::U8)),
                b'2' => Some(Tys::prim(K::U16)),
                b'3' => Some(Tys::prim(K::U32)),
                b'4' => Some(Tys::prim(K::U64)),
                b'5' => Some(Tys::prim(K::U128)),
                _ => None,
            },
            b'f' => match cur.next_byte()? {
                b'1' => Some(Tys::prim(K::F32)),
                b'2' => Some(Tys::prim(K::F64)),
                _ => None,
            },
            b'&' => {
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.reference(inner, false))
            }
            b'm' => {
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.reference(inner, true))
            }
            b'*' => {
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.ptr(inner, false))
            }
            b'M' => {
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.ptr(inner, true))
            }
            b'[' => {
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                if !cur.eat(b']') {
                    return None;
                }
                Some(self.tys.slice(inner))
            }
            b'a' => {
                let len = cur.read_u32()?;
                if !cur.eat(b';') {
                    return None;
                }
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.array(inner, len))
            }
            b'A' => {
                let len_ty = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                if !cur.eat(b';') {
                    return None;
                }
                let inner = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                Some(self.tys.array_const(inner, len_ty))
            }
            b'(' => {
                let n = cur.read_u32()?;
                if !cur.eat(b':') {
                    return None;
                }
                let mut elems = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    elems.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b')') {
                    return None;
                }
                Some(self.tys.tuple(&elems))
            }
            tag @ (b'd' | b'F' | b'q') => {
                let def = self.decode_nrx_def_ref(rec_id, cur)?;
                if !cur.eat(b'(') {
                    return None;
                }
                let n = cur.read_u32()?;
                if !cur.eat(b':') {
                    return None;
                }
                let mut args = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    args.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b')') {
                    return None;
                }
                Some(match tag {
                    b'd' => self.tys.adt(def, &args),
                    b'F' => self.tys.fn_def(def, &args),
                    _ => self.tys.intern(K::Alias, def, 0, &args),
                })
            }
            b'P' => {
                let flags = cur.read_u32()?;
                if !cur.eat(b'(') {
                    return None;
                }
                let n = cur.read_u32()?;
                if !cur.eat(b':') {
                    return None;
                }
                let mut args = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    args.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b')') {
                    return None;
                }
                Some(self.tys.fn_ptr(&args, flags))
            }
            b'p' => {
                let idx = cur.read_u32()?;
                if !cur.eat(b';') {
                    return None;
                }
                Some(self.tys.param(idx))
            }
            b'k' => {
                let val = cur.read_u128()?;
                if !cur.eat(b';') {
                    return None;
                }
                Some(self.tys.const_int_u128(val))
            }
            b'Z' | b'Y' | b'W' => {
                let tag = cur.bytes[cur.pos - 1];
                let (op, extra) = if tag == b'Y' {
                    (crate::ty::CONST_OP_ASSOC, self.decode_nrx_def_ref(rec_id, cur)?)
                } else if tag == b'W' {
                    let s = cur.read_len_str()?;
                    (crate::ty::CONST_OP_ASSOC_NAME, self.syms.intern(s))
                } else {
                    let op = cur.read_u32()?;
                    if !cur.eat(b':') {
                        return None;
                    }
                    let extra = cur.read_u32()?;
                    (op, extra)
                };
                if !cur.eat(b'(') {
                    return None;
                }
                let n = cur.read_u32()? as usize;
                if !cur.eat(b':') {
                    return None;
                }
                let mut args = Vec::with_capacity(n);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    args.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b')') {
                    return None;
                }
                Some(self.tys.const_expr(op, extra, &args))
            }
            b'x' => {
                let def = self.decode_nrx_def_ref(rec_id, cur)?;
                Some(self.tys.intern(K::Foreign, def, 0, &[]))
            }
            b'D' => {
                if !cur.eat(b'(') {
                    return None;
                }
                let n = cur.read_u32()?;
                if !cur.eat(b':') {
                    return None;
                }
                let mut preds = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    let pkind = cur.read_u32()? as u8;
                    if !cur.eat(b',') {
                        return None;
                    }
                    let pdef_hash = match cur.peek_byte()? {
                        b'z' => {
                            cur.pos += 1;
                            0u128
                        }
                        b'h' => {
                            cur.pos += 1;
                            cur.read_hex_u128_fixed()?
                        }
                        b'l' => {
                            cur.pos += 1;
                            let rel = cur.read_len_str()?;
                            let d = self.nrx_rec_local_def(rec_id, rel)?;
                            self.def_hash.get(&d).copied().unwrap_or(d as u128)
                        }
                        _ => return None,
                    };
                    if !cur.eat(b'(') {
                        return None;
                    }
                    let na = cur.read_u32()?;
                    if !cur.eat(b':') {
                        return None;
                    }
                    let mut pargs = Vec::with_capacity(na as usize);
                    for ai in 0..na {
                        if ai > 0 && !cur.eat(b',') {
                            return None;
                        }
                        pargs.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                    }
                    if !cur.eat(b')') {
                        return None;
                    }
                    let term = match cur.next_byte()? {
                        b'Y' => Some(self.decode_nrx_ty(rec_id, cur, depth + 1)?),
                        b'N' => None,
                        _ => return None,
                    };
                    preds.push((pkind, pdef_hash, pargs, term));
                }
                if !cur.eat(b')') {
                    return None;
                }
                Some(self.intern_dyn(preds))
            }
            b'L' => {
                let kind_code = cur.read_u32()?;
                let ckind = match kind_code {
                    0 => crate::world::ClosureKind::Fn,
                    1 => crate::world::ClosureKind::FnMut,
                    2 => crate::world::ClosureKind::FnOnce,
                    3 | 4 => crate::world::ClosureKind::Async,
                    _ => return None,
                };
                if !cur.eat(b',') {
                    return None;
                }
                let parent_rel = cur.read_len_str()?;
                if !cur.eat(b',') {
                    return None;
                }
                let local_ord = cur.read_u32()?;
                if !cur.eat(b',') {
                    return None;
                }
                let n_caps = cur.read_u32()?;
                if !cur.eat(b'[') {
                    return None;
                }
                let mut captures = Vec::with_capacity(n_caps as usize);
                for ci in 0..n_caps {
                    if ci > 0 && !cur.eat(b',') {
                        return None;
                    }
                    let mcode = cur.read_u32()?;
                    let mode = match mcode {
                        0 => crate::world::CaptureMode::ByValue,
                        1 => crate::world::CaptureMode::ByRef,
                        _ => crate::world::CaptureMode::ByMutRef,
                    };
                    if !cur.eat(b',') {
                        return None;
                    }
                    let cap_ty = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                    captures.push(crate::world::ClosureCapture {
                        local: ci,
                        mode,
                        ty: cap_ty,
                    });
                }
                if !cur.eat(b']') || !cur.eat(b',') {
                    return None;
                }
                let n_params = cur.read_u32()?;
                if !cur.eat(b'[') {
                    return None;
                }
                let mut params = Vec::with_capacity(n_params as usize);
                for pi in 0..n_params {
                    if pi > 0 && !cur.eat(b',') {
                        return None;
                    }
                    params.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b']') || !cur.eat(b',') {
                    return None;
                }
                let ret = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                if !cur.eat(b'(') {
                    return None;
                }
                let n_cargs = cur.read_u32()?;
                if !cur.eat(b':') {
                    return None;
                }
                let mut cargs = Vec::with_capacity(n_cargs as usize);
                for ai in 0..n_cargs {
                    if ai > 0 && !cur.eat(b',') {
                        return None;
                    }
                    cargs.push(self.decode_nrx_ty(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b')') {
                    return None;
                }
                let frame = if kind_code == 4 {
                    let count = |c: &mut NrxDec<'_>| {
                        let n = c.read_u32()?;
                        (c.eat(b':') && n as usize <= c.bytes.len() - c.pos).then_some(n)
                    };
                    let locals = count(cur)?;
                    let local_tys = (0..locals)
                        .map(|_| self.decode_nrx_ty(rec_id, cur, depth + 1))
                        .collect::<Option<Vec<_>>>()?;
                    let mut awaits = Vec::new();
                    for _ in 0..count(cur)? {
                        let mut borrowed = Vec::new();
                        for _ in 0..count(cur)? {
                            borrowed.push((0, self.decode_nrx_ty(rec_id, cur, depth + 1)?));
                        }
                        awaits.push(crate::world::AsyncAwaitMeta {
                            expr: 0,
                            inner: 0,
                            fut_ty: self.decode_nrx_ty(rec_id, cur, depth + 1)?,
                            out_ty: self.decode_nrx_ty(rec_id, cur, depth + 1)?,
                            borrowed,
                        });
                    }
                    let mut extra_slots = Vec::new();
                    for _ in 0..count(cur)? {
                        extra_slots.push((0, self.decode_nrx_ty(rec_id, cur, depth + 1)?));
                    }
                    Some(crate::world::AsyncBodyMeta {
                        block_ord: Some(local_ord),
                        owner_def: self.nrx_rec_local_def(rec_id, parent_rel)?,
                        body_node: 0,
                        param_count: captures.len(),
                        local_tys,
                        local_ids: (0..locals).collect(),
                        awaits,
                        extra_slots,
                        output_ty: ret,
                    })
                } else {
                    None
                };
                let krate = self.ext.recs[rec_id as usize].krate();
                let sym = format!("__nr_oc_{krate}::{parent_rel}::{local_ord}");
                let cid = if let Some(&existing) = self.ext.ext_closure_by_sym.get(sym.as_str()) {
                    existing
                } else {
                    let id = self.closures.len() as u32;
                    self.closures.push(crate::world::ClosureInfo {
                        parent_def: NONE,
                        node: NONE,
                        kind: ckind,
                        is_move: true,
                        captures,
                        params,
                        ret,
                        body: NONE,
                        param_nodes: Vec::new(),
                    });
                    Arc::make_mut(&mut self.extern_closure_symbols).insert(id, sym.clone());
                    self.ext.ext_closure_by_sym.insert(sym.into(), id);
                    id
                };
                if let Some(frame) = frame {
                    Arc::make_mut(&mut self.async_block_meta).entry(cid).or_insert(frame);
                }
                Some(self.tys.closure(cid, &cargs))
            }
            _ => None,
        }
    }

    fn decode_nrx_const_val(&mut self, rec_id: u16, cur: &mut NrxDec<'_>, depth: u8) -> Option<crate::world::ConstVal> {
        use crate::world::{ConstVal, StdInitKind};
        if depth > 32 {
            return None;
        }
        match cur.next_byte()? {
            b'I' => {
                let v = cur.read_hex_u128_until(b';')?;
                Some(ConstVal::Int(v))
            }
            b'F' => {
                let v = cur.read_hex_u128_until(b';')?;
                Some(ConstVal::Float(v as u64))
            }
            b'B' => match cur.next_byte()? {
                b'0' => Some(ConstVal::Bool(false)),
                b'1' => Some(ConstVal::Bool(true)),
                _ => None,
            },
            b'C' => {
                let v = cur.read_hex_u128_until(b';')?;
                Some(ConstVal::Char(v as u32))
            }
            b'S' => {
                let bytes = cur.read_len_hex_bytes()?;
                Some(ConstVal::Str(String::from_utf8(bytes).ok()?))
            }
            b'Y' => Some(ConstVal::Bytes(cur.read_len_hex_bytes()?)),
            b'W' => Some(ConstVal::RawBytes(cur.read_len_hex_bytes()?)),
            b'A' => {
                let n = cur.read_u32()?;
                if !cur.eat(b'[') {
                    return None;
                }
                let mut out = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    out.push(self.decode_nrx_const_val(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b']') {
                    return None;
                }
                Some(ConstVal::Array(out))
            }
            b'P' => {
                let count = cur.read_u32()? as usize;
                if !cur.eat(b';') {
                    return None;
                }
                let elem = self.decode_nrx_const_val(rec_id, cur, depth + 1)?;
                Some(ConstVal::Repeat(Box::new(elem), count))
            }
            b'T' => {
                let n = cur.read_u32()?;
                if !cur.eat(b'[') {
                    return None;
                }
                let mut out = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    out.push(self.decode_nrx_const_val(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b']') {
                    return None;
                }
                Some(ConstVal::Tuple(out))
            }
            b'K' => {
                let def = self.decode_nrx_def_ref(rec_id, cur)?;
                if !cur.eat(b',') {
                    return None;
                }
                let n = cur.read_u32()?;
                if !cur.eat(b'[') {
                    return None;
                }
                let mut fields = Vec::with_capacity(n as usize);
                for i in 0..n {
                    if i > 0 && !cur.eat(b',') {
                        return None;
                    }
                    fields.push(self.decode_nrx_const_val(rec_id, cur, depth + 1)?);
                }
                if !cur.eat(b']') {
                    return None;
                }
                if self.kind(def) == DefKind::Variant {
                    let parent = self.def_parent[def as usize];
                    if parent != NONE {
                        self.load_adt(parent);
                    }
                } else {
                    self.load_adt(def);
                }
                Some(ConstVal::Struct(def, fields))
            }
            b'R' => Some(ConstVal::Ref(Box::new(self.decode_nrx_const_val(rec_id, cur, depth + 1)?))),
            b'D' => {
                let field = cur.read_u32()?;
                if !cur.eat(b';') {
                    return None;
                }
                Some(ConstVal::FieldAddr(
                    Box::new(self.decode_nrx_const_val(rec_id, cur, depth + 1)?),
                    field,
                ))
            }
            b'G' => Some(ConstVal::StaticRef(self.decode_nrx_def_ref(rec_id, cur)?)),
            b'Z' => match cur.next_byte()? {
                b'0' => Some(ConstVal::StdInit(StdInitKind::Once)),
                b'1' => Some(ConstVal::StdInit(StdInitKind::OnceLock)),
                b'2' => Some(ConstVal::StdInit(StdInitKind::Mutex(Box::new(self.decode_nrx_const_val(
                    rec_id,
                    cur,
                    depth + 1,
                )?)))),
                b'3' => Some(ConstVal::StdInit(StdInitKind::RwLock(Box::new(self.decode_nrx_const_val(
                    rec_id,
                    cur,
                    depth + 1,
                )?)))),
                b'4' => Some(ConstVal::StdInit(StdInitKind::VecEmpty)),
                b'5' => Some(ConstVal::StdInit(StdInitKind::BTreeMapEmpty)),
                _ => None,
            },
            b'H' => {
                let ty = self.decode_nrx_ty(rec_id, cur, depth + 1)?;
                (self.tys.kind(ty) == K::FnDef).then_some(ConstVal::Function(ty))
            }
            b'X' => Some(ConstVal::Uninit),
            _ => None,
        }
    }

    pub fn ext_def_ty(&mut self, def: u32) -> Ty {
        let ty = self.def_ty[def as usize];
        if !ty.is_none() {
            return ty;
        }
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return Ty::NONE;
        };
        let rec = self.ext.recs[rec_id as usize];
        if let Some(meta_ty) = self.ext_def_ty_meta(rec_id, row) {
            self.def_ty[def as usize] = meta_ty;
            return meta_ty;
        }
        let ty_id = rec.def_type(row);
        if ty_id == NONE {
            return Ty::NONE;
        }
        let ty = self.rec_ty(rec_id, ty_id).unwrap_or(Ty::NONE);
        self.def_ty[def as usize] = ty;
        ty
    }

    pub fn simple_key(&self, ty: Ty) -> Option<u128> {
        let tag = |code: u128, extra: u128| schema::SIMPLE_TAG | (code << 64) | extra;
        let kind = self.tys.kind(ty);
        Some(match kind {
            K::Adt => *self.def_hash.get(&self.tys.a(ty))?,
            K::Bool => tag(1, 0),
            K::Char => tag(2, 0),
            k if k.is_signed() => tag(3, int_code(k)),
            k if k.is_int() => tag(4, int_code(k)),
            K::F32 => tag(5, 1),
            K::F64 => tag(5, 2),
            K::Str => tag(6, 0),
            K::Array | K::ArrayConst => tag(7, 0),
            K::Slice => tag(9, 0),
            K::Ptr => tag(10, 0),
            K::PtrMut => tag(10, 1),
            K::Ref => tag(11, 0),
            K::RefMut => tag(11, 1),
            K::FnPtr => tag(12, self.tys.args_of(ty).len() as u128),
            K::Dyn => {
                let dyn_id = self.tys.a(ty);
                let principal = self.dyn_principal_predicate(dyn_id).map(|(_, hash, _, _)| *hash);
                match principal {
                    Some(h) => tag(14, h as u64 as u128),
                    None => tag(15, 0),
                }
            }
            K::Never => tag(16, 0),
            K::Tuple => tag(17, self.tys.args_of(ty).len() as u128),
            _ => return None,
        })
    }

    pub fn ext_methods_sym(&mut self, ty: Ty, name_sym: u32, want_self: bool) -> Rc<[(u32, Ty)]> {
        self.sync_ext_caches();
        let Some(key) = self.simple_key(ty) else {
            return Rc::from([]);
        };
        let cache_key = (key, name_sym, want_self);
        if let Some(cached) = self.ext.ext_methods_cache.get(&cache_key) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        let impls = self.inherent_rows(key);
        for &(rec_id, row) in impls.iter() {
            let rec = self.ext.recs[rec_id as usize];
            let assoc = rec.u32(S::ImplAssoc, row as usize);
            for item in rec.list(assoc) {
                let item = item as usize;
                if rec.u8(S::AssocKind, item) != schema::ASSOC_FN || rec.str(rec.u32(S::AssocName, item)) != self.syms.str(name_sym) {
                    continue;
                }
                let has_self = rec.u8(S::AssocFlags, item) & schema::ASSOC_HAS_SELF != 0;
                if has_self != want_self {
                    continue;
                }
                let Some(def) = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, item))) else {
                    continue;
                };
                let Some(self_ty) = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row as usize)) else {
                    continue;
                };
                self.def_has_self.set(def, has_self);
                out.push((def, self_ty));
            }
        }
        let rc: Rc<[(u32, Ty)]> = Rc::from(out);
        self.ext.ext_methods_cache.insert(cache_key, Rc::clone(&rc));
        rc
    }

    pub fn ext_methods(&mut self, ty: Ty, name: &str, want_self: bool) -> Rc<[(u32, Ty)]> {
        let name_sym = self.syms.intern(name);
        self.ext_methods_sym(ty, name_sym, want_self)
    }

    pub fn ext_assoc_consts(&mut self, ty: Ty, name: &str) -> Vec<(u32, Ty)> {
        let mut out = Vec::new();
        let Some(key) = self.simple_key(ty) else {
            return out;
        };
        let impls = self.inherent_rows(key);
        for &(rec_id, row) in impls.iter() {
            let rec = self.ext.recs[rec_id as usize];
            let assoc = rec.u32(S::ImplAssoc, row as usize);
            let items: Vec<u32> = rec.list(assoc).collect();
            for item in items {
                let item = item as usize;
                if rec.u8(S::AssocKind, item) != schema::ASSOC_CONST || rec.str(rec.u32(S::AssocName, item)) != name {
                    continue;
                }
                let Some(def) = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, item))) else {
                    continue;
                };
                let Some(self_ty) = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row as usize)) else {
                    continue;
                };
                out.push((def, self_ty));
            }
        }
        out
    }

    pub fn ext_const_mir(&self, def: u32) -> Option<(u16, u32)> {
        if !matches!(self.kind(def), DefKind::Const | DefKind::AssocConst) {
            return None;
        }
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        let rec = self.ext.recs[rec_id as usize];
        let extra = rec.def_extra(row);
        (extra != NONE && (extra as usize) < rec.rows(S::McKind)).then_some((rec_id, extra))
    }

    pub fn trait_candidates(&mut self, ty: Ty, name: &str, trait_filter: Option<u128>) -> Rc<[TraitCandidate]> {
        let found = self.trait_candidates_keyed(ty, name, trait_filter, false);
        if !found.is_empty() || trait_filter.is_none() {
            return found;
        }
        self.trait_candidates_keyed(ty, name, trait_filter, true)
    }

    pub(crate) fn imported_blanket(&mut self, trait_def: u32) -> Option<(u32, Ty)> {
        let hash = *self.def_hash.get(&trait_def)?;
        let rows = self.blanket_rows(hash);
        let &[(rec, row)] = rows.as_ref() else {
            return None;
        };
        let bound = self.impl_self_and_args(rec, row)?;
        self.load_ext_bounds_meta(bound.0);
        Some((bound.0, bound.1))
    }

    fn blanket_rows(&mut self, trait_hash: u128) -> Rc<[(u16, u32)]> {
        if let Some(cached) = self.ext.blanket_cache.get(&trait_hash) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        for (id, rec) in self.ext.recs.iter().enumerate() {
            for order in rec.trait_impls(trait_hash) {
                let row = rec.u32(S::ImplOrder, order);
                if rec.u128(S::ImplSimple, row as usize) == 0 && rec.def_flags(rec.u32(S::ImplDef, row as usize)) & schema::DEF_FOREIGN == 0
                {
                    out.push((id as u16, row));
                }
            }
        }
        let rc: Rc<[(u16, u32)]> = Rc::from(out);
        self.ext.blanket_cache.insert(trait_hash, Rc::clone(&rc));
        rc
    }

    pub(crate) fn trait_candidates_keyed(&mut self, ty: Ty, name: &str, trait_filter: Option<u128>, blanket: bool) -> Rc<[TraitCandidate]> {
        self.trait_candidates_for_kind(ty, name, trait_filter, blanket, schema::ASSOC_FN)
    }

    pub(crate) fn trait_candidates_for_kind(
        &mut self,
        ty: Ty,
        name: &str,
        trait_filter: Option<u128>,
        blanket: bool,
        assoc_kind: u8,
    ) -> Rc<[TraitCandidate]> {
        self.sync_ext_caches();
        let simple_key = if blanket {
            if trait_filter.is_none() {
                return Rc::from([]);
            }
            0
        } else {
            let Some(key) = self.simple_key(ty) else {
                return Rc::from([]);
            };
            key
        };
        let name_sym = self.syms.intern(name);
        let cache_key = (simple_key, name_sym, trait_filter, blanket, assoc_kind);
        if let Some(cached) = self.ext.trait_cand_cache.get(&cache_key) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        let trait_filter_lo = trait_filter.map(|f| f as u64);
        let (blanket_rc, self_pool, s, e) = if blanket {
            (Some(self.blanket_rows(trait_filter.unwrap())), None, 0, 0)
        } else {
            let (pool, s, e) = self.trait_impl_rows_by_self_slice(simple_key);
            (None, Some(pool), s, e)
        };
        let count = if let Some(ref b) = blanket_rc { b.len() } else { e - s };
        for idx in 0..count {
            let (rec_id, row) = if let Some(ref b) = blanket_rc {
                b[idx]
            } else {
                let (th, r_id, r) = self_pool.as_ref().unwrap()[s + idx];
                if trait_filter_lo.is_some_and(|f| f != th) {
                    continue;
                }
                (r_id, r)
            };
            let rec = self.ext.recs[rec_id as usize];
            let row = row as usize;
            if rec.u32(S::ImplFlags, row) & schema::IMPL_NEGATIVE != 0 {
                continue;
            }
            let trait_row = rec.u32(S::ImplTrait, row);
            let trait_hash = rec.def_hash(trait_row);
            if trait_filter.is_some_and(|filter| filter != trait_hash) {
                continue;
            }
            let mut item = None;
            for assoc in rec.list(rec.u32(S::ImplAssoc, row)) {
                let assoc = assoc as usize;
                if rec.u8(S::AssocKind, assoc) == assoc_kind && rec.str(rec.u32(S::AssocName, assoc)) == name {
                    item = Some((rec.def_hash(rec.u32(S::AssocDef, assoc)), rec.u8(S::AssocFlags, assoc)));
                }
            }
            let Some(trait_def) = self.def_for_hash(trait_hash) else { continue };
            let default = if item.is_none() {
                if assoc_kind == schema::ASSOC_CONST {
                    self.trait_assoc_const(trait_def, name).map(|d| (d, false))
                } else {
                    self.trait_item(trait_def, name)
                }
            } else {
                None
            };
            if item.is_none() && default.is_none() {
                continue;
            }
            let impl_def_hash = rec.def_hash(rec.u32(S::ImplDef, row));
            let Some(impl_def) = self.def_for_hash(impl_def_hash) else {
                continue;
            };
            let Some(self_ty) = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row)) else {
                continue;
            };
            let Some(trait_args) = self.rec_args_for_def(rec_id, trait_def, rec.u32(S::ImplList, row)) else {
                continue;
            };
            let (method, has_self) = match item {
                Some((hash, flags)) => match self.def_for_hash(hash) {
                    Some(def) => (def, flags & schema::ASSOC_HAS_SELF != 0),
                    None => continue,
                },
                None => default.expect("default trait item"),
            };
            if assoc_kind == schema::ASSOC_FN {
                self.def_has_self.set(method, has_self);
            }
            out.push(TraitCandidate {
                impl_rec: (rec_id, row as u32),
                impl_def,
                trait_def,
                method,
                self_ty,
                trait_args,
                from_trait: item.is_none(),
            });
        }
        let rc: Rc<[TraitCandidate]> = Rc::from(out);
        self.ext.trait_cand_cache.insert(cache_key, Rc::clone(&rc));
        rc
    }

    pub fn is_display_fmt_method(&mut self, def: u32) -> bool {
        self.is_fmt_trait_method(def, "core::fmt::Display")
    }

    pub fn is_debug_fmt_method(&mut self, def: u32) -> bool {
        self.is_fmt_trait_method(def, "core::fmt::Debug")
    }

    fn is_fmt_trait_method(&mut self, def: u32, trait_path: &str) -> bool {
        if self.name(def) != "fmt" {
            return false;
        }
        let Some(tdef_want) = self.path_def(trait_path) else {
            return false;
        };
        if self.def_parent[def as usize] == tdef_want {
            return true;
        }
        if let Some(&(rec_id, row)) = self.ext.def_src.get(&def) {
            let rec = self.ext.recs[rec_id as usize];
            let parent_row = rec.def_parent(row);
            if parent_row != NONE {
                let impl_row = rec.def_extra(parent_row);
                if impl_row != NONE && (impl_row as usize) < rec.rows(S::ImplTrait) {
                    let t_row = rec.u32(S::ImplTrait, impl_row as usize);
                    if t_row != NONE && self.def_for_hash(rec.def_hash(t_row)) == Some(tdef_want) {
                        return true;
                    }
                }
            }
        }
        let parent = self.def_parent[def as usize];
        if parent != NONE
            && let Some(&(td, _)) = self.impl_trait.get(&parent)
        {
            return td == tdef_want;
        }
        false
    }

    pub fn trait_assoc_ty(&mut self, trait_def: u32, name: &str) -> Option<u32> {
        let name_sym = self.syms.intern(name);
        if let Some(&d) = self.trait_items.get(&(trait_def, name_sym))
            && self.kind(d) == DefKind::AssocTy
        {
            return Some(d);
        }
        let &(rec_id, row) = self.ext.def_src.get(&trait_def)?;
        let rec = self.ext.recs[rec_id as usize];
        let trait_row = rec.def_extra(row);
        if trait_row == NONE || trait_row as usize >= rec.rows(S::TraitDef) {
            return None;
        }
        for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
            let assoc = assoc as usize;
            if rec.u8(S::AssocKind, assoc) == schema::ASSOC_TYPE && rec.str(rec.u32(S::AssocName, assoc)) == name {
                let def = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, assoc)))?;
                return Some(def);
            }
        }
        None
    }

    pub fn trait_assoc_const(&mut self, trait_def: u32, name: &str) -> Option<u32> {
        let name_sym = self.syms.intern(name);
        if let Some(&d) = self.trait_items.get(&(trait_def, name_sym))
            && self.kind(d) == DefKind::AssocConst
        {
            return Some(d);
        }
        let &(rec_id, row) = self.ext.def_src.get(&trait_def)?;
        let rec = self.ext.recs[rec_id as usize];
        let trait_row = rec.def_extra(row);
        if trait_row == NONE || trait_row as usize >= rec.rows(S::TraitDef) {
            return None;
        }
        for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
            let assoc = assoc as usize;
            if rec.u8(S::AssocKind, assoc) == schema::ASSOC_CONST && rec.str(rec.u32(S::AssocName, assoc)) == name {
                let def = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, assoc)))?;
                return Some(def);
            }
        }
        None
    }

    pub fn trait_item(&mut self, trait_def: u32, name: &str) -> Option<(u32, bool)> {
        self.sync_ext_caches();
        let name_sym = self.syms.intern(name);
        if let Some(&cached) = self.ext.trait_item_cache.get(&(trait_def, name_sym)) {
            return cached;
        }
        let res = (|| {
            let &(rec_id, row) = self.ext.def_src.get(&trait_def)?;
            let rec = self.ext.recs[rec_id as usize];
            let trait_row = rec.def_extra(row);
            if trait_row == NONE || trait_row as usize >= rec.rows(S::TraitDef) {
                return None;
            }
            for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
                let assoc = assoc as usize;
                if rec.u8(S::AssocKind, assoc) == schema::ASSOC_FN && rec.str(rec.u32(S::AssocName, assoc)) == name {
                    let flags = rec.u8(S::AssocFlags, assoc);
                    if flags & schema::ASSOC_HAS_VALUE == 0
                        && Self::is_sysroot_krate(rec.krate())
                        && rec.meta(schema::META_CFG_LIST).is_none()
                    {
                        return None;
                    }
                    let def = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, assoc)))?;
                    let has_self = flags & schema::ASSOC_HAS_SELF != 0;
                    self.def_has_self.set(def, has_self);
                    return Some((def, has_self));
                }
            }
            None
        })();
        self.ext.trait_item_cache.insert((trait_def, name_sym), res);
        res
    }

    pub(crate) fn standalone_path_view(&self, ty: Ty) -> Option<(u32, Ty)> {
        if self.tys.kind(ty) != K::Adt {
            return None;
        }
        let def = self.tys.a(ty);
        if !self.path_eq(def, "crate::__sa_rt::std::path::PathBuf") {
            return None;
        }
        let name = self.syms.get("as_path")?;
        let method = *self.inherent.get(&def)?.iter().find_map(|&imp| self.impl_items.get(&(imp, name)))?;
        let sig = self.def_ty[method as usize];
        if sig.is_none() || self.tys.kind(sig) != K::FnPtr {
            return None;
        }
        let &[input, output] = self.tys.args_of(sig) else { return None };
        if self.tys.kind(input) != K::Ref || self.tys.inner(input) != ty || self.tys.kind(output) != K::Ref {
            return None;
        }
        let target = self.tys.inner(output);
        (self.tys.kind(target) == K::Adt && self.path_eq(self.tys.a(target), "crate::__sa_rt::std::path::Path")).then_some((method, target))
    }

    pub fn deref_target(&mut self, ty: Ty) -> Option<(Ty, bool)> {
        let kind = self.tys.kind(ty);
        if kind.is_ref() {
            return Some((self.tys.inner(ty), false));
        }
        if kind != K::Adt {
            return None;
        }
        if self.ext.recs.is_empty() {
            return self.standalone_path_view(ty).map(|(_, target)| (target, true));
        }
        let cacheable = !ty.is_scratch() && !self.tys.has_infer(ty);
        if cacheable {
            self.sync_ext_caches();
            if let Some(&cached) = self.ext.deref_cache.get(&ty) {
                return cached;
            }
        }
        let res = self.deref_target_uncached(ty);
        if cacheable && !res.is_some_and(|(t, _)| t.is_scratch() || self.tys.has_infer(t)) {
            self.ext.deref_cache.insert(ty, res);
        }
        res
    }

    fn deref_target_uncached(&mut self, ty: Ty) -> Option<(Ty, bool)> {
        let def = self.tys.a(ty);
        if self.def_hash.get(&def).copied() == self.ext.lang.get("owned_box").copied() && self.def_hash.contains_key(&def) {
            return Some((self.tys.arg(ty, 0), false));
        }
        let deref_trait = *self.ext.lang.get("deref")?;
        if let Some(deref_def) = self.def_for_hash(deref_trait) {
            let target_sym = self.syms.intern("Target");
            for &imp in &*self.trait_impls_for_owned(deref_def, ty) {
                let Some(&impl_self) = self.impl_self.get(&imp) else {
                    continue;
                };
                let mut binds = Vec::new();
                if !self.match_ty(impl_self, ty, &mut binds) {
                    continue;
                }
                if let Some(&assoc) = self.impl_items.get(&(imp, target_sym)) {
                    let target = self.def_ty[assoc as usize];
                    if !target.is_none() {
                        let count = self.def_params[imp as usize] as usize;
                        let kinds = self.param_kinds(imp).unwrap_or_default();
                        binds.resize(count.max(binds.len()), Ty::NONE);
                        for (index, bind) in binds.iter_mut().enumerate() {
                            if bind.is_none() && (kinds.is_empty() || kinds.get(index) == Some(&schema::PARAM_LIFETIME)) {
                                *bind = Tys::REGION;
                            }
                        }
                        if !binds.iter().any(|b| b.is_none()) {
                            return Some((self.tys.subst(target, &binds), true));
                        }
                    }
                }
            }
        }
        let candidates = self.trait_candidates(ty, "deref", Some(deref_trait));
        let mut found = None;
        for candidate in candidates.iter() {
            let mut binds = Vec::new();
            if !self.match_ty(candidate.self_ty, ty, &mut binds) {
                continue;
            }
            if found.is_some() {
                return None;
            }
            let (rec_id, row) = candidate.impl_rec;
            let rec = self.ext.recs[rec_id as usize];
            let mut target = None;
            for assoc in rec.list(rec.u32(S::ImplAssoc, row as usize)).collect::<Vec<_>>() {
                let assoc = assoc as usize;
                if rec.u8(S::AssocKind, assoc) == schema::ASSOC_TYPE && rec.str(rec.u32(S::AssocName, assoc)) == "Target" {
                    let ty_id = rec.def_type(rec.u32(S::AssocDef, assoc));
                    if ty_id != NONE {
                        target = self.rec_ty(rec_id, ty_id);
                    }
                }
            }
            let target = target?;
            let count = self.def_params[candidate.impl_def as usize] as usize;
            let kinds = self.param_kinds(candidate.impl_def).unwrap_or_default();
            binds.resize(count.max(binds.len()), Ty::NONE);
            for (index, bind) in binds.iter_mut().enumerate() {
                if bind.is_none() && kinds.get(index) == Some(&schema::PARAM_LIFETIME) {
                    *bind = Tys::REGION;
                }
            }
            if binds.iter().any(|bind| bind.is_none()) {
                return None;
            }
            found = Some(self.tys.subst(target, &binds));
        }
        found.map(|target| (target, true))
    }

    pub fn impl_assoc_type(&mut self, impl_rec: (u16, u32), name: &str, binds: &[Ty]) -> Option<Ty> {
        let (rec_id, row) = impl_rec;
        let rec = self.ext.recs[rec_id as usize];
        let mut value = None;
        for assoc in rec.list(rec.u32(S::ImplAssoc, row as usize)).collect::<Vec<_>>() {
            let assoc = assoc as usize;
            if rec.u8(S::AssocKind, assoc) == schema::ASSOC_TYPE && rec.str(rec.u32(S::AssocName, assoc)) == name {
                let assoc_row = rec.u32(S::AssocDef, assoc);
                if let Some(meta_ty) = self.ext_def_ty_meta(rec_id, assoc_row) {
                    value = Some(meta_ty);
                } else {
                    let ty_id = rec.def_type(assoc_row);
                    if ty_id != NONE {
                        value = self.rec_ty(rec_id, ty_id);
                    }
                }
            }
        }
        let value = value?;
        Some(self.tys.subst(value, binds))
    }

    pub fn normalize_assoc(&mut self, assoc: u32, args: &[Ty]) -> Option<Ty> {
        let trait_def = self.def_parent[assoc as usize];
        if trait_def == NONE || self.kind(trait_def) != DefKind::Trait {
            return None;
        }
        let raw_self = *args.first()?;
        let self_ty = if (self.tys.kind(raw_self) == K::Alias
            && (!self.tys.has_param(raw_self) || self.kind(self.tys.a(raw_self)) == DefKind::TyAlias))
            || (self.tys.kind(raw_self) == K::Adt && self.kind(self.tys.a(raw_self)) == DefKind::TyAlias)
        {
            self.normalize_deep(raw_self)
        } else {
            raw_self
        };
        if self.tys.kind(self_ty) == K::Dyn {
            let key = self.def_hash.get(&assoc).copied().unwrap_or(assoc as u128);
            if let Some(predicates) = self.dyn_preds_of(self.tys.a(self_ty))
                && let Some(term) = predicates.iter().find_map(|(kind, hash, inputs, term)| {
                    (*kind == 1 && *hash == key && inputs.as_slice() == &args[1..])
                        .then_some(*term)
                        .flatten()
                })
            {
                return Some(term);
            }
        }
        let has_local_impls = !self.def_hash.contains_key(&trait_def)
            || self.trait_impls_non_adt.contains_key(&trait_def)
            || self.trait_impls.contains_key(&trait_def);
        if has_local_impls {
            let assoc_sym = self.def_name[assoc as usize];
            let mut local_specific = None;
            let mut local_blanket = None;
            let own_count = self.def_params[assoc as usize].saturating_sub(self.def_params[trait_def as usize]) as usize;
            let (trait_args, assoc_args) = args.split_at(args.len().checked_sub(own_count)?);
            for &imp in &*self.trait_impls_for_owned(trait_def, self_ty) {
                let Some(impl_self) = self.impl_self.get(&imp).copied() else {
                    continue;
                };
                let mut binds = Vec::new();
                if !self.match_ty(impl_self, self_ty, &mut binds) {
                    continue;
                }
                let mut impl_args = self.impl_trait.get(&imp).map(|(_, a)| a.clone()).unwrap_or_default();
                if impl_args.is_empty() && trait_args.len() == 2 && self.trait_defaults_rhs_to_self(trait_def) {
                    impl_args.push(impl_self);
                }
                if impl_args.len() + 1 != trait_args.len()
                    || !impl_args
                        .iter()
                        .zip(&trait_args[1..])
                        .all(|(a, b)| self.match_impl_trait_arg(*a, *b, &mut binds))
                {
                    continue;
                }
                if let Some(subst) = self.local_assoc_value(imp, assoc_sym, binds, assoc_args) {
                    if self.tys.kind(impl_self) == K::Param {
                        local_blanket = Some(subst);
                    } else {
                        local_specific = Some(subst);
                    }
                }
            }
            if let Some(found) = local_specific.or(local_blanket) {
                let orig = self.tys.intern(K::Alias, assoc, 0, args);
                let value = self.normalize_deep(found);
                if value != orig {
                    return Some(value);
                }
            }
        }
        let trait_hash = *self.def_hash.get(&trait_def)?;
        let name = self.name(assoc).to_string();
        if name == "Output" && Some(trait_hash) == self.ext.lang.get("fn_once").copied() {
            let mut f = self_ty;
            while self.tys.kind(f).is_ref() {
                f = self.tys.inner(f);
            }
            match self.tys.kind(f) {
                K::FnDef => {
                    let def = self.tys.a(f);
                    let fargs = self.tys.args_of(f).to_vec();
                    let sig = self.ext_def_ty(def);
                    if !sig.is_none()
                        && self.tys.kind(sig) == K::FnPtr
                        && let Some(&ret) = self.tys.args_of(sig).last()
                    {
                        let ret = self.tys.subst(ret, &fargs);
                        return Some(self.normalize_deep(ret));
                    }
                }
                K::FnPtr => {
                    if let Some(&ret) = self.tys.args_of(f).last() {
                        return Some(self.normalize_deep(ret));
                    }
                }
                K::Closure => {
                    let id = self.tys.a(f) as usize;
                    let cargs = self.tys.args_of(f).to_vec();
                    if let Some(c) = self.closures.get(id) {
                        let ret = self.tys.subst(c.ret, &cargs);
                        return Some(self.normalize_deep(ret));
                    }
                }
                _ => {}
            }
        }
        let value = self.normalize_with(trait_hash, self_ty, &args[1..], &name)?;
        let orig = self.tys.intern(K::Alias, assoc, 0, args);
        let value = self.normalize_deep(value);
        if value == orig {
            return None;
        }
        Some(value)
    }

    fn trait_method_opaque_impl_ty(&mut self, opaque: u32, args: &[Ty]) -> Option<Ty> {
        let method = match self.opaque_owner.get(&opaque) {
            Some(&owner) => owner,
            None => {
                let parent = self.def_parent[opaque as usize];
                if parent == NONE || !self.ext.def_src.contains_key(&opaque) {
                    return None;
                }
                parent
            }
        };
        let trait_def = self.def_parent[method as usize];
        if trait_def == NONE || self.kind(trait_def) != DefKind::Trait {
            return None;
        }
        let declared = self.ext_def_ty(method);
        if declared.is_none() || self.tys.kind(declared) != K::FnPtr {
            return None;
        }
        let ret = *self.tys.args_of(declared).last()?;
        if self.tys.kind(ret) != K::Adt || self.tys.a(ret) != opaque {
            return None;
        }
        if args.iter().any(|&arg| self.tys.has_infer(arg) || self.tys.has_param(arg)) {
            return None;
        }
        let (implementation, impl_args) = self.resolve_trait_call(method, args)?;
        if implementation == method {
            return None;
        }
        let sig = self.ext_def_ty(implementation);
        if sig.is_none() || self.tys.kind(sig) != K::FnPtr {
            return None;
        }
        let output = *self.tys.args_of(sig).last()?;
        Some(self.subst_ty(output, &impl_args))
    }

    pub fn normalize_deep(&mut self, ty: Ty) -> Ty {
        self.normalize_deep_inner(ty, 0)
    }

    fn normalize_deep_inner(&mut self, ty: Ty, depth: u32) -> Ty {
        if depth > 48 || !self.tys.has_alias_or_opaque(ty) {
            return ty;
        }
        let kind = self.tys.kind(ty);
        match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old = self.tys.inner(ty);
                let inner = self.normalize_deep_inner(old, depth + 1);
                if inner == old {
                    return ty;
                }
                let b = self.tys.b(ty);
                self.tys.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.tys.inner(ty);
                let old_len = Ty(self.tys.b(ty));
                let inner = self.normalize_deep_inner(old_inner, depth + 1);
                let len = self.normalize_deep_inner(old_len, depth + 1);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.tys.array_const(inner, len)
            }
            K::ConstExpr => {
                let (op, extra) = (self.tys.a(ty), self.tys.b(ty));
                let orig = self.tys.args_small(ty);
                let mut norm_args = Vec::with_capacity(orig.len());
                let mut changed = false;
                for &arg in orig.iter() {
                    let na = self.normalize_deep_inner(arg, depth + 1);
                    changed |= na != arg;
                    norm_args.push(na);
                }
                if matches!(op, crate::ty::CONST_OP_ASSOC | crate::ty::CONST_OP_ASSOC_NAME)
                    && let Some(&recv) = norm_args.first()
                    && self.tys.kind(recv) != K::Param
                    && let Some(folded) = self.normalize_assoc_const(op, extra, recv)
                    && folded != ty
                {
                    return self.normalize_deep_inner(folded, depth + 1);
                }
                if !changed {
                    return ty;
                }
                self.tys.const_expr(op, extra, &norm_args)
            }
            K::Tuple | K::Adt | K::FnDef | K::FnPtr | K::Closure | K::Alias => {
                let (a, b) = (self.tys.a(ty), self.tys.b(ty));
                let orig = self.tys.args_small(ty);
                let count = orig.len();
                let mut stack_buf = [Ty::NONE; 8];
                let mut heap_buf = Vec::new();
                let mut changed = false;
                let norm_args: &[Ty] = if count <= 8 {
                    for i in 0..count {
                        let na = self.normalize_deep_inner(orig[i], depth + 1);
                        changed |= na != orig[i];
                        stack_buf[i] = na;
                    }
                    &stack_buf[..count]
                } else {
                    heap_buf.reserve(count);
                    for &arg in orig.iter() {
                        let na = self.normalize_deep_inner(arg, depth + 1);
                        changed |= na != arg;
                        heap_buf.push(na);
                    }
                    &heap_buf
                };
                if kind == K::Adt {
                    if self.kind(a) == DefKind::Opaque && !self.opaque_concrete.contains_key(&a) && self.ext.def_src.contains_key(&a) {
                        self.load_ext_opaque_meta(a);
                    }
                    if let Some(&concrete) = self.opaque_concrete.get(&a) {
                        let sub = self.subst_ty(concrete, norm_args);
                        if sub != ty {
                            return self.normalize_deep_inner(sub, depth + 1);
                        }
                    }
                    if self.kind(a) == DefKind::TyAlias {
                        let aliased = if self.def_ty[a as usize].is_none() {
                            self.ext_def_ty(a)
                        } else {
                            self.def_ty[a as usize]
                        };
                        if !aliased.is_none() && aliased != Tys::ERROR {
                            let sub = self.subst_ty(aliased, norm_args);
                            if sub != ty && (!self.tys.has_param(sub) || self.tys.has_param(ty)) {
                                return self.normalize_deep_inner(sub, depth + 1);
                            }
                        }
                    }
                    if self.kind(a) == DefKind::Opaque
                        && let Some(sub) = self.trait_method_opaque_impl_ty(a, norm_args)
                        && sub != ty
                    {
                        return self.normalize_deep_inner(sub, depth + 1);
                    }
                }
                let rebuilt = if changed { self.tys.intern(kind, a, b, norm_args) } else { ty };
                if kind == K::Alias {
                    if self.kind(a) == DefKind::TyAlias {
                        let aliased = if self.def_ty[a as usize].is_none() {
                            self.ext_def_ty(a)
                        } else {
                            self.def_ty[a as usize]
                        };
                        if !aliased.is_none() && aliased != Tys::ERROR {
                            let sub = self.subst_ty(aliased, norm_args);
                            if sub != rebuilt && (!self.tys.has_param(sub) || self.tys.has_param(rebuilt)) {
                                return self.normalize_deep_inner(sub, depth + 1);
                            }
                        }
                    }
                    if !self.tys.has_param(rebuilt) {
                        if let Some(norm) = self.normalize_assoc(a, norm_args)
                            && norm != rebuilt
                        {
                            return self.normalize_deep_inner(norm, depth + 1);
                        }
                        return rebuilt;
                    }
                }
                rebuilt
            }
            _ => ty,
        }
    }

    fn const_val_to_ty(&mut self, val: &crate::world::ConstVal) -> Option<Ty> {
        match val {
            crate::world::ConstVal::Int(v) => Some(self.tys.const_int_u128(*v)),
            crate::world::ConstVal::Bool(b) => Some(self.tys.const_int(u32::from(*b))),
            crate::world::ConstVal::Char(c) => Some(self.tys.const_int(*c)),
            _ => None,
        }
    }

    fn normalize_assoc_const(&mut self, op: u32, extra: u32, recv: Ty) -> Option<Ty> {
        let (trait_filter, sym) = if op == crate::ty::CONST_OP_ASSOC {
            if (extra as usize) >= self.def_kind.len() {
                return None;
            }
            let parent = self.def_parent[extra as usize];
            let sym = self.def_name[extra as usize];
            let tf = (parent != NONE && self.kind(parent) == DefKind::Trait).then_some(parent);
            if tf.is_none() {
                if let Some(val) = self.const_values.get(&extra).cloned().or_else(|| self.ext_const_val(extra))
                    && let Some(ty) = self.const_val_to_ty(&val)
                {
                    return Some(ty);
                }
                if let Some(&expr_ty) = self.const_exprs.get(&extra) {
                    if parent != NONE
                        && let Some(&imp_self) = self.impl_self.get(&parent)
                    {
                        if imp_self == recv {
                            return Some(expr_ty);
                        }
                        let mut binds = Vec::new();
                        if self.match_ty(imp_self, recv, &mut binds) {
                            return Some(self.subst_ty(expr_ty, &binds));
                        }
                    }
                    if !self.tys.has_param(expr_ty) {
                        return Some(expr_ty);
                    }
                }
            }
            (tf, sym)
        } else {
            (None, extra)
        };
        if trait_filter.is_none()
            && let Some((_, val)) = crate::collect::prim_assoc_const(self.tys.kind(recv), self.syms.str(sym))
            && let Some(ty) = self.const_val_to_ty(&val)
        {
            return Some(ty);
        }
        let mut impls: Vec<u32> = if let Some(td) = trait_filter {
            self.trait_impls.get(&td).cloned().unwrap_or_default()
        } else {
            let mut list = Vec::new();
            if self.tys.kind(recv) == K::Adt
                && let Some(inh) = self.inherent.get(&self.tys.a(recv))
            {
                list.extend_from_slice(inh);
            }
            let mut rest: Vec<u32> = self.impl_self.keys().copied().collect();
            rest.sort_unstable();
            list.extend(rest);
            list
        };
        impls.sort_unstable();
        impls.dedup();
        for imp in impls {
            let Some(&item) = self.impl_items.get(&(imp, sym)) else {
                continue;
            };
            if self.kind(item) != DefKind::AssocConst {
                continue;
            }
            let Some(&imp_self) = self.impl_self.get(&imp) else {
                continue;
            };
            let mut binds = Vec::new();
            if imp_self != recv && !self.match_ty(imp_self, recv, &mut binds) {
                continue;
            }
            if !self.tys.has_param(imp_self)
                && let Some(val) = self.const_values.get(&item).cloned().or_else(|| self.ext_const_val(item))
                && let Some(ty) = self.const_val_to_ty(&val)
            {
                return Some(ty);
            }
            if let Some(&expr_ty) = self.const_exprs.get(&item) {
                return Some(self.subst_ty(expr_ty, &binds));
            }
        }
        if op == crate::ty::CONST_OP_ASSOC {
            if trait_filter.is_some()
                && self.ext.def_src.contains_key(&extra)
                && let Some((item, args)) = self.resolve_trait_call(extra, &[recv])
                && item != extra
            {
                if let Some(value) = self.ext_const_val(item) {
                    return self.const_val_to_ty(&value);
                }
                if let Some(expr) = self.const_expr_for(item) {
                    return Some(self.subst_ty(expr, &args));
                }
            }
            if let Some(val) = self.const_values.get(&extra).cloned().or_else(|| self.ext_const_val(extra))
                && let Some(ty) = self.const_val_to_ty(&val)
            {
                return Some(ty);
            }
            if let Some(&expr_ty) = self.const_exprs.get(&extra)
                && !self.tys.has_param(expr_ty)
            {
                return Some(expr_ty);
            }
        }
        None
    }

    pub fn index_output(&mut self, base: Ty, index: Ty) -> Option<Ty> {
        let trait_hash = *self.ext.lang.get("index")?;
        let output = self.normalize_with(trait_hash, base, &[index], "Output")?;
        let output = self.normalize_deep(output);
        if self.tys.kind(output) == K::Alias || self.tys.has_param(output) {
            return None;
        }
        Some(output)
    }

    pub fn trait_hash_of(&mut self, path: &str) -> Option<u128> {
        let def = self.path_def(path)?;
        self.def_hash.get(&def).copied()
    }

    pub fn for_types(&mut self, iter_ty: Ty) -> Option<(Ty, Ty)> {
        let into_iterator = self.trait_hash_of("core::iter::IntoIterator")?;
        let iterator = *self.ext.lang.get("iterator")?;
        let into_iter = self.normalize(into_iterator, iter_ty, "IntoIter")?;
        let into_iter = self.normalize_deep(into_iter);
        let item = self.normalize(iterator, into_iter, "Item")?;
        let item = self.normalize_deep(item);
        Some((into_iter, item))
    }

    pub fn normalize(&mut self, trait_hash: u128, ty: Ty, assoc: &str) -> Option<Ty> {
        self.normalize_with(trait_hash, ty, &[], assoc)
    }

    pub fn normalize_with(&mut self, trait_hash: u128, ty: Ty, trait_args: &[Ty], assoc: &str) -> Option<Ty> {
        let ty = if (self.tys.kind(ty) == K::Alias && (!self.tys.has_param(ty) || self.kind(self.tys.a(ty)) == DefKind::TyAlias))
            || (self.tys.kind(ty) == K::Adt && self.kind(self.tys.a(ty)) == DefKind::TyAlias)
        {
            self.normalize_deep(ty)
        } else {
            ty
        };
        if trait_args.is_empty() && !ty.is_scratch() && !self.tys.has_infer(ty) {
            self.sync_ext_caches();
            let assoc_sym = self.syms.intern(assoc);
            let cache_key = (trait_hash, ty, assoc_sym);
            if let Some(&cached) = self.ext.assoc_cache.get(&cache_key) {
                return cached;
            }
            let res = self.normalize_with_uncached(trait_hash, ty, trait_args, assoc);
            if !res.is_some_and(|t| t.is_scratch() || self.tys.has_infer(t)) {
                self.ext.assoc_cache.insert(cache_key, res);
            }
            return res;
        }
        self.normalize_with_uncached(trait_hash, ty, trait_args, assoc)
    }

    pub fn poll_fn_return(&mut self, callable: Ty) -> Option<Ty> {
        match self.tys.kind(callable) {
            K::FnPtr => self.tys.args_of(callable).last().copied(),
            K::Closure | K::FnDef => {
                let def = self.tys.a(callable);
                let ret = if self.tys.kind(callable) == K::Closure {
                    self.closures.get(def as usize)?.ret
                } else {
                    let sig = self.ext_def_ty(def);
                    if sig.is_none() || self.tys.kind(sig) != K::FnPtr {
                        return None;
                    }
                    *self.tys.args_of(sig).last()?
                };
                let args = self.tys.args_small(callable);
                Some(self.subst_ty(ret, &args))
            }
            _ => None,
        }
    }

    fn normalize_with_uncached(&mut self, trait_hash: u128, ty: Ty, trait_args: &[Ty], assoc: &str) -> Option<Ty> {
        thread_local! {
            static NORM_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = NORM_DEPTH.with(|c| c.get());
        if d > 48 || self.tys.kind(ty).is_infer() {
            return None;
        }
        NORM_DEPTH.with(|c| c.set(d + 1));
        let res = self.normalize_with_uncached_body(trait_hash, ty, trait_args, assoc);
        NORM_DEPTH.with(|c| c.set(d));
        res
    }

    fn normalize_with_uncached_body(&mut self, trait_hash: u128, ty: Ty, trait_args: &[Ty], assoc: &str) -> Option<Ty> {
        if self.tys.kind(ty) == K::Dyn {
            let dyn_id = self.tys.a(ty);
            if assoc == "Output"
                && self.ext.lang.get("fn_once").copied() == Some(trait_hash)
                && let Some((_, _, out)) = self.dyn_fn_sig(dyn_id)
            {
                return Some(out);
            }
            if let Some(preds) = self.dyn_preds_of(dyn_id).map(|p| p.to_vec()) {
                let assoc_sym = self.syms.intern(assoc);
                let target_assoc = self
                    .def_for_hash(trait_hash)
                    .and_then(|td| self.trait_assoc_def(td, assoc))
                    .and_then(|ad| self.def_hash.get(&ad).copied());
                for (pkind, pdef_hash, _, term) in &preds {
                    if *pkind == 1
                        && let Some(tty) = *term
                        && (target_assoc == Some(*pdef_hash)
                            || *pdef_hash == assoc_sym as u128
                            || self.def_for_hash(*pdef_hash).is_some_and(|ad| self.name(ad) == assoc))
                    {
                        return Some(tty);
                    }
                }
            }
            let is_into_iter = self.ext.lang.get("into_iter").copied() == Some(trait_hash)
                || self.trait_hash_of("core::iter::IntoIterator") == Some(trait_hash);
            if is_into_iter
                && let Some((principal, _)) = self.dyn_principal_trait(dyn_id)
                && let Some(iter_hash) = self.ext.lang.get("iterator").copied()
                && self.def_hash.get(&principal).copied() == Some(iter_hash)
            {
                if assoc == "IntoIter" {
                    return Some(ty);
                }
                if assoc == "Item" {
                    return self.normalize_with_uncached(iter_hash, ty, &[], "Item");
                }
            }
        }
        if self.tys.kind(ty) == K::Closure {
            let cid = self.tys.a(ty) as usize;
            if cid < self.closures.len() && self.closures[cid].kind == crate::world::ClosureKind::Async {
                let is_future = self.ext.lang.get("future_trait").copied() == Some(trait_hash)
                    || self.trait_hash_of("core::future::future::Future") == Some(trait_hash)
                    || self.trait_hash_of("core::future::Future") == Some(trait_hash);
                let is_into_future = self.ext.lang.get("into_future").copied() == Some(trait_hash)
                    || self.trait_hash_of("core::future::into_future::IntoFuture") == Some(trait_hash)
                    || self.trait_hash_of("core::future::IntoFuture") == Some(trait_hash);
                if (is_future || is_into_future) && assoc == "Output" {
                    let cargs = self.tys.args_of(ty).to_vec();
                    let ret = self.closures[cid].ret;
                    return Some(self.tys.subst(ret, &cargs));
                }
                if is_into_future && assoc == "IntoFuture" {
                    return Some(ty);
                }
            }
        }
        if self.tys.kind(ty) == K::Adt {
            let def = self.tys.a(ty);
            let is_future = self.ext.lang.get("future_trait").copied() == Some(trait_hash)
                || self.trait_hash_of("core::future::future::Future") == Some(trait_hash)
                || self.trait_hash_of("core::future::Future") == Some(trait_hash);
            let is_into_future = self.ext.lang.get("into_future").copied() == Some(trait_hash)
                || self.trait_hash_of("core::future::into_future::IntoFuture") == Some(trait_hash)
                || self.trait_hash_of("core::future::IntoFuture") == Some(trait_hash);
            if is_future || is_into_future {
                if self.tys.coroutine_defs.contains(&def) {
                    if assoc == "Output" {
                        let cargs = self.tys.args_of(ty);
                        if cargs.len() >= 2 {
                            return Some(cargs[cargs.len() - 2]);
                        }
                    }
                    if is_into_future && assoc == "IntoFuture" {
                        return Some(ty);
                    }
                }
                let p = self.path_small(def);
                if p == "core::future::ready::Ready" && !self.tys.args_of(ty).is_empty() {
                    if assoc == "Output" {
                        return Some(self.tys.arg(ty, 0));
                    }
                    if is_into_future && assoc == "IntoFuture" {
                        return Some(ty);
                    }
                }
                if p == "core::future::poll_fn::PollFn" && !self.tys.args_of(ty).is_empty() {
                    if assoc == "Output" {
                        let f_ty = self.normalize_deep(self.tys.arg(ty, 0));
                        if let Some(r) = self.poll_fn_return(f_ty) {
                            let r = self.normalize_deep(r);
                            if self.tys.kind(r) == K::Adt
                                && self.path_small(self.tys.a(r)) == "core::task::poll::Poll"
                                && !self.tys.args_of(r).is_empty()
                            {
                                return Some(self.tys.arg(r, 0));
                            }
                        }
                    }
                    if is_into_future && assoc == "IntoFuture" {
                        return Some(ty);
                    }
                }
                if p.ends_with("::Pin") && self.tys.args_of(ty).len() == 1 {
                    let inner = self.normalize_deep(self.tys.arg(ty, 0));
                    let target = if self.tys.kind(inner).is_ref() {
                        Some(self.normalize_deep(self.tys.inner(inner)))
                    } else if self.tys.kind(inner) == K::Adt
                        && self.lang_def("owned_box") == Some(self.tys.a(inner))
                        && !self.tys.args_of(inner).is_empty()
                    {
                        Some(self.normalize_deep(self.tys.arg(inner, 0)))
                    } else {
                        None
                    };
                    if let Some(target) = target {
                        if assoc == "Output"
                            && let Some(out) = self.normalize_with(trait_hash, target, &[], "Output")
                        {
                            return Some(out);
                        }
                        if is_into_future && assoc == "IntoFuture" {
                            return Some(ty);
                        }
                    }
                }
                if self.lang_def("owned_box") == Some(def) && !self.tys.args_of(ty).is_empty() {
                    let target = self.normalize_deep(self.tys.arg(ty, 0));
                    if assoc == "Output"
                        && let Some(out) = self.normalize_with(trait_hash, target, &[], "Output")
                    {
                        return Some(out);
                    }
                    if is_into_future && assoc == "IntoFuture" {
                        return Some(ty);
                    }
                }
            }
            if self.kind(def) == DefKind::Opaque {
                self.load_ext_opaque_meta(def);
                let oargs = self.tys.args_of(ty).to_vec();
                let assoc_sym = self.syms.intern(assoc);
                if let Some(trait_def) = self.def_for_hash(trait_hash) {
                    if let Some(projs) = self.opaque_proj.get(&def).cloned() {
                        for (td, asym, eq_ty) in &projs {
                            if *asym == assoc_sym && (*td == trait_def || self.supertraits(*td, &[]).iter().any(|(st, _)| *st == trait_def))
                            {
                                return Some(self.subst_ty(*eq_ty, &oargs));
                            }
                        }
                    }
                    let is_into_future = self.ext.lang.get("into_future").copied() == Some(trait_hash)
                        || self.path(trait_def) == "core::future::into_future::IntoFuture"
                        || self.path(trait_def) == "core::future::IntoFuture";
                    if is_into_future {
                        let fut_def = self
                            .lang_def("future_trait")
                            .or_else(|| self.path_def("core::future::future::Future"))
                            .or_else(|| self.path_def("core::future::Future"));
                        let has_fut =
                            fut_def.is_some_and(|fd| self.opaque_bounds.get(&def).is_some_and(|b| b.iter().any(|(td, _)| *td == fd)));
                        if has_fut {
                            if assoc == "IntoFuture" {
                                return Some(ty);
                            }
                            if assoc == "Output"
                                && let Some(fd) = fut_def
                                && let Some(projs) = self.opaque_proj.get(&def).cloned()
                            {
                                for (td, asym, eq_ty) in &projs {
                                    if *td == fd && *asym == assoc_sym {
                                        return Some(self.tys.subst(*eq_ty, &oargs));
                                    }
                                }
                            }
                        }
                    }
                    let is_into_iter = self.path(trait_def) == "core::iter::traits::collect::IntoIterator"
                        || self.trait_hash_of("core::iter::IntoIterator") == Some(trait_hash);
                    if is_into_iter {
                        let iter_def = self.ext.lang.get("iterator").copied().and_then(|h| self.def_for_hash(h));
                        let has_iter = iter_def.is_some_and(|id| {
                            self.opaque_bounds.get(&def).cloned().is_some_and(|b| {
                                b.iter()
                                    .any(|(td, _)| *td == id || self.supertraits(*td, &[]).iter().any(|(st, _)| *st == id))
                            })
                        });
                        if has_iter {
                            if assoc == "IntoIter" {
                                return Some(ty);
                            }
                            if assoc == "Item"
                                && let Some(id) = iter_def
                                && let Some(projs) = self.opaque_proj.get(&def).cloned()
                            {
                                for (td, asym, eq_ty) in &projs {
                                    if *asym == assoc_sym && (*td == id || self.supertraits(*td, &[]).iter().any(|(st, _)| *st == id)) {
                                        return Some(self.tys.subst(*eq_ty, &oargs));
                                    }
                                }
                            }
                        }
                    }
                }
                if is_future || is_into_future {
                    if !self.async_meta.contains_key(&def) && self.ext.def_src.contains_key(&def) {
                        self.load_ext_async_meta(def);
                    }
                    if let Some(meta) = self.async_meta.get(&def) {
                        if is_into_future && assoc == "IntoFuture" {
                            return Some(ty);
                        }
                        if assoc == "Output" {
                            let raw_out = meta.output_ty;
                            return Some(self.subst_ty(raw_out, &oargs));
                        }
                    } else if let Some(&owner) = self.opaque_owner.get(&def)
                        && let Some(&raw_out) = self.async_output.get(&owner)
                    {
                        if is_into_future && assoc == "IntoFuture" {
                            return Some(ty);
                        }
                        if assoc == "Output" {
                            return Some(self.subst_ty(raw_out, &oargs));
                        }
                    }
                }
                if let Some(&concrete) = self.opaque_concrete.get(&def) {
                    let resolved = self.subst_ty(concrete, &oargs);
                    if resolved != ty
                        && let Some(out) = self.normalize_with(trait_hash, resolved, trait_args, assoc)
                    {
                        return Some(out);
                    }
                }
            }
        }
        if let Some(trait_def) = self.def_for_hash(trait_hash) {
            let assoc_sym = self.syms.intern(assoc);
            for &imp in &*self.trait_impls_for_owned(trait_def, ty) {
                let Some(&impl_self) = self.impl_self.get(&imp) else {
                    continue;
                };
                let mut binds = Vec::new();
                if !self.match_ty(impl_self, ty, &mut binds) {
                    continue;
                }
                let impl_args = self.impl_trait.get(&imp).map(|(_, a)| a.clone()).unwrap_or_default();
                let gat_args: &[Ty] = if !trait_args.is_empty() {
                    if trait_args.len() < impl_args.len()
                        || !impl_args
                            .iter()
                            .zip(&trait_args[..impl_args.len()])
                            .all(|(p, c)| self.match_ty(*p, *c, &mut binds))
                    {
                        continue;
                    }
                    &trait_args[impl_args.len()..]
                } else if !impl_args.is_empty() {
                    continue;
                } else {
                    &[]
                };
                if let Some(value) = self.local_assoc_value(imp, assoc_sym, binds, gat_args) {
                    return Some(value);
                }
            }
        }
        for blanket in [false, true] {
            let mut selected = None;
            let mut ambiguous = false;
            let trait_lo = trait_hash as u64;
            let (blanket_rc, self_pool, s, e) = if blanket {
                (Some(self.blanket_rows(trait_hash)), None, 0, 0)
            } else if let Some(key) = self.simple_key(ty) {
                let (pool, s, e) = self.trait_impl_rows_by_self_slice(key);
                (None, Some(pool), s, e)
            } else {
                (None, None, 0, 0)
            };
            let count = if let Some(ref b) = blanket_rc { b.len() } else { e - s };
            for idx in 0..count {
                let (rec_id, row) = if let Some(ref b) = blanket_rc {
                    b[idx]
                } else {
                    let (th, r_id, r) = self_pool.as_ref().unwrap()[s + idx];
                    if th != trait_lo {
                        continue;
                    }
                    (r_id, r)
                };
                let rec = self.ext.recs[rec_id as usize];
                let trait_row = rec.u32(S::ImplTrait, row as usize);
                if trait_row == NONE || rec.def_hash(trait_row) != trait_hash {
                    continue;
                }
                if rec.u32(S::ImplFlags, row as usize) & schema::IMPL_NEGATIVE != 0 {
                    continue;
                }
                let Some(self_ty) = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row as usize)) else {
                    continue;
                };
                let mut binds = Vec::new();
                if !self.match_ty(self_ty, ty, &mut binds) {
                    continue;
                }
                let mut generic_input = false;
                let gat_args: &[Ty] = if !trait_args.is_empty() {
                    let impl_list = rec.u32(S::ImplList, row as usize);
                    let Some(impl_args) = self
                        .def_for_hash(trait_hash)
                        .and_then(|tdef| self.rec_args_for_def(rec_id, tdef, impl_list))
                        .or_else(|| self.rec_args(rec_id, impl_list))
                    else {
                        continue;
                    };
                    let trait_param_count = impl_args.len().saturating_sub(1);
                    if trait_args.len() < trait_param_count
                        || !impl_args[1..]
                            .iter()
                            .zip(&trait_args[..trait_param_count])
                            .all(|(pattern, concrete)| self.match_ty(*pattern, *concrete, &mut binds))
                    {
                        continue;
                    }
                    generic_input = impl_args[1..].iter().any(|&arg| self.tys.kind(arg) == K::Param);
                    &trait_args[trait_param_count..]
                } else {
                    &[]
                };
                let impl_row = rec.u32(S::ImplDef, row as usize);
                let Some(impl_def) = self.def_for_hash(rec.def_hash(impl_row)) else {
                    continue;
                };
                if !self.fill_impl_binds(rec_id, impl_row, impl_def, &mut binds) {
                    continue;
                }
                if self.impl_disqualified_sized(rec_id, impl_row, &binds) {
                    continue;
                }
                if blanket && trait_args.iter().any(|&arg| self.tys.has_param(arg)) {
                    let Some(preds) = self.impl_trait_preds(rec_id, row) else {
                        continue;
                    };
                    if preds.iter().any(|(bound, args)| {
                        !self.ext.marker_hashes[..self.ext.marker_hashes_len].contains(bound)
                            && self.ext.lang.get("sized") != Some(bound)
                            && args.iter().any(|&arg| {
                                let sub = self.tys.subst(arg, &binds);
                                self.tys.has_param(sub)
                            })
                    }) {
                        continue;
                    }
                }
                let rank = (self.tys.kind(self_ty) != K::Param, !generic_input);
                let mut full_binds = binds;
                full_binds.extend_from_slice(gat_args);
                let Some(next_ty) = self.impl_assoc_type((rec_id, row), assoc, &full_binds) else {
                    continue;
                };
                match selected {
                    Some((best, prev)) if best == rank => ambiguous |= prev != next_ty,
                    Some((best, _)) if best > rank => {}
                    _ => {
                        selected = Some((rank, next_ty));
                        ambiguous = false;
                    }
                }
            }
            if let Some((_, value)) = selected {
                return (!ambiguous).then_some(value);
            }
        }
        let is_into_future = self.ext.lang.get("into_future").copied() == Some(trait_hash)
            || self.trait_hash_of("core::future::into_future::IntoFuture") == Some(trait_hash)
            || self.trait_hash_of("core::future::IntoFuture") == Some(trait_hash);
        if is_into_future
            && trait_args.is_empty()
            && (assoc == "IntoFuture" || assoc == "Output")
            && let Some(fut_hash) = self
                .ext
                .lang
                .get("future_trait")
                .copied()
                .or_else(|| self.trait_hash_of("core::future::future::Future"))
                .or_else(|| self.trait_hash_of("core::future::Future"))
            && let Some(out) = self.normalize_with_uncached(fut_hash, ty, &[], "Output")
        {
            return Some(if assoc == "IntoFuture" { ty } else { out });
        }
        None
    }

    fn fill_impl_binds(&mut self, rec_id: u16, impl_row: u32, impl_def: u32, binds: &mut Vec<Ty>) -> bool {
        let kinds = self.param_kinds(impl_def).unwrap_or_default();
        let target_len = kinds.len().max(self.def_params[impl_def as usize] as usize).max(binds.len());
        binds.resize(target_len, Ty::NONE);
        let mut complete = true;
        for (index, bind) in binds.iter_mut().enumerate() {
            if bind.is_none() {
                if kinds.get(index) == Some(&schema::PARAM_LIFETIME) {
                    *bind = Tys::REGION;
                } else {
                    complete = false;
                }
            }
        }
        if complete {
            return true;
        }
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(impl_row);
        if generics != NONE {
            let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
            for _pass in 0..4 {
                let mut progress = false;
                for &item in &preds {
                    let (_, pred) = untag(item);
                    let pred = pred as usize;
                    if rec.u8(S::PredKind, pred) != schema::Pred::Projection as u8 {
                        continue;
                    }
                    let Some(assoc_def) = self.def_for_hash(rec.def_hash(rec.u32(S::PredDef, pred))) else {
                        continue;
                    };
                    let Some(pred_args) = self.rec_alias_args(rec_id, assoc_def, rec.u32(S::PredList, pred)) else {
                        continue;
                    };
                    let (term_tag, term_id) = untag(rec.u32(S::PredTerm, pred));
                    if term_tag != TAG_TY {
                        continue;
                    }
                    let Some(term_ty) = self.rec_ty(rec_id, term_id) else {
                        continue;
                    };
                    let subst_args: Vec<Ty> = pred_args
                        .iter()
                        .map(|arg| {
                            let sub = self.tys.subst(*arg, binds);
                            if !sub.is_none() && !self.tys.has_param(sub) {
                                self.normalize_deep(sub)
                            } else {
                                sub
                            }
                        })
                        .collect();
                    if subst_args.iter().any(|arg| arg.is_none() || self.tys.has_param(*arg)) {
                        continue;
                    }
                    if let Some(norm) = self.normalize_assoc(assoc_def, &subst_args) {
                        let before = binds.iter().filter(|b| !b.is_none()).count();
                        if self.match_ty(term_ty, norm, binds) && binds.iter().filter(|b| !b.is_none()).count() > before {
                            progress = true;
                        }
                    }
                }
                if !progress || binds.iter().all(|b| !b.is_none()) {
                    break;
                }
            }
        }
        if !binds.iter().all(|b| !b.is_none()) {
            self.load_ext_bounds_meta(impl_def);
            if self.fill_local_impl_binds(impl_def, binds) {
                return true;
            }
        }
        binds.iter().all(|b| !b.is_none())
    }

    fn impl_disqualified_sized(&mut self, rec_id: u16, impl_row: u32, binds: &[Ty]) -> bool {
        let rec = self.ext.recs[rec_id as usize];
        let generics = rec.def_generics(impl_row);
        if generics == NONE {
            return false;
        }
        let sized_hash = self.ext.lang.get("sized").copied();
        let copy_hash = self.ext.lang.get("copy").copied();
        let clone_hash = self.ext.lang.get("clone").copied();
        let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
        for &item in &preds {
            let (_, pred) = untag(item);
            let pred = pred as usize;
            if rec.u8(S::PredKind, pred) != schema::Pred::Trait as u8 {
                continue;
            }
            let pred_trait = rec.def_hash(rec.u32(S::PredDef, pred));
            let requires_sized = Some(pred_trait) == sized_hash || Some(pred_trait) == copy_hash || Some(pred_trait) == clone_hash;
            if !requires_sized {
                continue;
            }
            let Some(pred_args) = self.rec_args(rec_id, rec.u32(S::PredList, pred)) else {
                continue;
            };
            if let Some(&self_arg) = pred_args.first() {
                let sub = self.tys.subst(self_arg, binds);
                if matches!(self.tys.kind(sub), K::Str | K::Slice | K::Dyn) {
                    return true;
                }
            }
        }
        false
    }

    pub fn impl_rows_for(&mut self, trait_hash: u128, ty: Ty) -> Rc<[ImplRowEntry]> {
        self.sync_ext_caches();
        let simple_key = self.simple_key(ty).unwrap_or(0);
        let cache_key = (trait_hash, simple_key);
        if let Some(cached) = self.ext.impl_rows_cache.get(&cache_key) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        if simple_key != 0 {
            self.ensure_impls_by_self_index();
            if let Some(&(start, end)) = self.ext.impls_by_self_ranges.get(&simple_key) {
                let s = start as usize;
                let e = end as usize;
                let slice = &self.ext.impls_by_self_pool[s..e];
                let trait_lo = trait_hash as u64;
                let mut i = if slice.len() > 8 {
                    slice.partition_point(|x| x.0 < trait_lo)
                } else {
                    0
                };
                while i < slice.len() {
                    let (th, rec_id, row) = slice[i];
                    i += 1;
                    if th != trait_lo {
                        if th > trait_lo {
                            break;
                        }
                        continue;
                    }
                    let rec = self.ext.recs[rec_id as usize];
                    let trait_row = rec.u32(S::ImplTrait, row as usize);
                    if trait_row != NONE
                        && rec.def_hash(trait_row) == trait_hash
                        && rec.u32(S::ImplFlags, row as usize) & schema::IMPL_NEGATIVE == 0
                    {
                        out.push((rec_id, row, false));
                    }
                }
            }
        }
        let blankets = self.blanket_rows(trait_hash);
        for &(rec_id, row) in blankets.iter() {
            out.push((rec_id, row, true));
        }
        let rc: Rc<[ImplRowEntry]> = Rc::from(out);
        self.ext.impl_rows_cache.insert(cache_key, Rc::clone(&rc));
        rc
    }

    pub fn impl_self_and_args(&mut self, rec_id: u16, row: u32) -> Option<Rc<ImplSelfArgs>> {
        self.sync_ext_caches();
        if let Some(cached) = self.ext.impl_self_args_cache.get(&(rec_id, row)) {
            return cached.clone();
        }
        let rec = self.ext.recs[rec_id as usize];
        let res = (|| {
            let impl_def = self.def_for_hash(rec.def_hash(rec.u32(S::ImplDef, row as usize)))?;
            let self_ty = self.rec_ty(rec_id, rec.u32(S::ImplSelf, row as usize))?;
            let impl_list = rec.u32(S::ImplList, row as usize);
            let trait_row = rec.u32(S::ImplTrait, row as usize);
            let args = if trait_row != NONE
                && let Some(tdef) = self.def_for_hash(rec.def_hash(trait_row))
            {
                self.rec_args_for_def(rec_id, tdef, impl_list)?
            } else {
                self.rec_args(rec_id, impl_list)?
            };
            Some(Rc::new((impl_def, self_ty, args)))
        })();
        self.ext.impl_self_args_cache.insert((rec_id, row), res.clone());
        res
    }

    pub fn impl_trait_preds(&mut self, rec_id: u16, row: u32) -> Option<Rc<ImplTraitPreds>> {
        self.sync_ext_caches();
        if let Some(cached) = self.ext.impl_preds_cache.get(&(rec_id, row)) {
            return cached.clone();
        }
        let rec = self.ext.recs[rec_id as usize];
        let res = (|| {
            let impl_row = rec.u32(S::ImplDef, row as usize);
            let generics = rec.def_generics(impl_row);
            let mut out = Vec::new();
            if generics == NONE {
                return Some(Rc::new(out));
            }
            for item in rec.list(rec.u32(S::GenPreds, generics as usize)) {
                let (_, pred) = untag(item);
                let pred = pred as usize;
                if rec.u8(S::PredKind, pred) != schema::Pred::Trait as u8 {
                    continue;
                }
                if rec.u32(S::PredTerm, pred) != schema::POLARITY_POSITIVE {
                    return None;
                }
                let trait_hash = rec.def_hash(rec.u32(S::PredDef, pred));
                let pred_list = rec.u32(S::PredList, pred);
                let args = if let Some(tdef) = self.def_for_hash(trait_hash) {
                    self.rec_args_for_def(rec_id, tdef, pred_list)?
                } else {
                    self.rec_args(rec_id, pred_list)?
                };
                out.push((trait_hash, args));
            }
            Some(Rc::new(out))
        })();
        self.ext.impl_preds_cache.insert((rec_id, row), res.clone());
        res
    }

    #[inline]
    pub fn lang_def(&mut self, name: &str) -> Option<u32> {
        let slot = match name {
            "copy" => 0usize,
            "drop" => 1,
            "sized" => 2,
            "deref" => 3,
            "deref_mut" => 4,
            "index" => 5,
            "index_mut" => 6,
            "fn" => 7,
            "fn_mut" => 8,
            "fn_once" => 9,
            "eq" => 10,
            "partial_ord" => 11,
            "ord" => 12,
            "clone" => 13,
            "add" => 14,
            "sub" => 15,
            "mul" => 16,
            "div" => 17,
            "rem" => 18,
            "neg" => 19,
            _ => usize::MAX,
        };
        const UNSET: u32 = u32::MAX - 1;
        if slot < 20 {
            if !self.ext.lang_def_fast_init {
                self.ext.lang_def_fast = [UNSET; 20];
                self.ext.lang_def_fast_init = true;
            }
            let cached = self.ext.lang_def_fast[slot];
            if cached != UNSET {
                return (cached != NONE).then_some(cached);
            }
        }
        let res = (|| {
            let hash = self.ext.lang.get(name).copied().or_else(|| match name {
                "eq" => self.trait_hash_of("core::cmp::PartialEq"),
                "partial_ord" => self.trait_hash_of("core::cmp::PartialOrd"),
                "ord" => self.trait_hash_of("core::cmp::Ord"),
                "clone" => self.trait_hash_of("core::clone::Clone"),
                _ => None,
            })?;
            self.def_for_hash(hash)
        })()
        .or_else(|| {
            if name == "eq" {
                self.lang_items.get("partial_eq").or_else(|| self.lang_items.get("eq")).copied()
            } else if name == "into_future" {
                self.lang_items.get("into_future").copied().map(|d| {
                    if self.kind(d) == DefKind::AssocFn {
                        let parent = self.def_parent[d as usize];
                        if parent != NONE && self.kind(parent) == DefKind::Trait {
                            return parent;
                        }
                    }
                    d
                })
            } else {
                self.lang_items.get(name).copied()
            }
        });
        if slot < 20 && (res.is_some() || !self.ext.recs.is_empty()) {
            self.ext.lang_def_fast[slot] = res.unwrap_or(NONE);
        }
        res
    }

    pub(crate) fn is_control_flow(&self, def: u32) -> bool {
        self.path_eq(def, "core::ops::control_flow::ControlFlow")
    }

    pub fn try_parts(&mut self, ty: Ty) -> Option<(Ty, Ty)> {
        if self.tys.kind(ty) != K::Adt {
            return None;
        }
        let def = self.tys.a(ty);
        let args = self.tys.args_of(ty).to_vec();
        let option = self.prelude_def("Option", true)?;
        let result = self.prelude_def("Result", true)?;
        let never = Tys::NEVER;
        if def == option && args.len() == 1 {
            let residual = self.tys.adt(option, &[never]);
            return Some((args[0], residual));
        }
        if def == result && args.len() == 2 {
            let residual = self.tys.adt(result, &[never, args[1]]);
            return Some((args[0], residual));
        }
        if self.is_control_flow(def) && args.len() == 2 {
            let residual = self.tys.adt(def, &[args[0], never]);
            return Some((args[1], residual));
        }
        if self.path_small(def) == "core::task::poll::Poll" && args.len() == 1 {
            let inner = args[0];
            if self.tys.kind(inner) == K::Adt {
                let idef = self.tys.a(inner);
                let iargs = self.tys.args_of(inner).to_vec();
                if idef == result && iargs.len() == 2 {
                    let out = self.tys.adt(def, &[iargs[0]]);
                    let residual = self.tys.adt(result, &[never, iargs[1]]);
                    return Some((out, residual));
                }
                if idef == option && iargs.len() == 1 {
                    let oinner = iargs[0];
                    if self.tys.kind(oinner) == K::Adt && self.tys.a(oinner) == result && self.tys.args_of(oinner).len() == 2 {
                        let ok_t = self.tys.arg(oinner, 0);
                        let err_t = self.tys.arg(oinner, 1);
                        let opt_ok = self.tys.adt(option, &[ok_t]);
                        let out = self.tys.adt(def, &[opt_ok]);
                        let residual = self.tys.adt(result, &[never, err_t]);
                        return Some((out, residual));
                    }
                }
            }
        }
        None
    }

    pub fn trait_method_sym(&mut self, trait_def: u32, sym: u32) -> Option<u32> {
        if let Some(item) = self.impl_items.get(&(trait_def, sym)) {
            return Some(*item);
        }
        self.sync_ext_caches();
        if let Some(&cached) = self.ext.trait_method_cache.get(&(trait_def, sym)) {
            return cached;
        }
        let res = (|| {
            let &(rec_id, row) = self.ext.def_src.get(&trait_def)?;
            let rec = self.ext.recs[rec_id as usize];
            let trait_row = rec.def_extra(row);
            if trait_row == NONE || trait_row as usize >= rec.rows(S::TraitDef) {
                return None;
            }
            for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
                let assoc = assoc as usize;
                if rec.u8(S::AssocKind, assoc) == schema::ASSOC_FN && rec.str(rec.u32(S::AssocName, assoc)) == self.syms.str(sym) {
                    let def = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, assoc)))?;
                    self.def_has_self
                        .set(def, rec.u8(S::AssocFlags, assoc) & schema::ASSOC_HAS_SELF != 0);
                    return Some(def);
                }
            }
            None
        })();
        self.ext.trait_method_cache.insert((trait_def, sym), res);
        res
    }

    pub fn trait_all_self_methods(&mut self, trait_def: u32) -> Rc<[(u32, u32)]> {
        self.sync_ext_caches();
        if let Some(cached) = self.ext.trait_self_methods.get(&trait_def) {
            return Rc::clone(cached);
        }
        let mut out: Vec<(u32, u32)> = Vec::new();
        if !self.ext.def_src.contains_key(&trait_def) {
            if !self.ext.local_trait_methods_built {
                self.ext.local_trait_methods_built = true;
                for (&(parent, sym), &item) in self.impl_items.iter() {
                    if self.kind(parent) == DefKind::Trait && self.kind(item) == DefKind::AssocFn && self.def_has_self.contains(item) {
                        self.ext.local_trait_methods.entry(parent).or_default().push((sym, item));
                    }
                }
            }
            if let Some(list) = self.ext.local_trait_methods.get(&trait_def) {
                out.extend_from_slice(list);
            }
        } else if let Some(&(rec_id, row)) = self.ext.def_src.get(&trait_def) {
            let rec = self.ext.recs[rec_id as usize];
            let trait_row = rec.def_extra(row);
            if trait_row != NONE && (trait_row as usize) < rec.rows(S::TraitDef) {
                let mut pairs: Vec<(u32, u128)> = Vec::new();
                for assoc in rec.list(rec.u32(S::TraitAssoc, trait_row as usize)) {
                    let assoc = assoc as usize;
                    if rec.u8(S::AssocKind, assoc) == schema::ASSOC_FN && (rec.u8(S::AssocFlags, assoc) & schema::ASSOC_HAS_SELF) != 0 {
                        let sym = self.syms.intern(rec.str(rec.u32(S::AssocName, assoc)));
                        let hash = rec.def_hash(rec.u32(S::AssocDef, assoc));
                        pairs.push((sym, hash));
                    }
                }
                let mut seen_syms: FastSet<u32> = FastSet::default();
                for (sym, hash) in pairs {
                    if let Some(def) = self.def_for_hash(hash) {
                        self.def_has_self.insert(def);
                        if seen_syms.insert(sym) {
                            out.push((sym, def));
                        }
                    }
                }
            }
        }
        let rc: Rc<[(u32, u32)]> = Rc::from(out);
        self.ext.trait_self_methods.insert(trait_def, Rc::clone(&rc));
        rc
    }

    pub fn trait_method(&mut self, trait_def: u32, name: &str) -> Option<u32> {
        let sym = self.syms.intern(name);
        self.trait_method_sym(trait_def, sym)
    }

    pub fn prelude_def_sym(&mut self, sym: u32, types: bool) -> Option<u32> {
        self.sync_ext_caches();
        if let Some(&cached) = self.ext.prelude_sym_cache.get(&(sym, types)) {
            return cached;
        }
        let name = self.syms.str(sym).to_string();
        let res = if types && name == "Future" {
            self.lang_def("future_trait")
                .or_else(|| self.path_def("core::future::future::Future"))
        } else if types && name == "IntoFuture" {
            self.lang_def("into_future")
                .or_else(|| self.path_def("core::future::into_future::IntoFuture"))
        } else {
            let table = if types { PRELUDE_TYPES } else { PRELUDE_VALUES };
            let path = table.iter().find(|(n, _)| *n == name).map(|(_, p)| *p);
            path.and_then(|p| self.path_def(p))
        };
        self.ext.prelude_sym_cache.insert((sym, types), res);
        res
    }

    pub fn match_ty(&mut self, pattern: Ty, concrete: Ty, binds: &mut Vec<Ty>) -> bool {
        let kind = self.tys.kind(pattern);
        if kind == K::Param {
            let index = self.tys.a(pattern) as usize;
            if index >= binds.len() {
                binds.resize(index + 1, Ty::NONE);
            }
            if binds[index].is_none() {
                binds[index] = concrete;
                return true;
            }
            if binds[index] == concrete {
                return true;
            }
            let bound = binds[index];
            if self.tys.kind(bound) == K::Adt
                && self.tys.kind(concrete) == K::Adt
                && self.tys.a(bound) != self.tys.a(concrete)
                && self.ext_defs_same_path(self.tys.a(bound), self.tys.a(concrete))
            {
                let bargs = self.tys.args_of(bound);
                let cargs = self.tys.args_of(concrete);
                if bargs.len() == cargs.len() {
                    return (0..bargs.len()).all(|i| self.match_ty(self.tys.arg(bound, i), self.tys.arg(concrete, i), binds));
                }
            }
            return false;
        }
        if kind == K::Region || self.tys.kind(concrete) == K::Region {
            return kind == self.tys.kind(concrete);
        }
        if kind == K::ArrayConst && self.tys.kind(concrete) == K::Array {
            let pe = self.tys.inner(pattern);
            let pl = Ty(self.tys.b(pattern));
            let ce = self.tys.inner(concrete);
            let cl = self.tys.const_int(self.tys.b(concrete));
            return self.match_ty(pe, ce, binds) && self.match_ty(pl, cl, binds);
        }
        if kind == K::ArrayConst && self.tys.kind(concrete) == K::ArrayConst {
            let pe = self.tys.inner(pattern);
            let pl = Ty(self.tys.b(pattern));
            let ce = self.tys.inner(concrete);
            let cl = Ty(self.tys.b(concrete));
            return self.match_ty(pe, ce, binds) && self.match_ty(pl, cl, binds);
        }
        if kind != self.tys.kind(concrete) {
            return false;
        }
        if kind == K::ConstInt {
            return self.tys.const_int_val(pattern) == self.tys.const_int_val(concrete);
        }
        if kind == K::ConstExpr {
            if self.tys.a(pattern) != self.tys.a(concrete) || self.tys.b(pattern) != self.tys.b(concrete) {
                return false;
            }
            let count = self.tys.args_of(pattern).len();
            if count != self.tys.args_of(concrete).len() {
                return false;
            }
            for i in 0..count {
                if !self.match_ty(self.tys.arg(pattern, i), self.tys.arg(concrete, i), binds) {
                    return false;
                }
            }
            return true;
        }
        if self.tys.a(pattern) != self.tys.a(concrete)
            && !matches!(kind, K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array)
            && !(kind == K::Adt && self.ext_defs_same_path(self.tys.a(pattern), self.tys.a(concrete)))
        {
            return false;
        }
        match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice => self.match_ty(self.tys.inner(pattern), self.tys.inner(concrete), binds),
            K::Array => {
                self.tys.b(pattern) == self.tys.b(concrete) && self.match_ty(self.tys.inner(pattern), self.tys.inner(concrete), binds)
            }
            K::Adt | K::Tuple | K::FnDef | K::FnPtr => {
                let count = self.tys.args_of(pattern).len();
                if count != self.tys.args_of(concrete).len() {
                    return false;
                }
                for index in 0..count {
                    let a = self.tys.arg(pattern, index);
                    let b = self.tys.arg(concrete, index);
                    if !self.match_ty(a, b, binds) {
                        return false;
                    }
                }
                true
            }
            _ => pattern == concrete,
        }
    }

    pub(crate) fn trait_defaults_rhs_to_self(&self, trait_def: u32) -> bool {
        matches!(
            self.path(trait_def).as_str(),
            "core::cmp::PartialEq"
                | "core::cmp::PartialOrd"
                | "core::ops::arith::Add"
                | "core::ops::arith::Sub"
                | "core::ops::arith::Mul"
                | "core::ops::arith::Div"
                | "core::ops::arith::Rem"
                | "core::ops::bit::BitAnd"
                | "core::ops::bit::BitOr"
                | "core::ops::bit::BitXor"
                | "core::ops::bit::Shl"
                | "core::ops::bit::Shr"
                | "core::ops::arith::AddAssign"
                | "core::ops::arith::SubAssign"
                | "core::ops::arith::MulAssign"
                | "core::ops::arith::DivAssign"
                | "core::ops::arith::RemAssign"
                | "core::ops::bit::BitAndAssign"
                | "core::ops::bit::BitOrAssign"
                | "core::ops::bit::BitXorAssign"
                | "core::ops::bit::ShlAssign"
                | "core::ops::bit::ShrAssign"
        )
    }

    pub(crate) fn callable_fn_pointer(&mut self, mut ty: Ty) -> Option<Ty> {
        while self.tys.kind(ty).is_ref() {
            ty = self.tys.inner(ty);
        }
        let sig = match self.tys.kind(ty) {
            K::FnPtr => ty,
            K::FnDef => {
                let raw = self.ext_def_ty(self.tys.a(ty));
                if raw.is_none() || self.tys.kind(raw) != K::FnPtr {
                    return None;
                }
                let args = self.tys.args_small(ty);
                self.subst_ty(raw, &args)
            }
            K::Closure => {
                let closure = self.closures.get(self.tys.a(ty) as usize)?;
                let mut parts = closure.params.clone();
                parts.push(closure.ret);
                let raw = self.tys.fn_ptr(&parts, 0);
                let args = self.tys.args_small(ty);
                self.subst_ty(raw, &args)
            }
            _ => return None,
        };
        Some(self.normalize_deep(sig))
    }

    pub(crate) fn callable_signature(&mut self, ty: Ty) -> Option<(Ty, Ty)> {
        let sig = self.callable_fn_pointer(ty)?;
        let parts = self.tys.args_small(sig);
        let (&output, inputs) = parts.split_last()?;
        Some((self.tys.tuple(inputs), output))
    }

    pub(crate) fn local_assoc_value(&mut self, imp: u32, name: u32, mut binds: Vec<Ty>, assoc_args: &[Ty]) -> Option<Ty> {
        let item = *self.impl_items.get(&(imp, name))?;
        let raw = self.def_ty[item as usize];
        if raw.is_none() || binds.len() > self.def_params[imp as usize] as usize {
            return None;
        }
        if !self.tys.has_param(raw) {
            return Some(raw);
        }
        if self.tys.kind(raw) == K::Param
            && let Some(&bound) = binds.get(self.tys.a(raw) as usize)
            && !bound.is_none()
        {
            return Some(bound);
        }
        if !self.fill_local_impl_binds(imp, &mut binds) {
            return None;
        }
        binds.extend_from_slice(assoc_args);
        Some(self.subst_ty(raw, &binds))
    }

    fn match_callable_inputs(&mut self, inputs: Ty, params: Ty, binds: &mut Vec<Ty>) -> bool {
        if !self.tys.has_alias_or_opaque(inputs) {
            return self.match_ty(inputs, params, binds);
        }
        let partial: Vec<_> = binds
            .iter()
            .enumerate()
            .map(|(index, &ty)| if ty.is_none() { self.tys.param(index as u32) } else { ty })
            .collect();
        let inputs = self.subst_ty(inputs, &partial);
        let inputs = self.normalize_deep(inputs);
        if self.tys.kind(inputs) != K::Tuple || self.tys.kind(params) != K::Tuple {
            return self.match_ty(inputs, params, binds);
        }
        let expected = self.tys.args_small(inputs);
        let actual = self.tys.args_small(params);
        if expected.len() != actual.len() {
            return false;
        }
        for (&raw, &param) in expected.iter().zip(actual.iter()) {
            let mut input = raw;
            if self.tys.kind(input) == K::Alias && self.tys.has_param(input) {
                let args = self.tys.args_small(input);
                if args.first().is_some_and(|&receiver| self.tys.kind(receiver) == K::Adt)
                    && let Some(normalized) = self.normalize_assoc(self.tys.a(input), &args)
                {
                    input = normalized;
                }
            }
            if !self.match_ty(input, param, binds) {
                return false;
            }
        }
        true
    }

    fn fill_local_impl_binds(&mut self, imp: u32, binds: &mut Vec<Ty>) -> bool {
        let count = self.def_params[imp as usize] as usize;
        if binds.len() > count {
            return false;
        }
        binds.resize(count, Ty::NONE);
        if let Some(kinds) = self.def_param_kinds.get(&imp) {
            for (bind, &kind) in binds.iter_mut().zip(kinds) {
                if bind.is_none() && kind == schema::PARAM_LIFETIME {
                    *bind = Tys::REGION;
                }
            }
        }
        if binds.iter().all(|b| !b.is_none()) {
            return true;
        }
        let bounds = self.bounds.get(&imp).cloned();
        let proj_bounds = self.proj_bounds.get(&imp).cloned();
        if bounds.is_none() && proj_bounds.is_none() {
            return false;
        }
        loop {
            let missing = binds.iter().filter(|b| b.is_none()).count();
            if let Some(bounds) = &bounds {
                for (subject, trait_def, args) in bounds {
                    let &[inputs, output] = args.as_slice() else { continue };
                    if self.tys.kind(*subject) != K::Param
                        || !["fn", "fn_mut", "fn_once"]
                            .iter()
                            .any(|name| self.lang_def(name) == Some(*trait_def))
                    {
                        continue;
                    }
                    let callable = self.tys.subst(*subject, binds);
                    if callable.is_none() {
                        continue;
                    }
                    let Some((params, ret)) = self.callable_signature(callable) else {
                        continue;
                    };
                    if !self.match_callable_inputs(inputs, params, binds) || !self.match_ty(output, ret, binds) || binds.len() != count {
                        return false;
                    }
                }
            }
            if let Some(pbs) = &proj_bounds {
                for &(subject, trait_def_pb, assoc_sym, bound_ty) in pbs {
                    if !self.tys.has_param(bound_ty) || self.tys.kind(subject) != K::Param {
                        continue;
                    }
                    let sidx = self.tys.a(subject) as usize;
                    if sidx >= binds.len() || binds[sidx].is_none() {
                        continue;
                    }
                    let concrete_subject = binds[sidx];
                    let assoc_name = self.syms.str(assoc_sym).to_string();
                    let assoc_def = match self.trait_assoc_ty(trait_def_pb, &assoc_name) {
                        Some(d) => d,
                        None => continue,
                    };
                    if let Some(resolved) = self.normalize_assoc(assoc_def, &[concrete_subject]) {
                        let resolved = self.normalize_deep(resolved);
                        if !resolved.is_none()
                            && self.tys.kind(resolved) != K::Alias
                            && self.tys.kind(resolved) != K::Param
                            && (!self.match_ty(bound_ty, resolved, binds) || binds.len() != count)
                        {
                            return false;
                        }
                    }
                }
            }
            let remaining = binds.iter().filter(|b| b.is_none()).count();
            if remaining == 0 || remaining == missing {
                return remaining == 0;
            }
        }
    }

    pub fn resolve_trait_call(&mut self, method: u32, args: &[Ty]) -> Option<(u32, Vec<Ty>)> {
        let trait_def = self.def_parent[method as usize];
        if trait_def == NONE || self.kind(trait_def) != DefKind::Trait || args.is_empty() {
            return Some((method, args.to_vec()));
        }
        let trait_count = self.def_params[trait_def as usize] as usize;
        if args.len() < trait_count {
            return None;
        }
        self.sync_ext_caches();
        let cache_key = if args.len() <= 4 && !args.iter().any(|&a| self.tys.has_infer(a)) {
            let mut buf = [Ty::NONE; 4];
            buf[..args.len()].copy_from_slice(args);
            Some((method, buf, args.len() as u8))
        } else {
            None
        };
        if let Some(key) = cache_key
            && let Some(cached) = self.ext.resolve_trait_call_cache.get(&key)
        {
            return cached.as_ref().map(|(d, v)| (*d, (**v).clone()));
        }
        let resolved = self.resolve_trait_call_uncached(method, trait_def, trait_count, args);
        if let Some(key) = cache_key {
            let entry = resolved.as_ref().map(|(d, v)| (*d, Rc::new(v.clone())));
            self.ext.resolve_trait_call_cache.insert(key, entry);
        }
        resolved
    }

    fn match_impl_trait_arg(&mut self, pattern: Ty, arg: Ty, binds: &mut Vec<Ty>) -> bool {
        if self.tys.has_alias(pattern) {
            let partial;
            let subst = if binds.iter().any(|ty| ty.is_none()) {
                partial = binds
                    .iter()
                    .enumerate()
                    .map(|(index, &ty)| if ty.is_none() { self.tys.param(index as u32) } else { ty })
                    .collect::<Vec<_>>();
                partial.as_slice()
            } else {
                binds.as_slice()
            };
            let projected = self.subst_ty(pattern, subst);
            if !self.tys.has_param(projected) && !self.tys.has_infer(projected) {
                return self.normalize_deep(projected) == self.normalize_deep(arg);
            }
        }
        self.match_ty(pattern, arg, binds)
    }

    fn resolve_trait_call_uncached(&mut self, method: u32, trait_def: u32, trait_count: usize, args: &[Ty]) -> Option<(u32, Vec<Ty>)> {
        let norm_buf: Vec<Ty>;
        let args: &[Ty] = if args.iter().any(|&a| self.tys.has_alias_or_opaque(a)) {
            norm_buf = args.iter().map(|&a| self.normalize_deep(a)).collect();
            &norm_buf
        } else {
            args
        };
        let self_ty = args[0];
        let trait_args = &args[..trait_count];
        let own = &args[trait_count..];
        let sym = self.def_name[method as usize];
        let mut found_specific: Vec<(u32, Vec<Ty>)> = Vec::new();
        let mut generic_inputs = Vec::new();
        let mut found_blanket: Vec<(u32, Vec<Ty>)> = Vec::new();
        for &imp in &*self.trait_impls_for_owned(trait_def, self_ty) {
            let Some(impl_self) = self.impl_self.get(&imp).copied() else {
                continue;
            };
            let mut binds = Vec::new();
            if !self.match_impl_trait_arg(impl_self, self_ty, &mut binds) {
                continue;
            }
            let mut impl_args = self.impl_trait.get(&imp).map(|(_, args)| args.clone()).unwrap_or_default();
            if impl_args.is_empty() && trait_args.len() == 2 && self.trait_defaults_rhs_to_self(trait_def) {
                impl_args.push(impl_self);
            }
            if impl_args.len() + 1 != trait_args.len()
                || !impl_args
                    .iter()
                    .zip(&trait_args[1..])
                    .all(|(&pattern, &arg)| self.match_impl_trait_arg(pattern, arg, &mut binds))
            {
                continue;
            }
            if !self.fill_local_impl_binds(imp, &mut binds) {
                continue;
            }
            let entry = match self.impl_items.get(&(imp, sym)).copied() {
                Some(item) => {
                    let mut all = binds;
                    all.extend_from_slice(own);
                    (item, all)
                }
                None => (method, args.to_vec()),
            };
            if self.tys.kind(impl_self) == K::Param {
                found_blanket.push(entry);
            } else if impl_args.iter().any(|&arg| self.tys.kind(arg) == K::Param) {
                generic_inputs.push(entry);
            } else {
                found_specific.push(entry);
            }
        }
        let mut found = if !found_specific.is_empty() {
            found_specific
        } else if !generic_inputs.is_empty() {
            generic_inputs
        } else {
            found_blanket
        };
        if found.is_empty() && !self.ext.recs.is_empty() {
            let trait_hash = *self.def_hash.get(&trait_def)?;
            let mut ext_found: Vec<(u32, Vec<Ty>, Vec<Ty>, bool)> = Vec::new();
            let mut binds = Vec::with_capacity(8);
            for blanket in [false, true] {
                if blanket && !ext_found.is_empty() {
                    break;
                }
                let name_owned = self.syms.str(sym).to_string();
                let assoc_kind = if self.kind(method) == DefKind::AssocConst {
                    schema::ASSOC_CONST
                } else {
                    schema::ASSOC_FN
                };
                let candidates = self.trait_candidates_for_kind(self_ty, &name_owned, Some(trait_hash), blanket, assoc_kind);
                for candidate in candidates.iter() {
                    binds.clear();
                    if !self.match_ty(candidate.self_ty, self_ty, &mut binds) {
                        continue;
                    }
                    let rhs_default =
                        candidate.trait_args.len() == 1 && trait_args.len() == 2 && self.trait_defaults_rhs_to_self(trait_def);
                    if (!rhs_default && candidate.trait_args.len() != trait_args.len())
                        || !candidate
                            .trait_args
                            .iter()
                            .zip(trait_args)
                            .all(|(&pattern, &arg)| self.match_impl_trait_arg(pattern, arg, &mut binds))
                        || (rhs_default && !self.match_ty(candidate.self_ty, trait_args[1], &mut binds))
                    {
                        continue;
                    }
                    let (rec_id, row) = candidate.impl_rec;
                    let impl_row = self.ext.recs[rec_id as usize].u32(S::ImplDef, row as usize);
                    if candidate.from_trait {
                        if !self.fill_impl_binds(rec_id, impl_row, candidate.impl_def, &mut binds)
                            || self.impl_disqualified_sized(rec_id, impl_row, &binds)
                        {
                            continue;
                        }
                        ext_found.push((method, args.to_vec(), candidate.trait_args.clone(), true));
                        continue;
                    }
                    let count = self.def_params[candidate.impl_def as usize] as usize;
                    if binds.len() > count {
                        continue;
                    }
                    if !self.fill_impl_binds(rec_id, impl_row, candidate.impl_def, &mut binds)
                        || self.impl_disqualified_sized(rec_id, impl_row, &binds)
                    {
                        continue;
                    }
                    let mut all = Vec::with_capacity(binds.len() + own.len());
                    all.extend_from_slice(&binds);
                    all.extend_from_slice(own);
                    ext_found.push((candidate.method, all, candidate.trait_args.clone(), false));
                }
            }
            let mut dedup: Vec<(u32, Vec<Ty>, Vec<Ty>, bool)> = Vec::new();
            for item in ext_found {
                if !dedup.iter().any(|p| p.0 == item.0 && p.1 == item.1) {
                    dedup.push(item);
                }
            }
            if dedup.len() > 1 {
                let mut best: Vec<usize> = Vec::new();
                for i in 0..dedup.len() {
                    let dominated = (0..dedup.len()).any(|j| {
                        if i == j {
                            return false;
                        }
                        let i_matches_j = dedup[i].2.len() == dedup[j].2.len() && {
                            let mut b = Vec::with_capacity(8);
                            dedup[i].2.iter().zip(&dedup[j].2).all(|(p, c)| self.match_ty(*p, *c, &mut b))
                        };
                        let j_matches_i = dedup[j].2.len() == dedup[i].2.len() && {
                            let mut b = Vec::with_capacity(8);
                            dedup[j].2.iter().zip(&dedup[i].2).all(|(p, c)| self.match_ty(*p, *c, &mut b))
                        };
                        i_matches_j && (!j_matches_i || dedup[i].3 && !dedup[j].3)
                    });
                    if !dominated {
                        best.push(i);
                    }
                }
                if best.len() == 1 {
                    let (def, all, _, _) = dedup.swap_remove(best[0]);
                    found.push((def, all));
                } else {
                    for (def, all, _, _) in dedup {
                        found.push((def, all));
                    }
                }
            } else {
                for (def, all, _, _) in dedup {
                    found.push((def, all));
                }
            }
        }
        if found.is_empty() && self.tys.kind(self_ty) == K::Adt {
            let adt_def = self.tys.a(self_ty);
            if self.kind(adt_def) == DefKind::Opaque
                && self
                    .opaque_bounds
                    .get(&adt_def)
                    .is_some_and(|b| b.iter().any(|(td, _)| *td == trait_def))
            {
                found.push((method, args.to_vec()));
            }
        }
        if found.len() != 1 {
            if deps_strict() {
                panic!(
                    "NANORUST_FRONT_STRICT deps resolve_trait_call failed: trait={} method={} candidates={}",
                    self.name(trait_def),
                    self.syms.str(sym),
                    found.len()
                );
            }
            return None;
        }
        found.pop()
    }

    pub fn load_next_upstream_dir(&mut self) -> bool {
        while self.ext.upstream_next_dir < self.ext.upstream_shard_dirs.len() {
            let dir = self.ext.upstream_shard_dirs[self.ext.upstream_next_dir].clone();
            self.ext.upstream_next_dir += 1;
            let Ok(entries) = std::fs::read_dir(&dir) else { continue };
            let mut paths: Vec<std::path::PathBuf> = entries
                .flatten()
                .map(|entry| entry.path())
                .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("nrm"))
                .collect();
            paths.sort();
            let mut added = false;
            for path in paths {
                if self.ext.recs.len() >= u16::MAX as usize {
                    return added;
                }
                let Some(bytes) = crate::import::map_file(&path) else { continue };
                let Ok(rec) = Record::open(bytes) else { continue };
                let id = self.ext.recs.len() as u16;
                self.ext.recs.push(rec);
                if rec.rows(S::MonoDef) > 0 {
                    Arc::make_mut(&mut self.ext.mono_recs).push(id);
                }
                if rec.rows(S::LayTy) > 0 {
                    Arc::make_mut(&mut self.ext.layout_recs).push(id);
                }
                added = true;
            }
            if added {
                return true;
            }
        }
        false
    }

    fn find_mono_in_range(&mut self, hash: u128, args: Ty, start: usize, end: usize) -> Option<(u16, u32)> {
        if !self.ty_all_hashed(args) {
            return None;
        }
        let want_len = self.tys.args_of(args).len();
        if start == 0 && end == self.ext.mono_recs.len() {
            let args_fp = self.ty_fp(args)?;
            let key = fp_mix(fp_mix128(FP_SEED, hash), args_fp);
            self.ensure_mono_index();
            let start_idx = self.ext.mono_by_def_sorted.partition_point(|e| e.0 < key);
            let mut i = start_idx;
            while i < self.ext.mono_by_def_sorted.len() {
                let (k, rec_id, row) = self.ext.mono_by_def_sorted[i];
                if k != key {
                    break;
                }
                i += 1;
                let rec = self.ext.recs[rec_id as usize];
                let list_id = rec.u32(S::MonoList, row as usize);
                if rec.list_len(list_id) != want_len {
                    continue;
                }
                let Some(list) = self
                    .def_for_hash(hash)
                    .and_then(|d| self.rec_args_for_def(rec_id, d, list_id))
                    .or_else(|| self.rec_args(rec_id, list_id))
                else {
                    continue;
                };
                if self.tys.tuple(&list) == args {
                    return Some((rec_id, row));
                }
            }
            return None;
        }
        let want_args = self.tys.args_of(args).to_vec();
        let first_adt_hash = want_args.first().and_then(|&t| {
            if matches!(self.tys.kind(t), K::Adt | K::Closure) {
                self.def_hash.get(&self.tys.a(t)).copied()
            } else {
                None
            }
        });
        let local = self.ext.local_rec;
        let has_local = local.is_some();
        let loaded_crates: BTreeSet<&str> = self.ext.recs.iter().map(|r| r.krate()).collect();
        let mut order: Vec<u16> = self.ext.mono_recs[start..end].to_vec();
        order.sort_by_key(|rec_id| Some(*rec_id) != local && !self.ext.local_shards.contains(rec_id));
        for rec_id in order {
            let rec = self.ext.recs[rec_id as usize];
            let rec_krate = rec.krate();
            let Some(local_def) = rec.find_def(hash) else {
                continue;
            };
            let rec_first_adt = if let Some(ah) = first_adt_hash {
                let Some(rd) = rec.find_def(ah) else {
                    continue;
                };
                Some(rd)
            } else {
                None
            };
            for row in 0..rec.rows(S::MonoDef) {
                if rec.u32(S::MonoDef, row) != local_def {
                    continue;
                }
                let kind = rec.u8(S::MonoKind, row);
                let drop_glue = kind == schema::MONO_SHIM && rec.u8(S::MonoShim, row) == 11;
                if kind != schema::MONO_ITEM && !drop_glue {
                    continue;
                }
                let sym = rec.str(rec.u32(S::MonoSymbol, row));
                if !Self::mono_symbol_allowed(sym, rec_krate, &loaded_crates, has_local) {
                    continue;
                }
                let list_id = rec.u32(S::MonoList, row);
                if rec.list_len(list_id) != want_len {
                    continue;
                }
                if let Some(rd) = rec_first_adt
                    && let Some(first_item) = rec.list(list_id).next()
                {
                    let (tag, payload) = untag(first_item);
                    if tag == schema::TAG_TY {
                        let tk = rec.ty_kind(payload);
                        if !matches!(
                            tk,
                            schema::Ty::Adt | schema::Ty::Closure | schema::Ty::Coroutine | schema::Ty::CoroutineWitness
                        ) || rec.ty_ops(payload)[0] != rd
                        {
                            continue;
                        }
                    }
                }
                let Some(list) = self
                    .def_for_hash(hash)
                    .and_then(|d| self.rec_args_for_def(rec_id, d, list_id))
                    .or_else(|| self.rec_args(rec_id, list_id))
                else {
                    continue;
                };
                if self.tys.tuple(&list) == args {
                    return Some((rec_id, row as u32));
                }
            }
        }
        None
    }

    pub fn ext_mono(&mut self, def: u32, args: Ty) -> Option<u32> {
        if let Some(mono) = self.monos.get(&(def, args)) {
            return Some(*mono);
        }
        if self.ext.mono_miss.contains(&(def, args)) {
            return None;
        }
        let hash = *self.def_hash.get(&def)?;
        if let Some(&(rec_id, row)) = self.ext.mono_index.get(&hash).and_then(|m| m.get(&args)) {
            let mono = crate::import::mono_row(self, rec_id, row)?;
            return Some(self.add_mono(def, args, mono));
        }
        let mut found = self.find_mono_in_range(hash, args, 0, self.ext.mono_recs.len());
        while found.is_none() {
            let prev = self.ext.mono_recs.len();
            if !self.load_next_upstream_dir() {
                break;
            }
            found = self.find_mono_in_range(hash, args, prev, self.ext.mono_recs.len());
        }
        if found.is_none() {
            self.ext.mono_miss.insert((def, args));
            return None;
        }
        let (rec_id, row) = found?;
        self.ext.mono_index.entry(hash).or_default().insert(args, (rec_id, row));
        let mono = crate::import::mono_row(self, rec_id, row)?;
        Some(self.add_mono(def, args, mono))
    }

    pub fn local_instances(&mut self, def: u32) -> Vec<(Ty, u32)> {
        let Some(&hash) = self.def_hash.get(&def) else {
            return Vec::new();
        };
        let mut rows: Vec<(u16, u32)> = Vec::new();
        for &rec_id in self.ext.mono_recs.iter() {
            let rec = self.ext.recs[rec_id as usize];
            let Some(local_def) = rec.find_def(hash) else {
                continue;
            };
            for row in 0..rec.rows(S::MonoDef) {
                if rec.u32(S::MonoDef, row) == local_def {
                    rows.push((rec_id, row as u32));
                }
            }
        }
        let local = self.ext.local_rec;
        let has_local = local.is_some();
        let loaded_crates: BTreeSet<&str> = self.ext.recs.iter().map(|r| r.krate()).collect();
        let shards = &self.ext.local_shards;
        rows.sort_by_key(|(rec_id, _)| Some(*rec_id) != local && !shards.contains(rec_id));
        let mut pairs: Vec<(Ty, (u16, u32))> = Vec::new();
        for (rec_id, row) in rows {
            let rec = self.ext.recs[rec_id as usize];
            let kind = rec.u8(S::MonoKind, row as usize);
            let drop_glue = kind == schema::MONO_SHIM && rec.u8(S::MonoShim, row as usize) == 11;
            if kind != schema::MONO_ITEM && !drop_glue {
                continue;
            }
            let sym = rec.str(rec.u32(S::MonoSymbol, row as usize));
            if !Self::mono_symbol_allowed(sym, rec.krate(), &loaded_crates, has_local) {
                continue;
            }
            let Some(list) = self.rec_args_for_def(rec_id, def, rec.u32(S::MonoList, row as usize)) else {
                continue;
            };
            pairs.push((self.tys.tuple(&list), (rec_id, row)));
        }
        let entry = self.ext.mono_index.entry(hash).or_default();
        for (tuple, loc) in pairs {
            entry.entry(tuple).or_insert(loc);
        }
        let mut found: Vec<Ty> = match self.ext.mono_index.get(&hash) {
            Some(index) => index
                .iter()
                .filter(|(args, _)| **args != Tys::UNIT)
                .map(|(args, _)| *args)
                .collect(),
            None => Vec::new(),
        };
        found.sort();
        found
            .into_iter()
            .filter_map(|args| Some((args, self.ext_mono(def, args)?)))
            .collect()
    }

    pub fn lang_fn_symbol(&mut self, name: &str) -> Option<(String, nanorust_ir::Signature)> {
        let hash = *self.ext.lang.get(name)?;
        let def = self.def_for_hash(hash)?;
        let mono = self.ext_mono(def, Tys::UNIT)?;
        let mono = &self.mono[mono as usize];
        Some((mono.symbol.clone(), mono.sig.clone()))
    }

    #[inline]
    fn set_drop_memo(&mut self, ty: Ty, val: u8) {
        if ty.is_scratch() {
            return;
        }
        let idx = ty.0 as usize;
        if idx >= self.ext.drop_memo.len() {
            self.ext.drop_memo.resize(idx + 1, 0);
        }
        self.ext.drop_memo[ty] = val;
    }

    pub(crate) fn field_instance_ty(&mut self, raw: Ty, args: &[Ty]) -> Ty {
        let ty = if args.is_empty() { raw } else { self.subst_ty(raw, args) };
        if self.tys.flags_of(ty) & crate::ty::FLAG_ALIAS != 0 && !self.tys.has_param(ty) {
            self.normalize_deep(ty)
        } else {
            ty
        }
    }

    pub fn needs_drop(&mut self, ty: Ty) -> Option<bool> {
        thread_local! {
            static DROP_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = DROP_DEPTH.with(|c| c.get());
        if d > 48 {
            return Some(true);
        }
        DROP_DEPTH.with(|c| c.set(d + 1));
        let res = self.needs_drop_inner(ty);
        DROP_DEPTH.with(|c| c.set(d));
        res
    }

    fn needs_drop_inner(&mut self, ty: Ty) -> Option<bool> {
        let kind0 = self.tys.kind(ty);
        if kind0.is_scalar_prim()
            || matches!(
                kind0,
                K::Ref
                    | K::RefMut
                    | K::Ptr
                    | K::PtrMut
                    | K::FnDef
                    | K::FnPtr
                    | K::Str
                    | K::Slice
                    | K::Never
                    | K::Region
                    | K::ConstInt
                    | K::ConstExpr
            )
        {
            return Some(false);
        }
        if !ty.is_scratch()
            && let Some(&cached) = self.ext.drop_memo.get(ty)
            && cached != 0
        {
            return Some(cached == 2);
        }
        if kind0 == K::Adt
            && !self.ext.layout_recs.is_empty()
            && self.layout_id(ty).is_none()
            && self.ext.def_src.contains_key(&self.tys.a(ty))
        {
            let _ = crate::import::lookup_layout(self, ty);
        }
        if let Some(id) = self.layout_id(ty)
            && let Some(flags) = self.layouts[id as usize].flags
        {
            let found = flags & schema::LAYOUT_NEEDS_DROP != 0;
            self.set_drop_memo(ty, if found { 2 } else { 1 });
            return Some(found);
        }
        self.set_drop_memo(ty, 1);
        let kind = self.tys.kind(ty);
        let result = match kind {
            K::Array => self.tys.b(ty) > 0 && self.needs_drop(self.tys.inner(ty))?,
            K::Tuple => {
                let elems = self.tys.args_of(ty).to_vec();
                let mut any = false;
                for elem in elems {
                    any |= self.needs_drop(elem)?;
                }
                any
            }
            K::Closure => {
                let id = self.tys.a(ty) as usize;
                let args = self.tys.args_of(ty).to_vec();
                let captures = self.closures[id].captures.clone();
                let mut any = false;
                for cap in captures {
                    if cap.mode == crate::world::CaptureMode::ByValue {
                        let field_ty = self.subst_ty(cap.ty, &args);
                        any |= self.needs_drop(field_ty)?;
                    }
                }
                any
            }
            K::Adt => {
                let def = self.tys.a(ty);
                if self.tys.ext_closure_defs.contains(&def) {
                    let upvars = self.tys.args_of(ty).last().copied().unwrap_or(Tys::UNIT);
                    let res = self.needs_drop(upvars);
                    if let Some(v) = res {
                        self.set_drop_memo(ty, if v { 2 } else { 1 });
                    } else {
                        self.set_drop_memo(ty, 0);
                    }
                    return res;
                }
                if self.tys.coroutine_defs.contains(&def) {
                    self.set_drop_memo(ty, 2);
                    return Some(true);
                }
                if self.kind(def) == DefKind::Opaque {
                    if let Some(&concrete) = self.opaque_concrete.get(&def) {
                        let args = self.tys.args_of(ty).to_vec();
                        let sub = self.subst_ty(concrete, &args);
                        let res = self.needs_drop(sub);
                        if let Some(v) = res {
                            self.set_drop_memo(ty, if v { 2 } else { 1 });
                        } else {
                            self.set_drop_memo(ty, 0);
                        }
                        return res;
                    }
                    self.set_drop_memo(ty, 0);
                    return Some(true);
                }
                let args = self.tys.args_of(ty).to_vec();
                let hash = self.def_hash.get(&def).copied();
                let manually_drop = hash.is_some() && hash == self.ext.lang.get("manually_drop").copied();
                if manually_drop || self.kind(def) == DefKind::Union {
                    false
                } else {
                    if self.has_drop_impl(def) {
                        true
                    } else {
                        if self.ext.def_src.contains_key(&def) && !self.load_adt(def) {
                            let path = self.path(def);
                            if (path == "std::env::SplitPaths" || path.starts_with("std::sys::env::"))
                                && args.iter().all(|a| self.tys.kind(*a) == K::Region)
                            {
                                self.set_drop_memo(ty, 1);
                                return Some(false);
                            }
                            return None;
                        }
                        let mut fields: Vec<Ty> = Vec::new();
                        if self.kind(def) == DefKind::Enum {
                            for variant in self.def_variants[def as usize].clone() {
                                fields.extend(self.def_fields[variant as usize].iter().map(|field| field.ty));
                            }
                        } else {
                            fields.extend(self.def_fields[def as usize].iter().map(|field| field.ty));
                        }
                        let mut any = false;
                        for field in fields {
                            let field = self.field_instance_ty(field, &args);
                            if self.tys.has_param(field) {
                                return None;
                            }
                            any |= self.needs_drop(field)?;
                        }
                        any
                    }
                }
            }
            K::Dyn => true,
            K::Param | K::Var | K::IntVar | K::FloatVar | K::Foreign | K::Error => return None,
            _ => false,
        };
        self.set_drop_memo(ty, if result { 2 } else { 1 });
        Some(result)
    }
}

fn gen_effective_parent(rec: &Record, generics: u32) -> u32 {
    let parent = rec.u32(S::GenParent, generics as usize);
    if parent == NONE {
        return NONE;
    }
    let own = rec.csr(S::GenParamStart, generics as usize);
    if !own.is_empty() && rec.u32(S::ParamIndex, own.start) == 0 {
        return NONE;
    }
    parent
}

fn generics_count(rec: &Record, generics: u32) -> u32 {
    if generics == NONE {
        return 0;
    }
    let parent = gen_effective_parent(rec, generics);
    generics_count(rec, parent) + rec.csr(S::GenParamStart, generics as usize).len() as u32
}

fn generics_kinds(rec: &Record, generics: u32, out: &mut Vec<u8>) {
    if generics == NONE {
        return;
    }
    generics_kinds(rec, gen_effective_parent(rec, generics), out);
    for at in rec.csr(S::GenParamStart, generics as usize) {
        out.push(rec.u8(S::ParamKind, at));
    }
}

struct NrxDec<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> NrxDec<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn peek_byte(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }

    fn eat(&mut self, want: u8) -> bool {
        if self.bytes.get(self.pos).copied() == Some(want) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn read_u32(&mut self) -> Option<u32> {
        let start = self.pos;
        let mut val = 0u32;
        while let Some(&b) = self.bytes.get(self.pos) {
            if !b.is_ascii_digit() {
                break;
            }
            val = val.checked_mul(10)?.checked_add((b - b'0') as u32)?;
            self.pos += 1;
        }
        (self.pos > start).then_some(val)
    }

    fn read_u128(&mut self) -> Option<u128> {
        let start = self.pos;
        let mut val = 0u128;
        while let Some(&b) = self.bytes.get(self.pos) {
            if !b.is_ascii_digit() {
                break;
            }
            val = val.checked_mul(10)?.checked_add((b - b'0') as u128)?;
            self.pos += 1;
        }
        (self.pos > start).then_some(val)
    }

    fn read_len_str(&mut self) -> Option<&'a str> {
        let len = self.read_u32()? as usize;
        if !self.eat(b':') || self.pos + len > self.bytes.len() {
            return None;
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + len]).ok()?;
        self.pos += len;
        Some(s)
    }

    fn hex_nib(b: u8) -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    }

    fn read_hex_u128_fixed(&mut self) -> Option<u128> {
        if self.pos + 32 > self.bytes.len() {
            return None;
        }
        let mut v = 0u128;
        for _ in 0..32 {
            let n = Self::hex_nib(self.bytes[self.pos])?;
            self.pos += 1;
            v = (v << 4) | u128::from(n);
        }
        Some(v)
    }

    fn read_hex_u128_until(&mut self, stop: u8) -> Option<u128> {
        let start = self.pos;
        let mut v = 0u128;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == stop {
                if self.pos == start {
                    return None;
                }
                self.pos += 1;
                return Some(v);
            }
            let n = Self::hex_nib(b)?;
            self.pos += 1;
            v = (v << 4) | u128::from(n);
        }
        None
    }

    fn read_len_hex_bytes(&mut self) -> Option<Vec<u8>> {
        let len = self.read_u32()? as usize;
        if !self.eat(b':') || self.pos + len * 2 > self.bytes.len() {
            return None;
        }
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            let hi = Self::hex_nib(self.bytes[self.pos])?;
            let lo = Self::hex_nib(self.bytes[self.pos + 1])?;
            self.pos += 2;
            out.push((hi << 4) | lo);
        }
        Some(out)
    }
}
