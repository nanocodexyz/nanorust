use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Field, NONE, World};
use nanorust_export::Record;
use nanorust_export::schema::{self, TAG_CONST, TAG_REGION, TAG_TY, untag};
use nanorust_export::section::S;
use nanorust_ir::{FastMap, FastSet};
use std::rc::Rc;

pub type DynPred = (u8, u128, Vec<Ty>, Option<Ty>);
type TraitCandKey = (u128, u32, Option<u128>, bool);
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
    pub universe: Option<nanorust_export::Universe<'static>>,
    pub impls_by_self: FastMap<u128, Vec<(u16, u32)>>,
    pub monos_by_def: FastMap<u128, Vec<(u16, u32)>>,
    pub lang: FastMap<String, u128>,

    pub def_of_hash: FastMap<u128, u32>,
    pub def_src: FastMap<u32, (u16, u32)>,
    pub ty_memo: FastMap<(u16, u32), Ty>,
    pub adt_loaded: FastMap<u32, bool>,
    pub drop_memo: Vec<u8>,
    pub prelude: FastMap<(u32, bool), u32>,
    pub local_rec: Option<u16>,
    pub local_shards: FastSet<u16>,
    pub dyn_hashes: Vec<u128>,
    pub dyn_preds: Vec<Vec<DynPred>>,
    pub dyn_index: FastMap<u128, u32>,
    pub krates: FastSet<String>,
    pub scope_traits: FastMap<u32, Rc<[u32]>>,
    pub blanket_cache: FastMap<u128, Rc<[(u16, u32)]>>,
    pub inherent: FastMap<u128, Rc<[(u16, u32)]>>,
    pub mono_index: FastMap<u128, FastMap<Ty, (u16, u32)>>,
    pub mono_recs: Vec<u16>,
    pub layout_recs: Vec<u16>,
    pub local_root_def: Option<u32>,
    pub local_mod_children: Option<FastMap<(u32, String), u32>>,
    pub upstream_shard_dirs: Vec<std::path::PathBuf>,
    pub upstream_next_dir: usize,
    cache_recs_len: usize,
    cache_local_impls: usize,
    impls_by_self_built: bool,
    impls_by_self_pool: Rc<[(u16, u32)]>,
    impls_by_self_ranges: FastMap<u128, (u32, u32)>,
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
    pub(crate) lookup_cache_gen: (usize, usize, usize),
    pub(crate) marker_hashes: [u128; 7],
    pub(crate) marker_hashes_len: usize,
    pub(crate) layout_miss: FastSet<Ty>,
    pub(crate) mono_miss: FastSet<(u32, Ty)>,
    mono_index_recs_len: usize,
    mono_by_def_sorted: Vec<(u64, u16, u32)>,
    layout_index_recs_len: usize,
    pub(crate) layout_by_key_sorted: Vec<(u64, u16, u32)>,
    pub(crate) scope_trait_methods: FastMap<u32, ScopeTraitMethods>,
    pub(crate) trait_self_methods: FastMap<u32, Rc<[(u32, u32)]>>,
    pub(crate) local_trait_methods_built: bool,
    pub(crate) local_trait_methods: FastMap<u32, Vec<(u32, u32)>>,
    pub(crate) param_kinds_pool: Vec<u8>,
    pub(crate) param_kinds_ranges: FastMap<u32, (u32, u16)>,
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
    ("Fn", "core::ops::Fn"),
    ("FnMut", "core::ops::FnMut"),
    ("FnOnce", "core::ops::FnOnce"),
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
                self.ext.krates.insert(rec.krate().to_string());
            }
            if rec.rows(S::MonoDef) > 0 {
                self.ext.mono_recs.push(id);
            }
            for row in 0..rec.rows(S::LangName) {
                let name = rec.str(rec.u32(S::LangName, row)).to_string();
                let def = rec.u32(S::LangDef, row);
                self.ext.lang.entry(name).or_insert(rec.def_hash(def));
            }
            self.ext.recs.push(*rec);
        }
        self.ext.universe = Some(universe);
        self.refresh_marker_hashes();
        Ok(())
    }

    pub(crate) fn refresh_marker_hashes(&mut self) {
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
            self.ext.impls_by_self_pool = Rc::from([]);
            self.ext.impls_by_self_ranges.clear();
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
            self.refresh_marker_hashes();
        }
        let local_impls = self.impl_self.len();
        if self.ext.cache_local_impls != local_impls {
            self.ext.cache_local_impls = local_impls;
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
        sorted.sort_unstable_by_key(|e| e.0);
        sorted
    }

    pub(crate) fn install_layout_index(&mut self, sorted: Vec<(u64, u16, u32)>, len: usize) {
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
            K::ConstInt => fp_mix(fp_mix(FP_SEED, 25), self.tys.a(ty) as u64),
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

    pub(crate) fn build_mono_index_data(
        recs: &[Record<'static>],
        mono_recs: &[u16],
        local: Option<u16>,
        local_shards: &FastSet<u16>,
    ) -> Vec<(u64, u16, u32)> {
        let mut order: Vec<u16> = mono_recs.to_vec();
        order.sort_by_key(|rec_id| Some(*rec_id) != local && !local_shards.contains(rec_id));
        let mut total = 0usize;
        for &rec_id in &order {
            total += recs[rec_id as usize].rows(S::MonoDef);
        }
        let mut sorted = Vec::with_capacity(total);
        for &rec_id in &order {
            let rec = recs[rec_id as usize];
            let n = rec.rows(S::MonoDef);
            for row in 0..n {
                let kind = rec.u8(S::MonoKind, row);
                let drop_glue = kind == schema::MONO_SHIM && rec.u8(S::MonoShim, row) == 11;
                if kind != schema::MONO_ITEM && !drop_glue {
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
    pub(crate) fn build_impls_by_self_data(recs: &[Record<'static>]) -> (Vec<(u16, u32)>, FastMap<u128, (u32, u32)>) {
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
        let mut pool = vec![(0u16, 0u32); total];
        let mut cursor = 0u32;
        for range in ranges.values_mut() {
            let count = range.1;
            *range = (cursor, cursor);
            cursor += count;
        }
        for (id, rec) in recs.iter().enumerate() {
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
                if let Some(range) = ranges.get_mut(&simple) {
                    pool[range.1 as usize] = (id as u16, row as u32);
                    range.1 += 1;
                }
            }
        }
        (pool, ranges)
    }

    pub(crate) fn install_impls_by_self_index(&mut self, pool: Vec<(u16, u32)>, ranges: FastMap<u128, (u32, u32)>) {
        self.sync_ext_caches();
        self.ext.impls_by_self_pool = Rc::from(pool);
        self.ext.impls_by_self_ranges = ranges;
        self.ext.impls_by_self_built = true;
    }

    fn ensure_impls_by_self_index(&mut self) {
        self.sync_ext_caches();
        if self.ext.impls_by_self_built {
            return;
        }
        let (pool, ranges) = Self::build_impls_by_self_data(&self.ext.recs);
        self.ext.impls_by_self_pool = Rc::from(pool);
        self.ext.impls_by_self_ranges = ranges;
        self.ext.impls_by_self_built = true;
    }

    pub fn trait_impl_rows_by_self_slice(&mut self, simple: u128) -> (Rc<[(u16, u32)]>, usize, usize) {
        self.ensure_impls_by_self_index();
        if let Some(&(start, end)) = self.ext.impls_by_self_ranges.get(&simple) {
            (Rc::clone(&self.ext.impls_by_self_pool), start as usize, end as usize)
        } else {
            (Rc::from([]), 0, 0)
        }
    }

    pub fn has_trait_impl(&self, trait_hash: u128, simple: u128) -> bool {
        self.ext.recs.iter().any(|rec| {
            rec.trait_impls(trait_hash)
                .any(|order| rec.u128(S::ImplSimple, rec.u32(S::ImplOrder, order) as usize) == simple)
        })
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
        let res = found.and_then(|f| self.def_for_found(f));
        self.ext.path_def_cache.insert(path.into(), res);
        res
    }

    pub fn prelude_def(&mut self, name: &str, types: bool) -> Option<u32> {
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
        self.def_params[def as usize] = generics_count(&rec, rec.def_generics(row));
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
        Some(def)
    }

    pub fn param_kinds_range(&mut self, def: u32) -> Option<(u32, u16)> {
        if let Some(&range) = self.ext.param_kinds_ranges.get(&def) {
            return Some(range);
        }
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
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
                if tag != TAG_TY {
                    return None;
                }
                return self.rec_ty(rec_id, id);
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
        let Some(&(rec_id, row)) = self.ext.def_src.get(&def) else {
            return false;
        };
        self.ext.adt_loaded.insert(def, false);
        let rec = self.ext.recs[rec_id as usize];
        let adt_row = rec.def_extra(row);
        if adt_row == NONE || adt_row as usize >= rec.rows(S::AdtDef) || rec.u32(S::AdtDef, adt_row as usize) != row {
            return false;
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
                self.def_ctor_fn[variant as usize] = ctor_fn;
                variants.push(variant);
            } else {
                self.def_fields[def as usize] = fields;
                self.def_ctor_fn[def as usize] = ctor_fn;
            }
        }
        if is_enum {
            for (i, &v) in variants.iter().enumerate() {
                self.def_variant_idx.insert(v, i as u32);
            }
            self.def_variants[def as usize] = variants;
        }
        if !ok {
            self.def_ty[def as usize] = Tys::ERROR;
        }
        self.ext.adt_loaded.insert(def, ok);
        ok
    }

    fn rec_args(&mut self, rec_id: u16, list: u32) -> Option<Vec<Ty>> {
        let rec = self.ext.recs[rec_id as usize];
        let items: Vec<u32> = rec.list(list).collect();
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let (tag, id) = untag(item);
            match tag {
                TAG_TY => out.push(self.rec_ty(rec_id, id)?),
                TAG_REGION => out.push(Tys::REGION),
                TAG_CONST => {
                    let ck = rec.u8(S::ConstKind, id as usize);
                    if ck == schema::Const::Leaf as u8 {
                        let v = u32::try_from(rec.u128(S::ConstValue, id as usize)).ok()?;
                        out.push(self.tys.const_int(v));
                    } else if ck == schema::Const::Param as u8 {
                        let idx = rec.u32(S::ConstA, id as usize);
                        out.push(self.tys.param(idx));
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(out)
    }

    pub fn rec_ty(&mut self, rec_id: u16, id: u32) -> Option<Ty> {
        if let Some(ty) = self.ext.ty_memo.get(&(rec_id, id)) {
            return Some(*ty);
        }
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
                let ck = rec.u8(S::ConstKind, b as usize);
                if ck == schema::Const::Leaf as u8 {
                    let len = u32::try_from(rec.u128(S::ConstValue, b as usize)).ok()?;
                    self.tys.array(inner, len)
                } else if ck == schema::Const::Param as u8 {
                    let idx = rec.u32(S::ConstA, b as usize);
                    let p = self.tys.param(idx);
                    self.tys.array_const(inner, p)
                } else {
                    return None;
                }
            }
            schema::Ty::Adt => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args(rec_id, list)?;
                self.tys.adt(def, &args)
            }
            schema::Ty::FnDef => {
                let def = self.def_for_rec_def(rec_id, a)?;
                let args = self.rec_args(rec_id, list)?;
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
                        && let Some(args) = self.rec_args(rec_id, plist)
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
                let args = self.rec_args(rec_id, list)?;
                args.last().copied().unwrap_or(Tys::UNIT)
            }
            schema::Ty::Alias if a == schema::ALIAS_PROJECTION => {
                let def = self.def_for_hash(rec.def_hash(b))?;
                let args = self.rec_args(rec_id, list)?;
                self.tys.intern(K::Alias, def, 0, &args)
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
        let dyn_id = if let Some(&existing) = self.ext.dyn_index.get(&hash) {
            existing
        } else {
            let next = self.ext.dyn_hashes.len() as u32;
            self.ext.dyn_hashes.push(hash);
            self.ext.dyn_preds.push(preds);
            self.ext.dyn_index.insert(hash, next);
            next
        };
        let mut extra = 0u8;
        for (_, _, pargs, term) in &self.ext.dyn_preds[dyn_id as usize] {
            for &a in pargs {
                extra |= self.tys.flags_of(a);
            }
            if let Some(tty) = *term {
                extra |= self.tys.flags_of(tty);
            }
        }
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
                let dyn_id = self.tys.a(ty) as usize;
                let preds = self.ext.dyn_preds[dyn_id].clone();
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

    pub fn dyn_principal_trait(&mut self, dyn_id: u32) -> Option<(u32, Vec<Ty>)> {
        let auto_hashes = [
            self.ext.lang.get("send").copied(),
            self.ext.lang.get("sync").copied(),
            self.ext.lang.get("unpin").copied(),
            self.ext.lang.get("freeze").copied(),
            self.ext.lang.get("sized").copied(),
        ];
        let mut found: Option<(u128, Vec<Ty>)> = None;
        for (pkind, pdef_hash, pargs, _) in self.ext.dyn_preds.get(dyn_id as usize)? {
            if *pkind != 0 || auto_hashes.contains(&Some(*pdef_hash)) {
                continue;
            }
            found = Some((*pdef_hash, pargs.clone()));
            break;
        }
        let (pdef_hash, pargs) = found?;
        if let Some(def) = self.def_for_hash(pdef_hash) {
            return Some((def, pargs));
        }
        if (pdef_hash as usize) < self.def_kind.len() && self.def_kind[pdef_hash as usize] == DefKind::Trait {
            return Some((pdef_hash as u32, pargs));
        }
        None
    }

    pub fn dyn_fn_sig(&mut self, dyn_id: u32) -> Option<(crate::world::ClosureKind, Vec<Ty>, Ty)> {
        let preds = self.ext.dyn_preds.get(dyn_id as usize)?.clone();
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
        for at in rec.csr(S::GenParamStart, generics as usize) {
            if rec.u8(S::ParamKind, at) != schema::PARAM_LIFETIME {
                return false;
            }
        }
        let sized_hash = self.ext.lang.get("sized").copied();
        if let Some(sh) = sized_hash {
            let preds: Vec<u32> = rec.list(rec.u32(S::GenPreds, generics as usize)).collect();
            for pid in preds {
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
        self.trait_items.insert((trait_def, sym), def);
        Some(def)
    }

    pub fn trait_vtable_methods(&mut self, trait_def: u32) -> Vec<u32> {
        let mut methods: Vec<u32> = Vec::new();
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
                        self.def_has_self[def as usize] = true;
                        methods.push(def);
                    }
                }
            }
            return methods;
        }
        let trait_params = self.def_params[trait_def as usize];
        let sized_def = self.lang_def("sized");
        for item in 0..self.def_kind.len() as u32 {
            if self.def_parent[item as usize] == trait_def && self.kind(item) == DefKind::AssocFn && self.def_has_self[item as usize] {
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
                methods.push(item);
            }
        }
        methods
    }

    pub fn supertraits(&mut self, trait_def: u32, args: &[Ty]) -> Vec<(u32, Vec<Ty>)> {
        let mut out: Vec<(u32, Vec<Ty>)> = Vec::new();
        let mut queue: Vec<(u32, Vec<Ty>)> = vec![(trait_def, args.to_vec())];
        let mut head = 0usize;
        while head < queue.len() && out.len() < 32 {
            let (cur, cur_args) = queue[head].clone();
            head += 1;
            if let Some(local_bounds) = self.bounds.get(&cur).cloned() {
                for (bty, super_def, bargs) in local_bounds {
                    if bty == self.tys.param(0) && super_def != cur {
                        let mut sargs = Vec::with_capacity(bargs.len() + 1);
                        sargs.push(cur_args.first().copied().unwrap_or(Ty::NONE));
                        for a in bargs {
                            sargs.push(self.tys.subst(a, &cur_args));
                        }
                        if !out.iter().any(|(d, _)| *d == super_def) {
                            out.push((super_def, sargs.clone()));
                            queue.push((super_def, sargs));
                        }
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
                if super_def == cur || out.iter().any(|(d, _)| *d == super_def) {
                    continue;
                }
                let Some(pargs) = self.rec_args(rec_id, rec.u32(S::PredList, pid)) else {
                    continue;
                };
                if pargs.first().copied() != Some(self_param) {
                    continue;
                }
                let sargs: Vec<Ty> = pargs.iter().map(|&a| self.tys.subst(a, &cur_args)).collect();
                out.push((super_def, sargs.clone()));
                queue.push((super_def, sargs));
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
                && let Some(args) = self.rec_args(rec_id, plist)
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
        let (ck, inputs) = found?;
        Some((ck, inputs, output.unwrap_or(Tys::UNIT)))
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
            let Some(pred_args) = self.rec_args(rec_id, rec.u32(S::PredList, pid)) else {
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
        let rc: Rc<[DefProjection]> = Rc::from(out);
        self.ext.def_projs_cache.insert(def, Rc::clone(&rc));
        rc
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
                let dyn_id = self.tys.a(ty) as usize;
                let auto_hashes = [
                    self.ext.lang.get("send").copied(),
                    self.ext.lang.get("sync").copied(),
                    self.ext.lang.get("unpin").copied(),
                    self.ext.lang.get("freeze").copied(),
                    self.ext.lang.get("sized").copied(),
                ];
                let principal = self.ext.dyn_preds.get(dyn_id).and_then(|preds| {
                    preds
                        .iter()
                        .find(|(pkind, pdef_hash, _, _)| *pkind == 0 && !auto_hashes.contains(&Some(*pdef_hash)))
                        .map(|(_, h, _, _)| *h)
                });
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
                self.def_has_self[def as usize] = has_self;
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
        let &(rec_id, row) = self.ext.def_src.get(&def)?;
        let rec = self.ext.recs[rec_id as usize];
        let extra = rec.def_extra(row);
        (extra != NONE).then_some((rec_id, extra))
    }

    pub fn trait_candidates(&mut self, ty: Ty, name: &str, trait_filter: Option<u128>) -> Rc<[TraitCandidate]> {
        let found = self.trait_candidates_keyed(ty, name, trait_filter, false);
        if !found.is_empty() || trait_filter.is_none() {
            return found;
        }
        self.trait_candidates_keyed(ty, name, trait_filter, true)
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
        let cache_key = (simple_key, name_sym, trait_filter, blanket);
        if let Some(cached) = self.ext.trait_cand_cache.get(&cache_key) {
            return Rc::clone(cached);
        }
        let mut out = Vec::new();
        let blanket_rc;
        let self_pool;
        let impls: &[(u16, u32)] = if blanket {
            blanket_rc = self.blanket_rows(trait_filter.unwrap());
            &blanket_rc
        } else {
            let (pool, s, e) = self.trait_impl_rows_by_self_slice(simple_key);
            self_pool = pool;
            &self_pool[s..e]
        };
        for &(rec_id, row) in impls {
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
                if rec.u8(S::AssocKind, assoc) == schema::ASSOC_FN && rec.str(rec.u32(S::AssocName, assoc)) == name {
                    item = Some((rec.def_hash(rec.u32(S::AssocDef, assoc)), rec.u8(S::AssocFlags, assoc)));
                }
            }
            let Some(trait_def) = self.def_for_hash(trait_hash) else { continue };
            let default = if item.is_none() { self.trait_item(trait_def, name) } else { None };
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
            let Some(trait_args) = self.rec_args(rec_id, rec.u32(S::ImplList, row)) else {
                continue;
            };
            let (method, has_self) = match item {
                Some((hash, flags)) => match self.def_for_hash(hash) {
                    Some(def) => (def, flags & schema::ASSOC_HAS_SELF != 0),
                    None => continue,
                },
                None => default.expect("default trait item"),
            };
            self.def_has_self[method as usize] = has_self;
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
                    if flags & schema::ASSOC_HAS_VALUE == 0 {
                        return None;
                    }
                    let def = self.def_for_hash(rec.def_hash(rec.u32(S::AssocDef, assoc)))?;
                    let has_self = flags & schema::ASSOC_HAS_SELF != 0;
                    self.def_has_self[def as usize] = has_self;
                    return Some((def, has_self));
                }
            }
            None
        })();
        self.ext.trait_item_cache.insert((trait_def, name_sym), res);
        res
    }

    pub fn deref_target(&mut self, ty: Ty) -> Option<(Ty, bool)> {
        let kind = self.tys.kind(ty);
        if kind.is_ref() {
            return Some((self.tys.inner(ty), false));
        }
        if kind != K::Adt || self.ext.recs.is_empty() {
            return None;
        }
        self.sync_ext_caches();
        if let Some(&cached) = self.ext.deref_cache.get(&ty) {
            return cached;
        }
        let res = self.deref_target_uncached(ty);
        self.ext.deref_cache.insert(ty, res);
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
                let ty_id = rec.def_type(rec.u32(S::AssocDef, assoc));
                if ty_id != NONE {
                    value = self.rec_ty(rec_id, ty_id);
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
        let self_ty = *args.first()?;
        let has_local_impls = !self.def_hash.contains_key(&trait_def)
            || self.trait_impls_non_adt.contains_key(&trait_def)
            || self.trait_impls.contains_key(&trait_def);
        if has_local_impls {
            let assoc_sym = self.def_name[assoc as usize];
            let mut local_specific = None;
            let mut local_blanket = None;
            for &imp in &*self.trait_impls_for_owned(trait_def, self_ty) {
                let Some(impl_self) = self.impl_self.get(&imp).copied() else {
                    continue;
                };
                let mut binds = Vec::new();
                if !self.match_ty(impl_self, self_ty, &mut binds) {
                    continue;
                }
                let mut impl_args = self.impl_trait.get(&imp).map(|(_, a)| a.clone()).unwrap_or_default();
                if impl_args.is_empty() && args.len() == 2 && self.trait_defaults_rhs_to_self(trait_def) {
                    impl_args.push(impl_self);
                }
                if impl_args.len() + 1 != args.len() || !impl_args.iter().zip(&args[1..]).all(|(a, b)| self.match_ty(*a, *b, &mut binds)) {
                    continue;
                }
                let count = self.def_params[imp as usize] as usize;
                if binds.len() > count {
                    continue;
                }
                for bind in &mut binds {
                    if bind.is_none() {
                        *bind = Tys::REGION;
                    }
                }
                binds.resize(count, Tys::REGION);
                if let Some(&item) = self.impl_items.get(&(imp, assoc_sym)) {
                    let raw = self.def_ty[item as usize];
                    if !raw.is_none() {
                        let subst = self.tys.subst(raw, &binds);
                        if self.tys.kind(impl_self) == K::Param {
                            local_blanket = Some(subst);
                        } else {
                            local_specific = Some(subst);
                        }
                    }
                }
            }
            if let Some(found) = local_specific.or(local_blanket) {
                let value = self.normalize_deep(found);
                if self.tys.kind(value) != K::Alias {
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
        let value = self.normalize_deep(value);
        if self.tys.kind(value) == K::Alias {
            return None;
        }
        Some(value)
    }

    pub fn normalize_deep(&mut self, ty: Ty) -> Ty {
        if !self.tys.has_alias_or_opaque(ty) {
            return ty;
        }
        let kind = self.tys.kind(ty);
        match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old = self.tys.inner(ty);
                let inner = self.normalize_deep(old);
                if inner == old {
                    return ty;
                }
                let b = self.tys.b(ty);
                self.tys.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.tys.inner(ty);
                let old_len = Ty(self.tys.b(ty));
                let inner = self.normalize_deep(old_inner);
                let len = self.normalize_deep(old_len);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.tys.array_const(inner, len)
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
                        let na = self.normalize_deep(orig[i]);
                        changed |= na != orig[i];
                        stack_buf[i] = na;
                    }
                    &stack_buf[..count]
                } else {
                    heap_buf.reserve(count);
                    for &arg in orig.iter() {
                        let na = self.normalize_deep(arg);
                        changed |= na != arg;
                        heap_buf.push(na);
                    }
                    &heap_buf
                };
                if kind == K::Adt
                    && let Some(&concrete) = self.opaque_concrete.get(&a)
                {
                    let sub = self.tys.subst(concrete, norm_args);
                    return self.normalize_deep(sub);
                }
                let rebuilt = if changed { self.tys.intern(kind, a, b, norm_args) } else { ty };
                if kind == K::Alias && !self.tys.has_param(rebuilt) {
                    if let Some(norm) = self.normalize_assoc(a, norm_args)
                        && norm != rebuilt
                    {
                        return self.normalize_deep(norm);
                    }
                    return rebuilt;
                }
                rebuilt
            }
            _ => ty,
        }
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
        let ty = if self.tys.kind(ty) == K::Alias && !self.tys.has_param(ty) {
            self.normalize_deep(ty)
        } else {
            ty
        };
        if trait_args.is_empty() {
            self.sync_ext_caches();
            let assoc_sym = self.syms.intern(assoc);
            let cache_key = (trait_hash, ty, assoc_sym);
            if let Some(&cached) = self.ext.assoc_cache.get(&cache_key) {
                return cached;
            }
            let res = self.normalize_with_uncached(trait_hash, ty, trait_args, assoc);
            if !self.tys.has_infer(ty) && !res.is_some_and(|t| self.tys.has_infer(t)) {
                self.ext.assoc_cache.insert(cache_key, res);
            }
            return res;
        }
        self.normalize_with_uncached(trait_hash, ty, trait_args, assoc)
    }

    fn normalize_with_uncached(&mut self, trait_hash: u128, ty: Ty, trait_args: &[Ty], assoc: &str) -> Option<Ty> {
        if self.tys.kind(ty).is_infer() {
            return None;
        }
        if self.tys.kind(ty) == K::Adt {
            let def = self.tys.a(ty);
            if self.kind(def) == DefKind::Opaque {
                let oargs = self.tys.args_of(ty).to_vec();
                let assoc_sym = self.syms.intern(assoc);
                if let Some(trait_def) = self.def_for_hash(trait_hash) {
                    if let Some(projs) = self.opaque_proj.get(&def).cloned() {
                        for (td, asym, eq_ty) in &projs {
                            if *td == trait_def && *asym == assoc_sym {
                                return Some(self.tys.subst(*eq_ty, &oargs));
                            }
                        }
                    }
                    let is_into_iter = self.path(trait_def) == "core::iter::traits::collect::IntoIterator"
                        || self.trait_hash_of("core::iter::IntoIterator") == Some(trait_hash);
                    if is_into_iter {
                        let iter_def = self.ext.lang.get("iterator").copied().and_then(|h| self.def_for_hash(h));
                        let has_iter =
                            iter_def.is_some_and(|id| self.opaque_bounds.get(&def).is_some_and(|b| b.iter().any(|(td, _)| *td == id)));
                        if has_iter {
                            if assoc == "IntoIter" {
                                return Some(ty);
                            }
                            if assoc == "Item"
                                && let Some(id) = iter_def
                                && let Some(projs) = self.opaque_proj.get(&def).cloned()
                            {
                                for (td, asym, eq_ty) in &projs {
                                    if *td == id && *asym == assoc_sym {
                                        return Some(self.tys.subst(*eq_ty, &oargs));
                                    }
                                }
                            }
                        }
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
                if let Some(&item) = self.impl_items.get(&(imp, assoc_sym)) {
                    let target = self.def_ty[item as usize];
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
                            binds.extend_from_slice(gat_args);
                            return Some(self.tys.subst(target, &binds));
                        }
                    }
                }
            }
        }
        let mut found = None;
        for blanket in [false, true] {
            let blanket_rc;
            let self_pool;
            let rows: &[(u16, u32)] = if blanket {
                blanket_rc = self.blanket_rows(trait_hash);
                &blanket_rc
            } else if let Some(key) = self.simple_key(ty) {
                let (pool, s, e) = self.trait_impl_rows_by_self_slice(key);
                self_pool = pool;
                &self_pool[s..e]
            } else {
                &[]
            };
            for &(rec_id, row) in rows {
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
                let gat_args: &[Ty] = if !trait_args.is_empty() {
                    let Some(impl_args) = self.rec_args(rec_id, rec.u32(S::ImplList, row as usize)) else {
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
                let mut full_binds = binds;
                full_binds.extend_from_slice(gat_args);
                let next = self.impl_assoc_type((rec_id, row), assoc, &full_binds);
                let next_ty = next?;
                if let Some(prev) = found {
                    if prev != next_ty {
                        return None;
                    }
                } else {
                    found = Some(next_ty);
                }
            }
            if found.is_some() {
                return found;
            }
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
                    let Some(pred_args) = self.rec_args(rec_id, rec.u32(S::PredList, pred)) else {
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
                for i in start as usize..end as usize {
                    let (rec_id, row) = self.ext.impls_by_self_pool[i];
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
            let args = self.rec_args(rec_id, rec.u32(S::ImplList, row as usize))?;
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
                let args = self.rec_args(rec_id, rec.u32(S::PredList, pred))?;
                out.push((trait_hash, args));
            }
            Some(Rc::new(out))
        })();
        self.ext.impl_preds_cache.insert((rec_id, row), res.clone());
        res
    }

    pub fn lang_def(&mut self, name: &str) -> Option<u32> {
        let hash = self.ext.lang.get(name).copied().or_else(|| match name {
            "eq" => self.trait_hash_of("core::cmp::PartialEq"),
            "partial_ord" => self.trait_hash_of("core::cmp::PartialOrd"),
            "ord" => self.trait_hash_of("core::cmp::Ord"),
            "clone" => self.trait_hash_of("core::clone::Clone"),
            _ => None,
        })?;
        self.def_for_hash(hash)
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
                    self.def_has_self[def as usize] = rec.u8(S::AssocFlags, assoc) & schema::ASSOC_HAS_SELF != 0;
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
                for (&(parent, sym), &item) in &self.impl_items {
                    if self.kind(parent) == DefKind::Trait && self.kind(item) == DefKind::AssocFn && self.def_has_self[item as usize] {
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
                for (sym, hash) in pairs {
                    if let Some(def) = self.def_for_hash(hash) {
                        self.def_has_self[def as usize] = true;
                        out.push((sym, def));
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
        let name = self.syms.str(sym);
        let table = if types { PRELUDE_TYPES } else { PRELUDE_VALUES };
        let path = table.iter().find(|(n, _)| *n == name).map(|(_, p)| *p);
        let res = path.and_then(|p| self.path_def(p));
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
            return binds[index] == concrete;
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
        if kind != self.tys.kind(concrete)
            || self.tys.a(pattern) != self.tys.a(concrete) && !matches!(kind, K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array)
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

    fn trait_defaults_rhs_to_self(&self, trait_def: u32) -> bool {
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

    pub fn resolve_trait_call(&mut self, method: u32, args: &[Ty]) -> Option<(u32, Vec<Ty>)> {
        let trait_def = self.def_parent[method as usize];
        if trait_def == NONE || self.kind(trait_def) != DefKind::Trait || args.is_empty() {
            return Some((method, args.to_vec()));
        }
        let trait_count = self.def_params[trait_def as usize] as usize;
        if args.len() < trait_count {
            return None;
        }
        let norm_args: Vec<Ty> = args.iter().map(|&a| self.normalize_deep(a)).collect();
        let args = &norm_args;
        let self_ty = args[0];
        let trait_args = &args[..trait_count];
        let own = &args[trait_count..];
        let name = self.name(method).to_string();
        let sym = self.syms.intern(&name);
        let mut found_specific: Vec<(u32, Vec<Ty>)> = Vec::new();
        let mut found_blanket: Vec<(u32, Vec<Ty>)> = Vec::new();
        for &imp in &*self.trait_impls_for_owned(trait_def, self_ty) {
            let Some(impl_self) = self.impl_self.get(&imp).copied() else {
                continue;
            };
            let mut binds = Vec::new();
            if !self.match_ty(impl_self, self_ty, &mut binds) {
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
                    .all(|(a, b)| self.match_ty(*a, *b, &mut binds))
            {
                continue;
            }
            let count = self.def_params[imp as usize] as usize;
            if binds.len() > count {
                continue;
            }
            for bind in &mut binds {
                if bind.is_none() {
                    *bind = Tys::REGION;
                }
            }
            binds.resize(count, Tys::REGION);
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
            } else {
                found_specific.push(entry);
            }
        }
        let mut found = if !found_specific.is_empty() {
            found_specific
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
                let candidates = self.trait_candidates_keyed(self_ty, &name, Some(trait_hash), blanket);
                for candidate in candidates.iter() {
                    binds.clear();
                    if !self.match_ty(candidate.self_ty, self_ty, &mut binds) {
                        continue;
                    }
                    if candidate.trait_args.len() != trait_args.len()
                        || !candidate
                            .trait_args
                            .iter()
                            .zip(trait_args)
                            .all(|(a, b)| self.match_ty(*a, *b, &mut binds))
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
            if dedup.len() > 1 && dedup.iter().any(|item| !item.3) {
                dedup.retain(|item| !item.3);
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
                        i_matches_j && !j_matches_i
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
        if found.len() != 1 {
            if deps_strict() {
                panic!(
                    "NANORUST_FRONT_STRICT deps resolve_trait_call failed: trait={} method={} candidates={}",
                    self.name(trait_def),
                    name,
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
                    self.ext.mono_recs.push(id);
                }
                if rec.rows(S::LayTy) > 0 {
                    self.ext.layout_recs.push(id);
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
                let Some(list) = self.rec_args(rec_id, list_id) else {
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
        let mut order: Vec<u16> = self.ext.mono_recs[start..end].to_vec();
        order.sort_by_key(|rec_id| Some(*rec_id) != local && !self.ext.local_shards.contains(rec_id));
        for rec_id in order {
            let rec = self.ext.recs[rec_id as usize];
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
                        if !matches!(tk, schema::Ty::Adt | schema::Ty::Closure) || rec.ty_ops(payload)[0] != rd {
                            continue;
                        }
                    }
                }
                let Some(list) = self.rec_args(rec_id, list_id) else {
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
        for &rec_id in &self.ext.mono_recs {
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
            let Some(list) = self.rec_args(rec_id, rec.u32(S::MonoList, row as usize)) else {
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
        let idx = ty.0 as usize;
        if idx >= self.ext.drop_memo.len() {
            self.ext.drop_memo.resize(idx + 1, 0);
        }
        self.ext.drop_memo[idx] = val;
    }

    pub fn needs_drop(&mut self, ty: Ty) -> Option<bool> {
        if let Some(&cached) = self.ext.drop_memo.get(ty.0 as usize)
            && cached != 0
        {
            return Some(cached == 2);
        }
        if !self.ext.layout_recs.is_empty() && self.layout_id(ty).is_none() && self.tys.kind(ty) == K::Adt {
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
                if self.kind(def) == DefKind::Opaque {
                    if let Some(&concrete) = self.opaque_concrete.get(&def) {
                        let args = self.tys.args_of(ty).to_vec();
                        let sub = self.tys.subst(concrete, &args);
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
                            let field = self.tys.subst(field, &args);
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

fn generics_count(rec: &Record, generics: u32) -> u32 {
    if generics == NONE {
        return 0;
    }
    let parent = rec.u32(S::GenParent, generics as usize);
    generics_count(rec, parent) + rec.csr(S::GenParamStart, generics as usize).len() as u32
}

fn generics_kinds(rec: &Record, generics: u32, out: &mut Vec<u8>) {
    if generics == NONE {
        return;
    }
    generics_kinds(rec, rec.u32(S::GenParent, generics as usize), out);
    for at in rec.csr(S::GenParamStart, generics as usize) {
        out.push(rec.u8(S::ParamKind, at));
    }
}
