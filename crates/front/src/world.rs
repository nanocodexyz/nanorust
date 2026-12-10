use crate::ty::{K, Ty, Tys};
use nanorust_index::{DenseBitSet, IndexVec};
use nanorust_ir::{FastMap, FastSet, Signature};

pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum DefKind {
    Crate,
    Mod,
    Fn,
    AssocFn,
    Struct,
    Enum,
    Union,
    Variant,
    Const,
    AssocConst,
    Static,
    Trait,
    Impl,
    TyAlias,
    AssocTy,
    Use,
    Macro,
    Foreign,
    Opaque,
}

#[derive(Clone, Default)]
pub struct Syms {
    pub text: Vec<Box<str>>,
    map: FastMap<Box<str>, u32>,
}

impl Syms {
    pub fn intern(&mut self, text: &str) -> u32 {
        if let Some(id) = self.map.get(text) {
            return *id;
        }
        let id = self.text.len() as u32;
        self.text.push(text.into());
        self.map.insert(text.into(), id);
        id
    }

    pub fn get(&self, text: &str) -> Option<u32> {
        self.map.get(text).copied()
    }

    pub fn str(&self, sym: u32) -> &str {
        &self.text[sym as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
    Ptr,
}

impl Prim {
    pub fn bytes(self) -> u32 {
        match self {
            Prim::I8 => 1,
            Prim::I16 => 2,
            Prim::I32 | Prim::F32 => 4,
            Prim::I64 | Prim::F64 | Prim::Ptr => 8,
            Prim::I128 => 16,
        }
    }

    pub fn ir(self) -> nanorust_ir::Type {
        use nanorust_ir::Type;
        match self {
            Prim::I8 => Type::I8,
            Prim::I16 => Type::I16,
            Prim::I32 => Type::I32,
            Prim::I64 => Type::I64,
            Prim::I128 => Type::I128,
            Prim::F32 => Type::F32,
            Prim::F64 => Type::F64,
            Prim::Ptr => Type::Ptr,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Scalar {
    pub prim: Prim,
    pub signed: bool,
    pub valid_lo: u128,
    pub valid_hi: u128,
}

impl Scalar {
    pub fn int(prim: Prim, signed: bool) -> Scalar {
        let mask = if prim.bytes() == 16 {
            u128::MAX
        } else {
            (1u128 << (prim.bytes() * 8)) - 1
        };
        Scalar {
            prim,
            signed,
            valid_lo: 0,
            valid_hi: mask,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    Uninhabited,
    Scalar(Scalar),
    Pair(Scalar, Scalar),
    Memory,
    Unsized,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Encoding {
    Direct,
    Niche { untagged: u32, lo: u32, hi: u32, start: u128 },
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub size: u64,
    pub align: u32,
    pub repr: Repr,
    pub offsets: Vec<u64>,
    pub variant: u32,
    pub tag: Option<(Scalar, u64, Encoding)>,
    pub variants: Vec<u32>,
    pub flags: Option<u8>,
}

impl Layout {
    pub fn scalar(scalar: Scalar) -> Layout {
        let bytes = scalar.prim.bytes();
        Layout {
            size: bytes as u64,
            align: bytes,
            repr: Repr::Scalar(scalar),
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        }
    }

    pub fn is_zst(&self) -> bool {
        self.size == 0 && self.repr != Repr::Unsized
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    Ignore,
    Direct,
    Pair,
    Cast,
    Indirect,
    IndirectOnStack,
    Unsupported,
}

#[derive(Clone, Debug)]
pub struct Mono {
    pub symbol: String,
    pub sig: Signature,
    pub args: Vec<Pass>,
    pub ret: Pass,
    pub local: bool,
    pub arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    pub ret_cast: Vec<(u64, nanorust_ir::Type)>,
    pub can_unwind: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub name: u32,
    pub ty: Ty,
    pub def: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StdInitKind {
    Once,
    OnceLock,
    Mutex(Box<ConstVal>),
    RwLock(Box<ConstVal>),
    VecEmpty,
    BTreeMapEmpty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstVal {
    Int(u128),
    Float(u64),
    Bool(bool),
    Char(u32),
    Str(String),
    Bytes(Vec<u8>),
    Array(Vec<ConstVal>),
    Repeat(Box<ConstVal>, usize),
    Tuple(Vec<ConstVal>),
    Struct(u32, Vec<ConstVal>),
    Ref(Box<ConstVal>),
    StdInit(StdInitKind),
    RawBytes(Vec<u8>),
    Uninit,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CaptureMode {
    ByValue,
    ByRef,
    ByMutRef,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
}

#[derive(Clone, Copy, Debug)]
pub struct ClosureCapture {
    pub local: u32,
    pub mode: CaptureMode,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct ClosureInfo {
    pub parent_def: u32,
    pub node: u32,
    pub kind: ClosureKind,
    pub is_move: bool,
    pub captures: Vec<ClosureCapture>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub body: u32,
    pub param_nodes: Vec<u32>,
}

#[derive(Default)]
pub struct World {
    pub tys: Tys,
    pub syms: Syms,
    pub def_kind: Vec<DefKind>,
    pub def_name: Vec<u32>,
    pub def_parent: Vec<u32>,
    pub def_params: Vec<u32>,
    pub def_ty: Vec<Ty>,
    pub def_node: Vec<u32>,
    pub def_has_self: DenseBitSet<u32>,
    pub def_variants: Vec<Vec<u32>>,
    pub def_variant_idx: FastMap<u32, u32>,
    pub def_fields: Vec<Vec<Field>>,
    pub def_discr: Vec<u128>,
    pub def_ctor_fn: DenseBitSet<u32>,
    pub types_ns: FastMap<(u32, u32), u32>,
    pub values_ns: FastMap<(u32, u32), u32>,
    pub impl_trait: FastMap<u32, (u32, Vec<Ty>)>,
    pub impl_self: FastMap<u32, Ty>,
    pub impl_items: FastMap<(u32, u32), u32>,
    pub inherent: FastMap<u32, Vec<u32>>,
    pub prim_inherent: FastMap<K, Vec<u32>>,
    pub trait_impls: FastMap<u32, Vec<u32>>,
    pub trait_impls_by_adt: FastMap<(u32, u32), Vec<u32>>,
    pub trait_impls_non_adt: FastMap<u32, Vec<u32>>,
    pub trait_impls_by_method: FastMap<u32, Vec<u32>>,
    pub trait_items: FastMap<(u32, u32), u32>,
    pub tls_statics: FastMap<u32, u32>,
    pub lang: FastMap<u32, u32>,
    pub layouts: Vec<std::rc::Rc<Layout>>,
    pub layout_of: IndexVec<Ty, u32>,
    pub monos: FastMap<(u32, Ty), u32>,
    pub mono: Vec<Mono>,
    pub prelude: Vec<u32>,
    pub overflow_checks: bool,
    pub unwind: bool,
    pub exported: bool,
    pub def_hash: FastMap<u32, u128>,
    pub panic_symbols: std::collections::BTreeMap<String, (String, Signature)>,
    pub ext: crate::deps::Ext,
    pub bounds: FastMap<u32, Vec<(Ty, u32, Vec<Ty>)>>,
    pub proj_bounds: FastMap<u32, Vec<(Ty, u32, u32, Ty)>>,
    pub const_values: FastMap<u32, ConstVal>,
    pub closures: Vec<ClosureInfo>,
    pub closures_by_parent: FastMap<u32, Vec<u32>>,
    pub extern_symbols: FastMap<u32, String>,
    pub foreign_defs: FastSet<u32>,
    pub workspace_crates: FastMap<u32, u32>,
    pub opaque_owner: FastMap<u32, u32>,
    pub opaque_concrete: FastMap<u32, Ty>,
    pub opaque_bounds: FastMap<u32, Vec<(u32, Vec<Ty>)>>,
    pub opaque_proj: FastMap<u32, Vec<(u32, u32, Ty)>>,
    pub async_fns: FastSet<u32>,
}

impl World {
    pub fn new() -> World {
        let mut world = World {
            overflow_checks: true,
            unwind: true,
            ..World::default()
        };
        let name = world.syms.intern("crate");
        world.add_def(DefKind::Crate, name, NONE, NONE);
        world
    }

    pub fn add_def(&mut self, kind: DefKind, name: u32, parent: u32, node: u32) -> u32 {
        let id = self.def_kind.len() as u32;
        self.def_kind.push(kind);
        self.def_name.push(name);
        self.def_parent.push(parent);
        self.def_params.push(0);
        self.def_ty.push(Ty::NONE);
        self.def_node.push(node);
        self.def_has_self.resize(self.def_has_self.domain_size() + 1);
        self.def_variants.push(Vec::new());
        self.def_fields.push(Vec::new());
        self.def_discr.push(0);
        self.def_ctor_fn.resize(self.def_ctor_fn.domain_size() + 1);
        id
    }

    pub fn kind(&self, def: u32) -> DefKind {
        self.def_kind[def as usize]
    }

    pub fn crate_root_of(&self, mut def: u32) -> u32 {
        while def != NONE {
            if self.def_kind[def as usize] == DefKind::Crate {
                return def;
            }
            def = self.def_parent[def as usize];
        }
        0
    }

    pub fn name(&self, def: u32) -> &str {
        self.syms.str(self.def_name[def as usize])
    }

    pub fn path(&self, def: u32) -> String {
        let mut parts = Vec::new();
        let mut cursor = def;
        while cursor != NONE {
            parts.push(self.name(cursor).to_string());
            cursor = self.def_parent[cursor as usize];
        }
        parts.reverse();
        parts.join("::")
    }

    pub fn has_drop_impl(&self, def: u32) -> bool {
        if let (Some(&drop_trait), Some(&hash)) = (self.ext.lang.get("drop"), self.def_hash.get(&def)) {
            if self.has_trait_impl(drop_trait, hash) {
                return true;
            }
            if let Some(&trait_def) = self.ext.def_of_hash.get(&drop_trait)
                && self.trait_impls_by_adt.contains_key(&(trait_def, def))
            {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn trait_impls_for_owned(&self, trait_def: u32, self_ty: Ty) -> crate::ty::SmallU32s {
        if self.tys.kind(self_ty) == K::Adt {
            let adt = self.tys.a(self_ty);
            let a = self.trait_impls_by_adt.get(&(trait_def, adt)).map(Vec::as_slice).unwrap_or(&[]);
            let b = self.trait_impls_non_adt.get(&trait_def).map(Vec::as_slice).unwrap_or(&[]);
            crate::ty::SmallU32s::from_two(a, b)
        } else {
            let all = self.trait_impls.get(&trait_def).map(Vec::as_slice).unwrap_or(&[]);
            crate::ty::SmallU32s::from_slice(all)
        }
    }

    #[inline]
    pub fn inherent_owned(&self, adt: u32) -> crate::ty::SmallU32s {
        let s = self.inherent.get(&adt).map(Vec::as_slice).unwrap_or(&[]);
        crate::ty::SmallU32s::from_slice(s)
    }

    #[inline]
    pub fn layout_id(&self, ty: Ty) -> Option<u32> {
        let id = *self.layout_of.get(ty)?;
        if id == NONE { None } else { Some(id) }
    }

    #[inline]
    pub fn set_layout_id(&mut self, ty: Ty, id: u32) {
        *self.layout_of.ensure_contains_elem(ty, || NONE) = id;
    }

    pub fn add_mono(&mut self, def: u32, args: Ty, mono: Mono) -> u32 {
        let id = self.mono.len() as u32;
        self.mono.push(mono);
        self.monos.insert((def, args), id);
        id
    }

    pub fn ty_name(&self, ty: Ty) -> String {
        let tys = &self.tys;
        let kind = tys.kind(ty);
        let list = |world: &World, args: &[Ty]| args.iter().map(|arg| world.ty_name(*arg)).collect::<Vec<_>>().join(", ");
        match kind {
            _ if kind <= K::Str => kind.prim_name().to_string(),
            K::Never => "!".to_string(),
            K::Tuple => {
                let args = tys.args_of(ty);
                if args.len() == 1 {
                    format!("({},)", self.ty_name(args[0]))
                } else {
                    format!("({})", list(self, args))
                }
            }
            K::Ref => format!("&{}", self.ty_name(tys.inner(ty))),
            K::RefMut => format!("&mut {}", self.ty_name(tys.inner(ty))),
            K::Ptr => format!("*const {}", self.ty_name(tys.inner(ty))),
            K::PtrMut => format!("*mut {}", self.ty_name(tys.inner(ty))),
            K::Array => format!("[{}; {}]", self.ty_name(tys.inner(ty)), tys.b(ty)),
            K::ConstInt => format!("{}", tys.a(ty)),
            K::ArrayConst => format!("[{}; {}]", self.ty_name(tys.inner(ty)), self.ty_name(Ty(tys.b(ty)))),
            K::Slice => format!("[{}]", self.ty_name(tys.inner(ty))),
            K::Adt | K::FnDef => {
                let args = tys.args_of(ty);
                let head = self.path(tys.a(ty));
                if args.is_empty() {
                    head
                } else {
                    format!("{head}<{}>", list(self, args))
                }
            }
            K::FnPtr => {
                let args = tys.args_of(ty);
                let (output, inputs) = args.split_last().expect("fn pointer output");
                format!("fn({}) -> {}", list(self, inputs), self.ty_name(*output))
            }
            K::Closure => {
                let args = tys.args_of(ty);
                let head = format!("closure#{}", tys.a(ty));
                if args.is_empty() {
                    head
                } else {
                    format!("{head}<{}>", list(self, args))
                }
            }
            K::Param => format!("P{}", tys.a(ty)),
            K::Region => "'_".to_string(),
            K::Alias => format!(
                "<{} as _>::{}",
                self.ty_name(tys.args_of(ty).first().copied().unwrap_or(Ty::NONE)),
                self.name(tys.a(ty))
            ),
            K::Var => format!("?{}", tys.a(ty)),
            K::IntVar => format!("{{integer{}}}", tys.a(ty)),
            K::FloatVar => format!("{{float{}}}", tys.a(ty)),
            other => format!("{other:?}"),
        }
    }

    pub fn extract_delta(&self, base_tys: u32, base_defs: u32, base_dyns: u32) -> WorkerWorldDelta {
        let bt = base_tys as usize;
        let base_args = self.tys.args_start[bt] as usize;
        let kind = self.tys.kind.raw[bt..].to_vec();
        let a = self.tys.a.raw[bt..].to_vec();
        let b = self.tys.b.raw[bt..].to_vec();
        let args_start: Vec<u32> = self.tys.args_start[bt..].iter().map(|&s| s - base_args as u32).collect();
        let args = self.tys.args[base_args..].to_vec();
        let mut new_def_hashes: FastMap<u32, u128> = FastMap::default();
        for (&def, &hash) in &self.def_hash {
            if def >= base_defs {
                new_def_hashes.insert(def, hash);
            }
        }
        for (&def, &(rec_id, row)) in &self.ext.def_src {
            if def >= base_defs {
                let hash = self.ext.recs[rec_id as usize].def_hash(row);
                new_def_hashes.entry(def).or_insert(hash);
            }
        }
        let bd = base_dyns as usize;
        let dyn_hashes = self.ext.dyn_hashes[bd..].to_vec();
        let dyn_preds = self.ext.dyn_preds[bd..].to_vec();
        WorkerWorldDelta {
            base_tys,
            base_defs,
            base_dyns,
            kind,
            a,
            b,
            args_start,
            args,
            new_def_hashes,
            dyn_hashes,
            dyn_preds,
        }
    }

    pub fn translate_ty_from_delta(&mut self, delta: &WorkerWorldDelta, ty: Ty, memo: &mut FastMap<Ty, Ty>) -> Ty {
        if ty.is_none() || ty.0 < delta.base_tys {
            return ty;
        }
        if let Some(&mapped) = memo.get(&ty) {
            return mapped;
        }
        let rel = (ty.0 - delta.base_tys) as usize;
        let kind = delta.kind[rel];
        let raw_a = delta.a[rel];
        let raw_b = delta.b[rel];
        let new_a = match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice | K::ArrayConst => {
                self.translate_ty_from_delta(delta, Ty(raw_a), memo).0
            }
            K::Adt | K::Alias | K::FnDef | K::Foreign => {
                if raw_a >= delta.base_defs {
                    if let Some(&hash) = delta.new_def_hashes.get(&raw_a) {
                        self.def_for_hash(hash).unwrap_or(raw_a)
                    } else {
                        raw_a
                    }
                } else {
                    raw_a
                }
            }
            K::Dyn => {
                if raw_a >= delta.base_dyns {
                    let drel = (raw_a - delta.base_dyns) as usize;
                    let dhash = delta.dyn_hashes[drel];
                    if let Some(&existing) = self.ext.dyn_index.get(&dhash) {
                        existing
                    } else {
                        let preds: Vec<crate::deps::DynPred> = delta.dyn_preds[drel]
                            .iter()
                            .map(|(pk, th, pargs, pty)| {
                                let mpargs = pargs.iter().map(|&t| self.translate_ty_from_delta(delta, t, memo)).collect();
                                let mpty = pty.map(|t| self.translate_ty_from_delta(delta, t, memo));
                                (*pk, *th, mpargs, mpty)
                            })
                            .collect();
                        let id = self.ext.dyn_hashes.len() as u32;
                        self.ext.dyn_hashes.push(dhash);
                        self.ext.dyn_preds.push(preds);
                        self.ext.dyn_index.insert(dhash, id);
                        id
                    }
                } else {
                    raw_a
                }
            }
            _ => raw_a,
        };
        let new_b = if kind == K::ArrayConst {
            self.translate_ty_from_delta(delta, Ty(raw_b), memo).0
        } else {
            raw_b
        };
        let s0 = delta.args_start[rel] as usize;
        let s1 = delta.args_start[rel + 1] as usize;
        let mut new_args = Vec::with_capacity(s1 - s0);
        for &arg in &delta.args[s0..s1] {
            new_args.push(self.translate_ty_from_delta(delta, arg, memo));
        }
        let interned = self.tys.intern(kind, new_a, new_b, &new_args);
        memo.insert(ty, interned);
        interned
    }
}

pub struct WorkerWorldDelta {
    pub base_tys: u32,
    pub base_defs: u32,
    pub base_dyns: u32,
    pub kind: Vec<K>,
    pub a: Vec<u32>,
    pub b: Vec<u32>,
    pub args_start: Vec<u32>,
    pub args: Vec<Ty>,
    pub new_def_hashes: FastMap<u32, u128>,
    pub dyn_hashes: Vec<u128>,
    pub dyn_preds: Vec<Vec<crate::deps::DynPred>>,
}

pub type ImplsBySelfIndex = (Vec<(u16, u32)>, FastMap<u128, (u32, u32)>);

pub struct WorldSnapshot {
    pub base_tys: u32,
    pub base_defs: u32,
    pub base_dyns: u32,
    tys_kind: IndexVec<Ty, K>,
    tys_a: IndexVec<Ty, u32>,
    tys_b: IndexVec<Ty, u32>,
    tys_args_start: Vec<u32>,
    tys_args: Vec<Ty>,
    tys_opaque_defs: FastSet<u32>,
    syms: Syms,
    def_kind: Vec<DefKind>,
    def_name: Vec<u32>,
    def_parent: Vec<u32>,
    def_params: Vec<u32>,
    def_ty: Vec<Ty>,
    def_node: Vec<u32>,
    def_has_self: DenseBitSet<u32>,
    def_variants: Vec<Vec<u32>>,
    def_variant_idx: FastMap<u32, u32>,
    def_fields: Vec<Vec<Field>>,
    def_discr: Vec<u128>,
    def_ctor_fn: DenseBitSet<u32>,
    types_ns: FastMap<(u32, u32), u32>,
    values_ns: FastMap<(u32, u32), u32>,
    impl_trait: FastMap<u32, (u32, Vec<Ty>)>,
    impl_self: FastMap<u32, Ty>,
    impl_items: FastMap<(u32, u32), u32>,
    inherent: FastMap<u32, Vec<u32>>,
    prim_inherent: FastMap<K, Vec<u32>>,
    trait_impls: FastMap<u32, Vec<u32>>,
    trait_impls_by_adt: FastMap<(u32, u32), Vec<u32>>,
    trait_impls_non_adt: FastMap<u32, Vec<u32>>,
    trait_impls_by_method: FastMap<u32, Vec<u32>>,
    trait_items: FastMap<(u32, u32), u32>,
    tls_statics: FastMap<u32, u32>,
    lang: FastMap<u32, u32>,
    layouts: Vec<Layout>,
    layout_of: IndexVec<Ty, u32>,
    monos: FastMap<(u32, Ty), u32>,
    mono: Vec<Mono>,
    prelude: Vec<u32>,
    overflow_checks: bool,
    unwind: bool,
    exported: bool,
    def_hash: FastMap<u32, u128>,
    panic_symbols: std::collections::BTreeMap<String, (String, Signature)>,
    bounds: FastMap<u32, Vec<(Ty, u32, Vec<Ty>)>>,
    proj_bounds: FastMap<u32, Vec<(Ty, u32, u32, Ty)>>,
    const_values: FastMap<u32, ConstVal>,
    closures: Vec<ClosureInfo>,
    closures_by_parent: FastMap<u32, Vec<u32>>,
    extern_symbols: FastMap<u32, String>,
    foreign_defs: FastSet<u32>,
    workspace_crates: FastMap<u32, u32>,
    opaque_owner: FastMap<u32, u32>,
    opaque_concrete: FastMap<u32, Ty>,
    opaque_bounds: FastMap<u32, Vec<(u32, Vec<Ty>)>>,
    opaque_proj: FastMap<u32, Vec<(u32, u32, Ty)>>,
    async_fns: FastSet<u32>,
    dep_records: Vec<&'static [u8]>,
    impls_index: Option<ImplsBySelfIndex>,
    ext_def_of_hash: FastMap<u128, u32>,
    ext_def_src: FastMap<u32, (u16, u32)>,
    ext_ty_memo: FastMap<(u16, u32), Ty>,
    ext_adt_loaded: FastMap<u32, bool>,
    ext_drop_memo: IndexVec<Ty, u8>,
    ext_prelude: FastMap<(u32, bool), u32>,
    ext_local_rec: Option<u16>,
    ext_local_shards: FastSet<u16>,
    ext_dyn_hashes: Vec<u128>,
    ext_dyn_preds: Vec<Vec<crate::deps::DynPred>>,
    ext_dyn_index: FastMap<u128, u32>,
    ext_krates: FastSet<String>,
    ext_mono_index: FastMap<u128, FastMap<Ty, (u16, u32)>>,
    ext_mono_recs: Vec<u16>,
    ext_layout_recs: Vec<u16>,
    ext_local_root_def: Option<u32>,
    ext_local_mod_children: Option<FastMap<(u32, String), u32>>,
    ext_upstream_shard_dirs: Vec<std::path::PathBuf>,
    ext_upstream_next_dir: usize,
    ext_implemented_cache: FastMap<(u32, Ty), bool>,
}

impl WorldSnapshot {
    pub fn from_world(world: &World, dep_records: Vec<&'static [u8]>, impls_index: Option<ImplsBySelfIndex>) -> WorldSnapshot {
        WorldSnapshot {
            base_tys: world.tys.len() as u32,
            base_defs: world.def_kind.len() as u32,
            base_dyns: world.ext.dyn_hashes.len() as u32,
            tys_kind: world.tys.kind.clone(),
            tys_a: world.tys.a.clone(),
            tys_b: world.tys.b.clone(),
            tys_args_start: world.tys.args_start.clone(),
            tys_args: world.tys.args.clone(),
            tys_opaque_defs: world.tys.opaque_defs.clone(),
            syms: world.syms.clone(),
            def_kind: world.def_kind.clone(),
            def_name: world.def_name.clone(),
            def_parent: world.def_parent.clone(),
            def_params: world.def_params.clone(),
            def_ty: world.def_ty.clone(),
            def_node: world.def_node.clone(),
            def_has_self: world.def_has_self.clone(),
            def_variants: world.def_variants.clone(),
            def_variant_idx: world.def_variant_idx.clone(),
            def_fields: world.def_fields.clone(),
            def_discr: world.def_discr.clone(),
            def_ctor_fn: world.def_ctor_fn.clone(),
            types_ns: world.types_ns.clone(),
            values_ns: world.values_ns.clone(),
            impl_trait: world.impl_trait.clone(),
            impl_self: world.impl_self.clone(),
            impl_items: world.impl_items.clone(),
            inherent: world.inherent.clone(),
            prim_inherent: world.prim_inherent.clone(),
            trait_impls: world.trait_impls.clone(),
            trait_impls_by_adt: world.trait_impls_by_adt.clone(),
            trait_impls_non_adt: world.trait_impls_non_adt.clone(),
            trait_impls_by_method: world.trait_impls_by_method.clone(),
            trait_items: world.trait_items.clone(),
            tls_statics: world.tls_statics.clone(),
            lang: world.lang.clone(),
            layouts: world.layouts.iter().map(|l| (**l).clone()).collect(),
            layout_of: world.layout_of.clone(),
            monos: world.monos.clone(),
            mono: world.mono.clone(),
            prelude: world.prelude.clone(),
            overflow_checks: world.overflow_checks,
            unwind: world.unwind,
            exported: world.exported,
            def_hash: world.def_hash.clone(),
            panic_symbols: world.panic_symbols.clone(),
            bounds: world.bounds.clone(),
            proj_bounds: world.proj_bounds.clone(),
            const_values: world.const_values.clone(),
            closures: world.closures.clone(),
            closures_by_parent: world.closures_by_parent.clone(),
            extern_symbols: world.extern_symbols.clone(),
            foreign_defs: world.foreign_defs.clone(),
            workspace_crates: world.workspace_crates.clone(),
            opaque_owner: world.opaque_owner.clone(),
            opaque_concrete: world.opaque_concrete.clone(),
            opaque_bounds: world.opaque_bounds.clone(),
            opaque_proj: world.opaque_proj.clone(),
            async_fns: world.async_fns.clone(),
            dep_records,
            impls_index,
            ext_def_of_hash: world.ext.def_of_hash.clone(),
            ext_def_src: world.ext.def_src.clone(),
            ext_ty_memo: world.ext.ty_memo.clone(),
            ext_adt_loaded: world.ext.adt_loaded.clone(),
            ext_drop_memo: world.ext.drop_memo.clone(),
            ext_prelude: world.ext.prelude.clone(),
            ext_local_rec: world.ext.local_rec,
            ext_local_shards: world.ext.local_shards.clone(),
            ext_dyn_hashes: world.ext.dyn_hashes.clone(),
            ext_dyn_preds: world.ext.dyn_preds.clone(),
            ext_dyn_index: world.ext.dyn_index.clone(),
            ext_krates: world.ext.krates.clone(),
            ext_mono_index: world.ext.mono_index.clone(),
            ext_mono_recs: world.ext.mono_recs.clone(),
            ext_layout_recs: world.ext.layout_recs.clone(),
            ext_local_root_def: world.ext.local_root_def,
            ext_local_mod_children: world.ext.local_mod_children.clone(),
            ext_upstream_shard_dirs: world.ext.upstream_shard_dirs.clone(),
            ext_upstream_next_dir: world.ext.upstream_next_dir,
            ext_implemented_cache: world.ext.implemented_cache.clone(),
        }
    }

    pub fn materialize(&self) -> World {
        let mut tys = Tys::default();
        tys.opaque_defs = self.tys_opaque_defs.clone();
        let start = Tys::REGION.0 as usize + 1;
        for ty in self.tys_kind.indices().skip(start) {
            let idx = ty.0 as usize;
            let s0 = self.tys_args_start[idx] as usize;
            let s1 = self.tys_args_start[idx + 1] as usize;
            let interned = tys.intern(self.tys_kind[ty], self.tys_a[ty], self.tys_b[ty], &self.tys_args[s0..s1]);
            debug_assert_eq!(interned, ty);
        }
        let mut world = World {
            tys,
            syms: self.syms.clone(),
            def_kind: self.def_kind.clone(),
            def_name: self.def_name.clone(),
            def_parent: self.def_parent.clone(),
            def_params: self.def_params.clone(),
            def_ty: self.def_ty.clone(),
            def_node: self.def_node.clone(),
            def_has_self: self.def_has_self.clone(),
            def_variants: self.def_variants.clone(),
            def_variant_idx: self.def_variant_idx.clone(),
            def_fields: self.def_fields.clone(),
            def_discr: self.def_discr.clone(),
            def_ctor_fn: self.def_ctor_fn.clone(),
            types_ns: self.types_ns.clone(),
            values_ns: self.values_ns.clone(),
            impl_trait: self.impl_trait.clone(),
            impl_self: self.impl_self.clone(),
            impl_items: self.impl_items.clone(),
            inherent: self.inherent.clone(),
            prim_inherent: self.prim_inherent.clone(),
            trait_impls: self.trait_impls.clone(),
            trait_impls_by_adt: self.trait_impls_by_adt.clone(),
            trait_impls_non_adt: self.trait_impls_non_adt.clone(),
            trait_impls_by_method: self.trait_impls_by_method.clone(),
            trait_items: self.trait_items.clone(),
            tls_statics: self.tls_statics.clone(),
            lang: self.lang.clone(),
            layouts: self.layouts.iter().map(|l| std::rc::Rc::new(l.clone())).collect(),
            layout_of: self.layout_of.clone(),
            monos: self.monos.clone(),
            mono: self.mono.clone(),
            prelude: self.prelude.clone(),
            overflow_checks: self.overflow_checks,
            unwind: self.unwind,
            exported: self.exported,
            def_hash: self.def_hash.clone(),
            panic_symbols: self.panic_symbols.clone(),
            ext: crate::deps::Ext::default(),
            bounds: self.bounds.clone(),
            proj_bounds: self.proj_bounds.clone(),
            const_values: self.const_values.clone(),
            closures: self.closures.clone(),
            closures_by_parent: self.closures_by_parent.clone(),
            extern_symbols: self.extern_symbols.clone(),
            foreign_defs: self.foreign_defs.clone(),
            workspace_crates: self.workspace_crates.clone(),
            opaque_owner: self.opaque_owner.clone(),
            opaque_concrete: self.opaque_concrete.clone(),
            opaque_bounds: self.opaque_bounds.clone(),
            opaque_proj: self.opaque_proj.clone(),
            async_fns: self.async_fns.clone(),
        };
        if !self.dep_records.is_empty() {
            let _ = world.load_records(self.dep_records.clone(), None);
        }
        if let Some((ref pool, ref ranges)) = self.impls_index {
            world.install_impls_by_self_index(pool.clone(), ranges.clone());
        }
        world.ext.def_of_hash = self.ext_def_of_hash.clone();
        world.ext.def_src = self.ext_def_src.clone();
        world.ext.ty_memo = self.ext_ty_memo.clone();
        world.ext.adt_loaded = self.ext_adt_loaded.clone();
        world.ext.drop_memo = self.ext_drop_memo.clone();
        world.ext.prelude = self.ext_prelude.clone();
        world.ext.local_rec = self.ext_local_rec;
        world.ext.local_shards = self.ext_local_shards.clone();
        world.ext.dyn_hashes = self.ext_dyn_hashes.clone();
        world.ext.dyn_preds = self.ext_dyn_preds.clone();
        world.ext.dyn_index = self.ext_dyn_index.clone();
        world.ext.krates = self.ext_krates.clone();
        world.ext.mono_index = self.ext_mono_index.clone();
        world.ext.mono_recs = self.ext_mono_recs.clone();
        world.ext.layout_recs = self.ext_layout_recs.clone();
        world.ext.local_root_def = self.ext_local_root_def;
        world.ext.local_mod_children = self.ext_local_mod_children.clone();
        world.ext.upstream_shard_dirs = self.ext_upstream_shard_dirs.clone();
        world.ext.upstream_next_dir = self.ext_upstream_next_dir;
        world.ext.implemented_cache = self.ext_implemented_cache.clone();
        world
    }
}
