use crate::ty::{K, Ty, Tys};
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

#[derive(Default)]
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
    pub def_has_self: Vec<bool>,
    pub def_variants: Vec<Vec<u32>>,
    pub def_variant_idx: FastMap<u32, u32>,
    pub def_fields: Vec<Vec<Field>>,
    pub def_discr: Vec<u128>,
    pub def_ctor_fn: Vec<bool>,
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
    pub layout_of: Vec<u32>,
    pub monos: FastMap<(u32, Ty), u32>,
    pub mono: Vec<Mono>,
    pub prelude: Vec<u32>,
    pub overflow_checks: bool,
    pub unwind: bool,
    pub exported: bool,
    pub def_hash: FastMap<u32, u128>,
    pub panic_symbols: std::collections::HashMap<String, (String, Signature)>,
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
        self.def_has_self.push(false);
        self.def_variants.push(Vec::new());
        self.def_fields.push(Vec::new());
        self.def_discr.push(0);
        self.def_ctor_fn.push(false);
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
        let id = *self.layout_of.get(ty.0 as usize)?;
        if id == NONE { None } else { Some(id) }
    }

    #[inline]
    pub fn set_layout_id(&mut self, ty: Ty, id: u32) {
        let idx = ty.0 as usize;
        if idx >= self.layout_of.len() {
            self.layout_of.resize(idx + 1, NONE);
        }
        self.layout_of[idx] = id;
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
}
