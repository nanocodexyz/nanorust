pub const NONE: u32 = u32::MAX;
pub const ID_MAX: u32 = (1 << 30) - 1;

pub const TAG_TY: u32 = 0;
pub const TAG_REGION: u32 = 1;
pub const TAG_CONST: u32 = 2;
pub const TAG_PRED: u32 = 3;

pub fn tagged(tag: u32, id: u32) -> u32 {
    assert!(tag <= TAG_PRED);
    assert!(id <= ID_MAX, "export id {id} past the tagged bound");
    (id << 2) | tag
}

pub fn untag(value: u32) -> (u32, u32) {
    (value & 3, value >> 2)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Int,
    Def,
    Ty,
    Region,
    Const,
    Str,
    Arg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Ty {
    Bool,
    Char,
    Int,
    Uint,
    Float,
    Str,
    Never,
    Adt,
    Foreign,
    Array,
    Slice,
    RawPtr,
    Ref,
    FnDef,
    FnPtr,
    Dynamic,
    Closure,
    CoroutineClosure,
    Coroutine,
    CoroutineWitness,
    Tuple,
    Alias,
    Param,
    Bound,
    Placeholder,
    Pat,
    UnsafeBinder,
    Error,
}

pub const TY_KINDS: [Ty; 28] = [
    Ty::Bool,
    Ty::Char,
    Ty::Int,
    Ty::Uint,
    Ty::Float,
    Ty::Str,
    Ty::Never,
    Ty::Adt,
    Ty::Foreign,
    Ty::Array,
    Ty::Slice,
    Ty::RawPtr,
    Ty::Ref,
    Ty::FnDef,
    Ty::FnPtr,
    Ty::Dynamic,
    Ty::Closure,
    Ty::CoroutineClosure,
    Ty::Coroutine,
    Ty::CoroutineWitness,
    Ty::Tuple,
    Ty::Alias,
    Ty::Param,
    Ty::Bound,
    Ty::Placeholder,
    Ty::Pat,
    Ty::UnsafeBinder,
    Ty::Error,
];

impl Ty {
    pub fn from_u8(value: u8) -> Option<Ty> {
        TY_KINDS.get(value as usize).copied()
    }

    pub fn ops(self) -> [Op; 3] {
        match self {
            Ty::Adt | Ty::Foreign | Ty::FnDef | Ty::Closure | Ty::CoroutineClosure | Ty::Coroutine | Ty::CoroutineWitness => {
                [Op::Def, Op::Int, Op::Int]
            }
            Ty::Array => [Op::Ty, Op::Const, Op::Int],
            Ty::Slice | Ty::RawPtr | Ty::Pat => [Op::Ty, Op::Int, Op::Int],
            Ty::Ref => [Op::Ty, Op::Int, Op::Region],
            Ty::FnPtr => [Op::Int, Op::Int, Op::Str],
            Ty::Dynamic => [Op::Region, Op::Int, Op::Int],
            Ty::Alias => [Op::Int, Op::Def, Op::Int],
            Ty::Param => [Op::Int, Op::Str, Op::Int],
            _ => [Op::Int, Op::Int, Op::Int],
        }
    }
}

pub const INT_ISIZE: u32 = 0;
pub const INT_I8: u32 = 1;
pub const INT_I16: u32 = 2;
pub const INT_I32: u32 = 3;
pub const INT_I64: u32 = 4;
pub const INT_I128: u32 = 5;
pub const FLOAT_F16: u32 = 0;
pub const FLOAT_F32: u32 = 1;
pub const FLOAT_F64: u32 = 2;
pub const FLOAT_F128: u32 = 3;

pub const ALIAS_PROJECTION: u32 = 0;
pub const ALIAS_INHERENT: u32 = 1;
pub const ALIAS_OPAQUE: u32 = 2;
pub const ALIAS_FREE: u32 = 3;

pub const FN_PTR_UNSAFE: u32 = 1;
pub const FN_PTR_VARIADIC: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Region {
    Static,
    Erased,
    EarlyParam,
    Bound,
    LateParam,
    Placeholder,
    Var,
    Error,
}

impl Region {
    pub fn ops(self) -> [Op; 2] {
        match self {
            Region::EarlyParam => [Op::Int, Op::Str],
            _ => [Op::Int, Op::Int],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Const {
    Param,
    Leaf,
    Branch,
    Unevaluated,
    Bound,
    Expr,
    Error,
    Placeholder,
    Infer,
}

impl Const {
    pub fn ops(self) -> [Op; 2] {
        match self {
            Const::Param => [Op::Int, Op::Str],
            Const::Leaf | Const::Branch => [Op::Ty, Op::Int],
            Const::Unevaluated => [Op::Def, Op::Int],
            _ => [Op::Int, Op::Int],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Pred {
    Trait,
    Projection,
    TypeOutlives,
    RegionOutlives,
    ConstArgHasType,
    ExTrait,
    ExProjection,
    ExAuto,
    WellFormed,
    HostEffect,
    Other,
}

impl Pred {
    pub fn term_op(self) -> Op {
        match self {
            Pred::Projection | Pred::ExProjection => Op::Arg,
            _ => Op::Int,
        }
    }
}

pub const POLARITY_POSITIVE: u32 = 0;
pub const POLARITY_NEGATIVE: u32 = 1;
pub const POLARITY_RESERVATION: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DefKind {
    Other,
    Mod,
    Struct,
    Union,
    Enum,
    Variant,
    Trait,
    TyAlias,
    ForeignTy,
    TraitAlias,
    AssocTy,
    TyParam,
    Fn,
    Const,
    ConstParam,
    Static,
    Ctor,
    AssocFn,
    AssocConst,
    Macro,
    ExternCrate,
    Use,
    ForeignMod,
    AnonConst,
    InlineConst,
    OpaqueTy,
    Field,
    LifetimeParam,
    GlobalAsm,
    Impl,
    Closure,
    SyntheticCoroutineBody,
}

pub const DEF_FOREIGN: u8 = 1;
pub const DEF_PUBLIC: u8 = 2;
pub const DEF_MIR: u8 = 4;
pub const DEF_INLINE: u8 = 8;
pub const DEF_CONST_FN: u8 = 16;
pub const DEF_UNSAFE: u8 = 32;

pub const PARAM_LIFETIME: u8 = 0;
pub const PARAM_TYPE: u8 = 1;
pub const PARAM_CONST: u8 = 2;

pub const ADT_STRUCT: u8 = 0;
pub const ADT_ENUM: u8 = 1;
pub const ADT_UNION: u8 = 2;

pub const REPR_C: u32 = 1;
pub const REPR_TRANSPARENT: u32 = 2;
pub const REPR_SIMD: u32 = 4;
pub const REPR_LINEAR: u32 = 8;
pub const REPR_PACKED: u32 = 16;
pub const REPR_ALIGN: u32 = 32;
pub const REPR_INT: u32 = 64;
pub const REPR_NON_EXHAUSTIVE: u32 = 128;
pub const REPR_INT_SHIFT: u32 = 8;
pub const REPR_PACK_SHIFT: u32 = 16;
pub const REPR_ALIGN_SHIFT: u32 = 24;

pub const CTOR_NONE: u8 = 0;
pub const CTOR_FN: u8 = 1;
pub const CTOR_CONST: u8 = 2;

pub const TRAIT_AUTO: u32 = 1;
pub const TRAIT_MARKER: u32 = 2;
pub const TRAIT_UNSAFE: u32 = 4;
pub const TRAIT_DYN_COMPATIBLE: u32 = 8;
pub const TRAIT_FUNDAMENTAL: u32 = 16;

pub const IMPL_NEGATIVE: u32 = 1;
pub const IMPL_RESERVATION: u32 = 2;
pub const IMPL_DEFAULT: u32 = 4;
pub const IMPL_UNSAFE: u32 = 8;

pub const ASSOC_FN: u8 = 0;
pub const ASSOC_TYPE: u8 = 1;
pub const ASSOC_CONST: u8 = 2;
pub const ASSOC_HAS_VALUE: u8 = 1;
pub const ASSOC_FINAL: u8 = 2;
pub const ASSOC_HAS_SELF: u8 = 4;
pub const ASSOC_RPITIT: u8 = 8;

pub const PRIM_INT: u8 = 0;
pub const PRIM_FLOAT: u8 = 0x40;
pub const PRIM_POINTER: u8 = 0x80;
pub const PRIM_SIGNED: u8 = 0x20;
pub const SCALAR_UNION: u8 = 1;

pub const REPR_UNINHABITED: u8 = 0;
pub const REPR_SCALAR: u8 = 1;
pub const REPR_SCALAR_PAIR: u8 = 2;
pub const REPR_SIMD_VECTOR: u8 = 3;
pub const REPR_MEMORY: u8 = 4;
pub const REPR_MEMORY_SIZED: u8 = 5;
pub const REPR_SCALABLE_VECTOR: u8 = 6;

pub const FIELDS_PRIMITIVE: u8 = 0;
pub const FIELDS_UNION: u8 = 1;
pub const FIELDS_ARRAY: u8 = 2;
pub const FIELDS_ARBITRARY: u8 = 3;

pub const VARIANTS_EMPTY: u8 = 0;
pub const VARIANTS_SINGLE: u8 = 1;
pub const VARIANTS_DIRECT: u8 = 2;
pub const VARIANTS_NICHE: u8 = 3;

pub const MONO_ITEM: u8 = 0;
pub const MONO_STATIC: u8 = 1;
pub const MONO_ASM: u8 = 2;
pub const MONO_SHIM: u8 = 3;

pub const PASS_IGNORE: u8 = 0;
pub const PASS_DIRECT: u8 = 1;
pub const PASS_PAIR: u8 = 2;
pub const PASS_CAST: u8 = 3;
pub const PASS_INDIRECT: u8 = 4;
pub const PASS_INDIRECT_ON_STACK: u8 = 5;
pub const PASS_INDIRECT_UNSIZED: u8 = 6;

pub const ABI_VARIADIC: u8 = 1;
pub const ABI_CAN_UNWIND: u8 = 2;
