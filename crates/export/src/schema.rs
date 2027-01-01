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
    pub fn from_u8(value: u8) -> Option<Region> {
        Some(match value {
            0 => Region::Static,
            1 => Region::Erased,
            2 => Region::EarlyParam,
            3 => Region::Bound,
            4 => Region::LateParam,
            5 => Region::Placeholder,
            6 => Region::Var,
            7 => Region::Error,
            _ => return None,
        })
    }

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
    pub fn from_u8(value: u8) -> Option<Const> {
        Some(match value {
            0 => Const::Param,
            1 => Const::Leaf,
            2 => Const::Branch,
            3 => Const::Unevaluated,
            4 => Const::Bound,
            5 => Const::Expr,
            6 => Const::Error,
            7 => Const::Placeholder,
            8 => Const::Infer,
            _ => return None,
        })
    }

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
    pub fn from_u8(value: u8) -> Option<Pred> {
        Some(match value {
            0 => Pred::Trait,
            1 => Pred::Projection,
            2 => Pred::TypeOutlives,
            3 => Pred::RegionOutlives,
            4 => Pred::ConstArgHasType,
            5 => Pred::ExTrait,
            6 => Pred::ExProjection,
            7 => Pred::ExAuto,
            8 => Pred::WellFormed,
            9 => Pred::HostEffect,
            10 => Pred::Other,
            _ => return None,
        })
    }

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

impl DefKind {
    pub fn from_u8(value: u8) -> Option<DefKind> {
        Some(match value {
            0 => DefKind::Other,
            1 => DefKind::Mod,
            2 => DefKind::Struct,
            3 => DefKind::Union,
            4 => DefKind::Enum,
            5 => DefKind::Variant,
            6 => DefKind::Trait,
            7 => DefKind::TyAlias,
            8 => DefKind::ForeignTy,
            9 => DefKind::TraitAlias,
            10 => DefKind::AssocTy,
            11 => DefKind::TyParam,
            12 => DefKind::Fn,
            13 => DefKind::Const,
            14 => DefKind::ConstParam,
            15 => DefKind::Static,
            16 => DefKind::Ctor,
            17 => DefKind::AssocFn,
            18 => DefKind::AssocConst,
            19 => DefKind::Macro,
            20 => DefKind::ExternCrate,
            21 => DefKind::Use,
            22 => DefKind::ForeignMod,
            23 => DefKind::AnonConst,
            24 => DefKind::InlineConst,
            25 => DefKind::OpaqueTy,
            26 => DefKind::Field,
            27 => DefKind::LifetimeParam,
            28 => DefKind::GlobalAsm,
            29 => DefKind::Impl,
            30 => DefKind::Closure,
            31 => DefKind::SyntheticCoroutineBody,
            _ => return None,
        })
    }
}

pub const DEF_FOREIGN: u8 = 1;
pub const DEF_PUBLIC: u8 = 2;
pub const DEF_MIR: u8 = 4;
pub const DEF_INLINE: u8 = 8;
pub const DEF_CONST_FN: u8 = 16;
pub const DEF_UNSAFE: u8 = 32;
pub const DEF_TRACK_CALLER: u8 = 64;
pub const DEF_INTRINSIC: u8 = 128;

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
pub const REPR_FUNDAMENTAL: u32 = 1 << 30;
pub const REPR_BOX: u32 = 1 << 31;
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
pub const TRAIT_PAREN_SUGAR: u32 = 32;
pub const TRAIT_COINDUCTIVE: u32 = 64;
pub const TRAIT_SKIP_ARRAY_DISPATCH: u32 = 128;
pub const TRAIT_SKIP_BOXED_SLICE_DISPATCH: u32 = 256;
pub const TRAIT_CONST: u32 = 512;
pub const TRAIT_DENY_EXPLICIT_IMPL: u32 = 1024;
pub const TRAIT_SPECIALIZATION_MARKER: u32 = 2048;
pub const TRAIT_ALWAYS_APPLICABLE: u32 = 4096;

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

pub const MIR_PROMOTED_SHIFT: u32 = 0;
pub const MIR_NOT_PROMOTED: u32 = 0;
pub const MIR_UNSUPPORTED: u32 = 1 << 31;

pub const LOCAL_MUT: u8 = 1;
pub const BLOCK_CLEANUP: u8 = 1;

pub const ST_ASSIGN: u32 = 1;
pub const ST_SET_DISCRIMINANT: u32 = 2;
pub const ST_STORAGE_LIVE: u32 = 3;
pub const ST_STORAGE_DEAD: u32 = 4;
pub const ST_ASSUME: u32 = 5;
pub const ST_COPY_NONOVERLAPPING: u32 = 6;

pub const TM_GOTO: u32 = 16;
pub const TM_SWITCH: u32 = 17;
pub const TM_RESUME: u32 = 18;
pub const TM_TERMINATE: u32 = 19;
pub const TM_RETURN: u32 = 20;
pub const TM_UNREACHABLE: u32 = 21;
pub const TM_DROP: u32 = 22;
pub const TM_CALL: u32 = 23;
pub const TM_TAIL_CALL: u32 = 24;
pub const TM_ASSERT: u32 = 25;
pub const TM_UNSUPPORTED: u32 = 31;

pub const LOCATION_INCOMING: u32 = u32::MAX - 1;

pub const UNWIND_CONTINUE: u32 = 0;
pub const UNWIND_UNREACHABLE: u32 = 1;
pub const UNWIND_TERMINATE_ABI: u32 = 2;
pub const UNWIND_TERMINATE_CLEANUP: u32 = 3;
pub const UNWIND_CLEANUP: u32 = 4;

pub const PROJ_DEREF: u32 = 0;
pub const PROJ_FIELD: u32 = 1;
pub const PROJ_INDEX: u32 = 2;
pub const PROJ_CONSTANT_INDEX: u32 = 3;
pub const PROJ_SUBSLICE: u32 = 4;
pub const PROJ_DOWNCAST: u32 = 5;
pub const PROJ_OPAQUE_CAST: u32 = 6;
pub const PROJ_UNWRAP_BINDER: u32 = 7;
pub const PROJ_PHANTOM_DEREF: u32 = 8;

pub const OPERAND_COPY: u32 = 0;
pub const OPERAND_MOVE: u32 = 1;
pub const OPERAND_CONST: u32 = 2;
pub const OPERAND_RUNTIME_CHECKS: u32 = 3;

pub const RV_USE: u32 = 0;
pub const RV_REPEAT: u32 = 1;
pub const RV_REF: u32 = 2;
pub const RV_THREAD_LOCAL_REF: u32 = 3;
pub const RV_RAW_PTR: u32 = 4;
pub const RV_CAST: u32 = 5;
pub const RV_BINARY: u32 = 6;
pub const RV_UNARY: u32 = 7;
pub const RV_DISCRIMINANT: u32 = 8;
pub const RV_AGGREGATE: u32 = 9;
pub const RV_COPY_FOR_DEREF: u32 = 10;
pub const RV_WRAP_BINDER: u32 = 11;
pub const RV_REBORROW: u32 = 12;

pub const AGG_ARRAY: u32 = 0;
pub const AGG_TUPLE: u32 = 1;
pub const AGG_ADT: u32 = 2;
pub const AGG_CLOSURE: u32 = 3;
pub const AGG_COROUTINE: u32 = 4;
pub const AGG_COROUTINE_CLOSURE: u32 = 5;
pub const AGG_RAW_PTR: u32 = 6;

pub const CAST_NAMES: [&str; 18] = [
    "PointerExposeProvenance",
    "PointerWithExposedProvenance",
    "ReifyFnPointer",
    "ReifyUnsafeFnPointer",
    "UnsafeFnPointer",
    "ClosureFnPointer",
    "ClosureUnsafeFnPointer",
    "MutToConstPointer",
    "ArrayToPointer",
    "Unsize",
    "IntToInt",
    "FloatToInt",
    "FloatToFloat",
    "IntToFloat",
    "PtrToPtr",
    "FnPtrToPtr",
    "Transmute",
    "BoxDerefTransmute",
];
pub const CAST_SUBTYPE: u32 = 18;
pub const CAST_IMPLICIT: u32 = 1 << 8;

pub const BIN_NAMES: [&str; 26] = [
    "Add",
    "AddUnchecked",
    "AddWithOverflow",
    "Sub",
    "SubUnchecked",
    "SubWithOverflow",
    "Mul",
    "MulUnchecked",
    "MulWithOverflow",
    "Div",
    "Rem",
    "BitXor",
    "BitAnd",
    "BitOr",
    "Shl",
    "ShlUnchecked",
    "Shr",
    "ShrUnchecked",
    "Eq",
    "Lt",
    "Le",
    "Ne",
    "Ge",
    "Gt",
    "Cmp",
    "Offset",
];
pub const UN_NAMES: [&str; 3] = ["Not", "Neg", "PtrMetadata"];

pub const BORROW_SHARED: u32 = 0;
pub const BORROW_FAKE_SHALLOW: u32 = 1;
pub const BORROW_FAKE_DEEP: u32 = 2;
pub const BORROW_MUT: u32 = 3;
pub const BORROW_TWO_PHASE: u32 = 4;
pub const BORROW_CLOSURE_CAPTURE: u32 = 5;

pub const RAW_MUT: u32 = 0;
pub const RAW_CONST: u32 = 1;
pub const RAW_FAKE_FOR_PTR_METADATA: u32 = 2;

pub const ASSERT_BOUNDS_CHECK: u32 = 0;
pub const ASSERT_OVERFLOW: u32 = 1;
pub const ASSERT_OVERFLOW_NEG: u32 = 2;
pub const ASSERT_DIVISION_BY_ZERO: u32 = 3;
pub const ASSERT_REMAINDER_BY_ZERO: u32 = 4;
pub const ASSERT_RESUMED_AFTER_RETURN: u32 = 5;
pub const ASSERT_RESUMED_AFTER_PANIC: u32 = 6;
pub const ASSERT_RESUMED_AFTER_DROP: u32 = 7;
pub const ASSERT_MISALIGNED: u32 = 8;
pub const ASSERT_NULL_DEREF: u32 = 9;
pub const ASSERT_NULL_REFERENCE: u32 = 10;
pub const ASSERT_INVALID_ENUM: u32 = 11;

pub const MC_TY: u8 = 0;
pub const MC_UNEVALUATED: u8 = 1;
pub const MC_INT: u8 = 2;
pub const MC_PTR: u8 = 3;
pub const MC_ZERO_SIZED: u8 = 4;
pub const MC_SLICE: u8 = 5;
pub const MC_INDIRECT: u8 = 6;

pub const GA_FUNCTION: u8 = 0;
pub const GA_VTABLE: u8 = 1;
pub const GA_STATIC: u8 = 2;
pub const GA_MEMORY: u8 = 3;
pub const GA_TYPE_ID: u8 = 4;

pub const ALLOC_MUTABLE: u8 = 1;

pub const CHILD_PUBLIC: u8 = 1;
pub const CHILD_NS_TYPE: u8 = 2;
pub const CHILD_NS_VALUE: u8 = 4;
pub const CHILD_NS_MACRO: u8 = 8;
pub const CHILD_REEXPORT: u8 = 16;

pub const PRIM_TY_BOOL: u8 = 1;
pub const PRIM_TY_CHAR: u8 = 2;
pub const PRIM_TY_STR: u8 = 3;
pub const PRIM_TY_INT: u8 = 8;
pub const PRIM_TY_UINT: u8 = 16;
pub const PRIM_TY_FLOAT: u8 = 24;

pub const SIMPLE_BLANKET: u128 = 0;
pub const SIMPLE_TAG: u128 = 0xff << 120;

pub const LAYOUT_NEEDS_DROP: u8 = 1;
pub const LAYOUT_COPY: u8 = 2;
pub const LAYOUT_FREEZE: u8 = 4;
pub const LAYOUT_UNPIN: u8 = 8;

pub const SHIM_NAMES: [&str; 17] = [
    "Item",
    "Intrinsic",
    "LlvmIntrinsic",
    "Virtual",
    "VTable",
    "Reify",
    "FnPtr",
    "ClosureOnce",
    "ConstructCoroutineInClosure",
    "ThreadLocal",
    "FutureDropPoll",
    "DropGlue",
    "Clone",
    "FnAddrAsPtr",
    "FnPtrFromPtr",
    "AsyncDropGlueCtor",
    "AsyncDropGlue",
];

pub const META_CRATE_HASH: u32 = 0;
pub const META_EXPORTER_KEY: u32 = 1;
pub const META_CFG_LIST: u32 = 2;
pub const META_MACRO_IMPORTS: u32 = 3;
pub const META_CONST_IR: u32 = 4;
pub const META_EDITION: u32 = 5;
