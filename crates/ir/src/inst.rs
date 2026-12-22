use crate::entity::{BlockCall, DataId, FuncId, JumpTable, SigId, StackSlot, Value};
use crate::kernel::Kernel;
use crate::types::{Type, named_enum};
use crate::vector::{ArmOp, Lanes, VectorOp, VectorReduceOp, VectorShiftOp, X86Op};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ValueList {
    pub start: u32,
    pub len: u32,
}

impl ValueList {
    pub const EMPTY: ValueList = ValueList { start: 0, len: 0 };

    #[inline(always)]
    pub fn len(self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn range(self) -> std::ops::Range<usize> {
        self.start as usize..self.start as usize + self.len as usize
    }
}

named_enum!(UnaryOp {
    Ineg = "ineg",
    Bnot = "bnot",
    Clz = "clz",
    Ctz = "ctz",
    Popcnt = "popcnt",
    Bswap = "bswap",
    Bitrev = "bitrev",
    Fneg = "fneg",
    Fabs = "fabs",
    Sqrt = "sqrt",
    Floor = "floor",
    Ceil = "ceil",
    Ftrunc = "ftrunc",
    Nearest = "nearest",
});

impl UnaryOp {
    #[inline(always)]
    pub fn is_float(self) -> bool {
        matches!(
            self,
            UnaryOp::Fneg | UnaryOp::Fabs | UnaryOp::Sqrt | UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest
        )
    }
}

named_enum!(BinaryOp {
    Iadd = "iadd",
    Isub = "isub",
    Imul = "imul",
    Umulhi = "umulhi",
    Smulhi = "smulhi",
    Udiv = "udiv",
    Sdiv = "sdiv",
    Urem = "urem",
    Srem = "srem",
    Band = "band",
    Bor = "bor",
    Bxor = "bxor",
    Ishl = "ishl",
    Ushr = "ushr",
    Sshr = "sshr",
    Rotl = "rotl",
    Rotr = "rotr",
    Fadd = "fadd",
    Fsub = "fsub",
    Fmul = "fmul",
    Fdiv = "fdiv",
    Frem = "frem",
    Fmin = "fmin",
    Fmax = "fmax",
    Fcopysign = "fcopysign",
});

impl BinaryOp {
    #[inline(always)]
    pub fn is_float(self) -> bool {
        matches!(
            self,
            BinaryOp::Fadd
                | BinaryOp::Fsub
                | BinaryOp::Fmul
                | BinaryOp::Fdiv
                | BinaryOp::Frem
                | BinaryOp::Fmin
                | BinaryOp::Fmax
                | BinaryOp::Fcopysign
        )
    }

    #[inline(always)]
    pub fn is_shift(self) -> bool {
        matches!(
            self,
            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr
        )
    }
}

named_enum!(OverflowOp {
    Uadd = "uadd_overflow",
    Sadd = "sadd_overflow",
    Usub = "usub_overflow",
    Ssub = "ssub_overflow",
    Umul = "umul_overflow",
    Smul = "smul_overflow",
});

named_enum!(IntCC {
    Eq = "eq",
    Ne = "ne",
    Slt = "slt",
    Sle = "sle",
    Sgt = "sgt",
    Sge = "sge",
    Ult = "ult",
    Ule = "ule",
    Ugt = "ugt",
    Uge = "uge",
});

named_enum!(FloatCC {
    Oeq = "oeq",
    One = "one",
    Olt = "olt",
    Ole = "ole",
    Ogt = "ogt",
    Oge = "oge",
    Ueq = "ueq",
    Une = "une",
    Ult = "ult",
    Ule = "ule",
    Ugt = "ugt",
    Uge = "uge",
    Ord = "ord",
    Uno = "uno",
});

named_enum!(CastOp {
    Zext = "zext",
    Sext = "sext",
    Trunc = "trunc",
    Fpromote = "fpromote",
    Fdemote = "fdemote",
    FtoUSat = "fcvt_to_uint_sat",
    FtoSSat = "fcvt_to_sint_sat",
    UtoF = "fcvt_from_uint",
    StoF = "fcvt_from_sint",
    Bitcast = "bitcast",
});

named_enum!(AtomicOrdering {
    Relaxed = "relaxed",
    Acquire = "acquire",
    Release = "release",
    AcqRel = "acq_rel",
    SeqCst = "seq_cst",
    Compiler = "compiler",
});

named_enum!(RmwOp {
    Xchg = "xchg",
    Add = "add",
    Sub = "sub",
    And = "and",
    Nand = "nand",
    Or = "or",
    Xor = "xor",
    Smax = "smax",
    Smin = "smin",
    Umax = "umax",
    Umin = "umin",
});

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MemFlags {
    pub align_log2: u8,
    pub volatile: bool,
}

impl MemFlags {
    #[inline(always)]
    pub fn aligned(align: u32) -> MemFlags {
        assert!(align.is_power_of_two(), "alignment must be a power of two");
        MemFlags {
            align_log2: align.trailing_zeros() as u8,
            volatile: false,
        }
    }

    #[inline(always)]
    pub fn align(self) -> u32 {
        1u32 << self.align_log2
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Callee {
    Direct(FuncId),
    Indirect(SigId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InstData {
    Iconst {
        ty: Type,
        imm: u128,
    },
    Fconst {
        ty: Type,
        bits: u64,
    },
    Unary {
        op: UnaryOp,
        arg: Value,
    },
    Binary {
        op: BinaryOp,
        args: [Value; 2],
    },
    Overflow {
        op: OverflowOp,
        args: [Value; 2],
    },
    Icmp {
        cond: IntCC,
        args: [Value; 2],
    },
    Fcmp {
        cond: FloatCC,
        args: [Value; 2],
    },
    Select {
        args: [Value; 3],
    },
    Cast {
        op: CastOp,
        to: Type,
        arg: Value,
    },
    Load {
        ty: Type,
        flags: MemFlags,
        offset: i32,
        addr: Value,
    },
    Store {
        flags: MemFlags,
        offset: i32,
        args: [Value; 2],
    },
    StackAddr {
        slot: StackSlot,
        offset: i32,
    },
    FuncAddr {
        func: FuncId,
    },
    DataAddr {
        data: DataId,
        offset: i32,
    },
    TlsAddr {
        data: DataId,
    },
    Call {
        callee: Callee,
        args: ValueList,
    },
    TailCall {
        callee: Callee,
        args: ValueList,
    },
    Memcpy {
        args: [Value; 3],
    },
    Memmove {
        args: [Value; 3],
    },
    Memset {
        args: [Value; 3],
    },
    AtomicLoad {
        ty: Type,
        order: AtomicOrdering,
        addr: Value,
    },
    AtomicStore {
        order: AtomicOrdering,
        args: [Value; 2],
    },
    AtomicRmw {
        ty: Type,
        op: RmwOp,
        order: AtomicOrdering,
        args: [Value; 2],
    },
    AtomicCas {
        ty: Type,
        success: AtomicOrdering,
        failure: AtomicOrdering,
        args: [Value; 3],
    },
    Fence {
        order: AtomicOrdering,
    },
    Jump {
        dest: BlockCall,
    },
    Brif {
        cond: Value,
        then_dest: BlockCall,
        else_dest: BlockCall,
    },
    Switch {
        arg: Value,
        table: JumpTable,
    },
    Return {
        args: ValueList,
    },
    Unreachable,
    Trap,
    Invoke {
        callee: Callee,
        args: ValueList,
        normal: BlockCall,
        cleanup: BlockCall,
    },
    Vector {
        op: VectorOp,
        lanes: Lanes,
        args: [Value; 2],
    },
    VectorShift {
        op: VectorShiftOp,
        lanes: Lanes,
        args: [Value; 2],
    },
    Splat {
        lanes: Lanes,
        arg: Value,
    },
    ExtractLane {
        lanes: Lanes,
        lane: u8,
        arg: Value,
    },
    InsertLane {
        lanes: Lanes,
        lane: u8,
        args: [Value; 2],
    },
    Shuffle {
        args: [Value; 2],
        mask: u32,
    },
    Movemask {
        lanes: Lanes,
        arg: Value,
    },
    VectorReduce {
        op: VectorReduceOp,
        lanes: Lanes,
        arg: Value,
    },
    X86 {
        op: X86Op,
        imm: u8,
        args: ValueList,
    },
    Arm {
        op: ArmOp,
        args: ValueList,
    },
    Kernel {
        kernel: Kernel,
        args: ValueList,
    },
}

const _: () = assert!(std::mem::size_of::<InstData>() <= 32);

impl InstData {
    #[inline(always)]
    pub fn is_terminator(&self) -> bool {
        matches!(
            self,
            InstData::Jump { .. }
                | InstData::Brif { .. }
                | InstData::Switch { .. }
                | InstData::Return { .. }
                | InstData::TailCall { .. }
                | InstData::Unreachable
                | InstData::Trap
                | InstData::Invoke { .. }
        )
    }

    #[inline(always)]
    pub fn has_side_effects(&self) -> bool {
        match self {
            InstData::Load { flags, .. } => flags.volatile,
            InstData::Store { .. }
            | InstData::Call { .. }
            | InstData::Memcpy { .. }
            | InstData::Memmove { .. }
            | InstData::Memset { .. }
            | InstData::AtomicLoad { .. }
            | InstData::AtomicStore { .. }
            | InstData::AtomicRmw { .. }
            | InstData::AtomicCas { .. }
            | InstData::Fence { .. } => true,
            other => other.is_terminator(),
        }
    }

    pub fn opcode_name(&self) -> &'static str {
        match self {
            InstData::Iconst { .. } => "iconst",
            InstData::Fconst { .. } => "fconst",
            InstData::Unary { op, .. } => op.name(),
            InstData::Binary { op, .. } => op.name(),
            InstData::Overflow { op, .. } => op.name(),
            InstData::Icmp { .. } => "icmp",
            InstData::Fcmp { .. } => "fcmp",
            InstData::Select { .. } => "select",
            InstData::Cast { op, .. } => op.name(),
            InstData::Load { .. } => "load",
            InstData::Store { .. } => "store",
            InstData::StackAddr { .. } => "stack_addr",
            InstData::FuncAddr { .. } => "func_addr",
            InstData::DataAddr { .. } => "data_addr",
            InstData::TlsAddr { .. } => "tls_addr",
            InstData::Call { .. } => "call",
            InstData::TailCall { .. } => "tail_call",
            InstData::Memcpy { .. } => "memcpy",
            InstData::Memmove { .. } => "memmove",
            InstData::Memset { .. } => "memset",
            InstData::AtomicLoad { .. } => "atomic_load",
            InstData::AtomicStore { .. } => "atomic_store",
            InstData::AtomicRmw { .. } => "atomic_rmw",
            InstData::AtomicCas { .. } => "atomic_cas",
            InstData::Fence { .. } => "fence",
            InstData::Jump { .. } => "jump",
            InstData::Brif { .. } => "brif",
            InstData::Switch { .. } => "switch",
            InstData::Return { .. } => "return",
            InstData::Unreachable => "unreachable",
            InstData::Trap => "trap",
            InstData::Invoke { .. } => "invoke",
            InstData::Vector { op, .. } => op.name(),
            InstData::VectorShift { op, .. } => op.name(),
            InstData::Splat { .. } => "splat",
            InstData::ExtractLane { .. } => "extract_lane",
            InstData::InsertLane { .. } => "insert_lane",
            InstData::Shuffle { .. } => "shuffle",
            InstData::Movemask { .. } => "movemask",
            InstData::VectorReduce { op, .. } => op.name(),
            InstData::X86 { .. } => "x86",
            InstData::Arm { .. } => "arm",
            InstData::Kernel { .. } => "kernel",
        }
    }
}
