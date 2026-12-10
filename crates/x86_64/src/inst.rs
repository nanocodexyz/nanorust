use crate::regs::{Cond, Gpr, Precision, Width, Xmm};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Label(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Scale {
    S1,
    S2,
    S4,
    S8,
}

impl Scale {
    pub fn bits(self) -> u8 {
        self as u8
    }

    pub fn factor(self) -> u32 {
        1 << (self as u32)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SymbolAccess {
    Direct,
    Got,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mem {
    Base { base: Gpr, index: Option<(Gpr, Scale)>, disp: i32 },
    Symbol { symbol: Symbol, addend: i32, access: SymbolAccess },
    Label { label: Label, addend: i32 },
}

impl Mem {
    pub fn base(base: Gpr, disp: i32) -> Mem {
        Mem::Base { base, index: None, disp }
    }

    pub fn indexed(base: Gpr, index: Gpr, scale: Scale, disp: i32) -> Mem {
        assert!(index != Gpr::Rsp, "rsp cannot be an index register");
        Mem::Base {
            base,
            index: Some((index, scale)),
            disp,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BitImmOp {
    Bts,
    Btr,
    Btc,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AluOp {
    Add,
    Or,
    Adc,
    Sbb,
    And,
    Sub,
    Xor,
    Cmp,
}

pub const ALU_OPS: [AluOp; 8] = [
    AluOp::Add,
    AluOp::Or,
    AluOp::Adc,
    AluOp::Sbb,
    AluOp::And,
    AluOp::Sub,
    AluOp::Xor,
    AluOp::Cmp,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ShiftOp {
    Rol,
    Ror,
    Shl,
    Shr,
    Sar,
}

pub const SHIFT_OPS: [ShiftOp; 5] = [ShiftOp::Rol, ShiftOp::Ror, ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum UnaryOp {
    Not,
    Neg,
    Mul,
    Imul,
    Div,
    Idiv,
}

pub const UNARY_OPS: [UnaryOp; 6] = [UnaryOp::Not, UnaryOp::Neg, UnaryOp::Mul, UnaryOp::Imul, UnaryOp::Div, UnaryOp::Idiv];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BitCountOp {
    Bsf,
    Bsr,
    Tzcnt,
    Lzcnt,
    Popcnt,
}

pub const BIT_COUNT_OPS: [BitCountOp; 5] = [
    BitCountOp::Bsf,
    BitCountOp::Bsr,
    BitCountOp::Tzcnt,
    BitCountOp::Lzcnt,
    BitCountOp::Popcnt,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum DoubleShiftOp {
    Shld,
    Shrd,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SseOp {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
    Sqrt,
}

pub const SSE_OPS: [SseOp; 7] = [SseOp::Add, SseOp::Sub, SseOp::Mul, SseOp::Div, SseOp::Min, SseOp::Max, SseOp::Sqrt];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LogicOp {
    And,
    Andn,
    Or,
    Xor,
}

pub const LOGIC_OPS: [LogicOp; 4] = [LogicOp::And, LogicOp::Andn, LogicOp::Or, LogicOp::Xor];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ExtendFrom {
    W8,
    W16,
    W32,
}

impl ExtendFrom {
    pub fn width(self) -> Width {
        match self {
            ExtendFrom::W8 => Width::W8,
            ExtendFrom::W16 => Width::W16,
            ExtendFrom::W32 => Width::W32,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Inst {
    AluRR {
        op: AluOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    AluRI {
        op: AluOp,
        width: Width,
        dst: Gpr,
        imm: i32,
    },
    AluRM {
        op: AluOp,
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    AluMR {
        op: AluOp,
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    AluMI {
        op: AluOp,
        width: Width,
        dst: Mem,
        imm: i32,
    },
    LockAluMR {
        op: AluOp,
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    TestRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    TestRI {
        width: Width,
        dst: Gpr,
        imm: i32,
    },
    TestMI {
        width: Width,
        dst: Mem,
        imm: i32,
    },
    TestMR {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    BtRI {
        width: Width,
        dst: Gpr,
        bit: u8,
    },
    BtRR {
        width: Width,
        dst: Gpr,
        bit: Gpr,
    },
    BitRI {
        op: BitImmOp,
        width: Width,
        dst: Gpr,
        bit: u8,
    },
    MovRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovRI {
        width: Width,
        dst: Gpr,
        imm: i64,
    },
    Load {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    Store {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    StoreI {
        width: Width,
        dst: Mem,
        imm: i32,
    },
    MovzxRR {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovzxRM {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Mem,
    },
    MovsxRR {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovsxRM {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Mem,
    },
    Lea {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    ShiftRI {
        op: ShiftOp,
        width: Width,
        dst: Gpr,
        amount: u8,
    },
    ShiftRCl {
        op: ShiftOp,
        width: Width,
        dst: Gpr,
    },
    DoubleShiftRI {
        op: DoubleShiftOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
        amount: u8,
    },
    DoubleShiftRCl {
        op: DoubleShiftOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    Unary {
        op: UnaryOp,
        width: Width,
        dst: Gpr,
    },
    Inc {
        width: Width,
        dst: Gpr,
    },
    Dec {
        width: Width,
        dst: Gpr,
    },
    IncM {
        width: Width,
        dst: Mem,
    },
    DecM {
        width: Width,
        dst: Mem,
    },
    ImulRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    ImulRM {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    ImulRRI {
        width: Width,
        dst: Gpr,
        src: Gpr,
        imm: i32,
    },
    ImulRMI {
        width: Width,
        dst: Gpr,
        src: Mem,
        imm: i32,
    },
    SignExtendAccumulator {
        width: Width,
    },
    Setcc {
        cond: Cond,
        dst: Gpr,
    },
    CmovRR {
        cond: Cond,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    CmovRM {
        cond: Cond,
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    BitCount {
        op: BitCountOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    Bswap {
        width: Width,
        dst: Gpr,
    },
    Push {
        src: Gpr,
    },
    Pop {
        dst: Gpr,
    },
    PushM {
        src: Mem,
    },
    PopM {
        dst: Mem,
    },
    XchgRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    XchgMR {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    LockXadd {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    LockCmpxchg {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    Mfence,
    Jmp {
        target: Label,
    },
    JmpSym {
        target: Symbol,
    },
    Jcc {
        cond: Cond,
        target: Label,
    },
    JmpR {
        target: Gpr,
    },
    JmpM {
        target: Mem,
    },
    Call {
        target: Symbol,
    },
    CallR {
        target: Gpr,
    },
    CallM {
        target: Mem,
    },
    Ret,
    Ud2,
    Int3,
    Nop,
    RepMovsb,
    RepStosb,
    Std,
    Cld,
    LockCmpxchg16b {
        dst: Mem,
    },
    Packed {
        op: crate::packed::PackedOp,
        dst: Xmm,
        src: Xmm,
    },
    PackedRM {
        op: crate::packed::PackedOp,
        dst: Xmm,
        src: Mem,
    },
    PackedImm {
        op: crate::packed::PackedImmOp,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    PackedImmRM {
        op: crate::packed::PackedImmOp,
        dst: Xmm,
        src: Mem,
        imm: u8,
    },
    PackedShiftImm {
        op: crate::packed::PackedShiftOp,
        dst: Xmm,
        imm: u8,
    },
    Pextrw {
        dst: Gpr,
        src: Xmm,
        imm: u8,
    },
    Pinsrw {
        dst: Xmm,
        src: Gpr,
        imm: u8,
    },
    Pextr {
        width: Width,
        dst: Gpr,
        src: Xmm,
        imm: u8,
    },
    Pinsr {
        width: Width,
        dst: Xmm,
        src: Gpr,
        imm: u8,
    },
    Movmsk {
        op: crate::packed::MovmskOp,
        dst: Gpr,
        src: Xmm,
    },
    Crc32 {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    TlsGd {
        symbol: Symbol,
        get_addr: Symbol,
    },
    SseRR {
        op: SseOp,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
    SseRM {
        op: SseOp,
        precision: Precision,
        dst: Xmm,
        src: Mem,
    },
    MovapsRR {
        dst: Xmm,
        src: Xmm,
    },
    LoadScalar {
        precision: Precision,
        dst: Xmm,
        src: Mem,
    },
    StoreScalar {
        precision: Precision,
        dst: Mem,
        src: Xmm,
    },
    LoadVector {
        dst: Xmm,
        src: Mem,
    },
    StoreVector {
        dst: Mem,
        src: Xmm,
    },
    MovToXmm {
        width: Width,
        dst: Xmm,
        src: Gpr,
    },
    MovFromXmm {
        width: Width,
        dst: Gpr,
        src: Xmm,
    },
    Ucomi {
        precision: Precision,
        left: Xmm,
        right: Xmm,
    },
    UcomiRM {
        precision: Precision,
        left: Xmm,
        right: Mem,
    },
    CvtIntToFloat {
        width: Width,
        precision: Precision,
        dst: Xmm,
        src: Gpr,
    },
    CvtFloatToInt {
        width: Width,
        precision: Precision,
        dst: Gpr,
        src: Xmm,
    },
    CvtFloatToFloat {
        from: Precision,
        dst: Xmm,
        src: Xmm,
    },
    Logic {
        op: LogicOp,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
    Pxor {
        dst: Xmm,
        src: Xmm,
    },
    Punpcklqdq {
        dst: Xmm,
        src: Xmm,
    },
    Movhlps {
        dst: Xmm,
        src: Xmm,
    },
    CmpScalar {
        predicate: FloatPredicate,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatPredicate {
    Eq,
    Lt,
    Le,
    Unord,
    Neq,
    Nlt,
    Nle,
    Ord,
}

pub const FLOAT_PREDICATES: [FloatPredicate; 8] = [
    FloatPredicate::Eq,
    FloatPredicate::Lt,
    FloatPredicate::Le,
    FloatPredicate::Unord,
    FloatPredicate::Neq,
    FloatPredicate::Nlt,
    FloatPredicate::Nle,
    FloatPredicate::Ord,
];

impl FloatPredicate {
    pub fn code(self) -> u8 {
        self as u8
    }

    pub fn name(self) -> &'static str {
        const NAMES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];
        NAMES[self as usize]
    }
}
