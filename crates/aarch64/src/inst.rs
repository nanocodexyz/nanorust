use crate::regs::{Cond, Fp, Reg, Size};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AddOp {
    Add,
    Sub,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Shift {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Extend {
    Uxtb,
    Uxth,
    Uxtw,
    Uxtx,
    Sxtb,
    Sxth,
    Sxtw,
    Sxtx,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LogicOp {
    And,
    Bic,
    Orr,
    Orn,
    Eor,
    Eon,
    Ands,
    Bics,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LogicImmOp {
    And,
    Orr,
    Eor,
    Ands,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MovOp {
    Movn,
    Movz,
    Movk,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BitfieldOp {
    Sbfm,
    Bfm,
    Ubfm,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op2 {
    Udiv,
    Sdiv,
    Lslv,
    Lsrv,
    Asrv,
    Rorv,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op1 {
    Rbit,
    Rev16,
    Rev32,
    Rev,
    Clz,
    Cls,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MulOp {
    Madd,
    Msub,
    Smaddl,
    Smsubl,
    Umaddl,
    Umsubl,
    Smulh,
    Umulh,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CselOp {
    Csel,
    Csinc,
    Csinv,
    Csneg,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CcmpOperand {
    Reg(Reg),
    Imm(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MemOp {
    Strb,
    Strh,
    StrW,
    StrX,
    Ldrb,
    Ldrh,
    LdrW,
    LdrX,
    LdrsbW,
    LdrsbX,
    LdrshW,
    LdrshX,
    Ldrsw,
    StrB,
    StrH,
    StrS,
    StrD,
    StrQ,
    LdrB,
    LdrH,
    LdrS,
    LdrD,
    LdrQ,
}

pub const MEM_OPS: [MemOp; 23] = [
    MemOp::Strb,
    MemOp::Strh,
    MemOp::StrW,
    MemOp::StrX,
    MemOp::Ldrb,
    MemOp::Ldrh,
    MemOp::LdrW,
    MemOp::LdrX,
    MemOp::LdrsbW,
    MemOp::LdrsbX,
    MemOp::LdrshW,
    MemOp::LdrshX,
    MemOp::Ldrsw,
    MemOp::StrB,
    MemOp::StrH,
    MemOp::StrS,
    MemOp::StrD,
    MemOp::StrQ,
    MemOp::LdrB,
    MemOp::LdrH,
    MemOp::LdrS,
    MemOp::LdrD,
    MemOp::LdrQ,
];

pub struct MemInfo {
    pub size_field: u32,
    pub vector: bool,
    pub opc: u32,
    pub access_bytes: u32,
    pub load: bool,
}

impl MemOp {
    pub fn info(self) -> MemInfo {
        let (size_field, vector, opc, access_bytes, load) = match self {
            MemOp::Strb => (0, false, 0, 1, false),
            MemOp::Strh => (1, false, 0, 2, false),
            MemOp::StrW => (2, false, 0, 4, false),
            MemOp::StrX => (3, false, 0, 8, false),
            MemOp::Ldrb => (0, false, 1, 1, true),
            MemOp::Ldrh => (1, false, 1, 2, true),
            MemOp::LdrW => (2, false, 1, 4, true),
            MemOp::LdrX => (3, false, 1, 8, true),
            MemOp::LdrsbX => (0, false, 2, 1, true),
            MemOp::LdrsbW => (0, false, 3, 1, true),
            MemOp::LdrshX => (1, false, 2, 2, true),
            MemOp::LdrshW => (1, false, 3, 2, true),
            MemOp::Ldrsw => (2, false, 2, 4, true),
            MemOp::StrB => (0, true, 0, 1, false),
            MemOp::StrH => (1, true, 0, 2, false),
            MemOp::StrS => (2, true, 0, 4, false),
            MemOp::StrD => (3, true, 0, 8, false),
            MemOp::StrQ => (0, true, 2, 16, false),
            MemOp::LdrB => (0, true, 1, 1, true),
            MemOp::LdrH => (1, true, 1, 2, true),
            MemOp::LdrS => (2, true, 1, 4, true),
            MemOp::LdrD => (3, true, 1, 8, true),
            MemOp::LdrQ => (0, true, 3, 16, true),
        };
        MemInfo {
            size_field,
            vector,
            opc,
            access_bytes,
            load,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IndexExtend {
    Lsl,
    Uxtw,
    Sxtw,
    Sxtx,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Addr {
    Scaled {
        base: Reg,
        offset: u32,
    },
    Unscaled {
        base: Reg,
        offset: i16,
    },
    PreIndex {
        base: Reg,
        offset: i16,
    },
    PostIndex {
        base: Reg,
        offset: i16,
    },
    Register {
        base: Reg,
        index: Reg,
        extend: IndexExtend,
        shift: bool,
    },
    Literal {
        offset: i32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PairOp {
    Stp,
    Ldp,
    Ldpsw,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PairClass {
    W,
    X,
    S,
    D,
    Q,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PairMode {
    Offset,
    PreIndex,
    PostIndex,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MemSize {
    B,
    H,
    W,
    X,
}

impl MemSize {
    pub fn field(self) -> u32 {
        self as u32
    }

    pub fn reg_size(self) -> Size {
        if self == MemSize::X { Size::X } else { Size::W }
    }

    pub fn suffix(self) -> &'static str {
        match self {
            MemSize::B => "b",
            MemSize::H => "h",
            MemSize::W | MemSize::X => "",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RmwOp {
    Add,
    Clr,
    Eor,
    Set,
    Smax,
    Smin,
    Umax,
    Umin,
    Swp,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BarrierOption {
    Sy,
    Ish,
    Ishld,
    Ishst,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Barrier {
    Dmb(BarrierOption),
    Dsb(BarrierOption),
    Isb,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SysReg {
    TpidrEl0,
    Nzcv,
    Fpcr,
    Fpsr,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FpBinOp {
    Fmul,
    Fdiv,
    Fadd,
    Fsub,
    Fmax,
    Fmin,
    Fmaxnm,
    Fminnm,
    Fnmul,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FpUnOp {
    Fmov,
    Fabs,
    Fneg,
    Fsqrt,
    Frintn,
    Frintp,
    Frintm,
    Frintz,
    Frinta,
    Frintx,
    Frinti,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FpMulAddOp {
    Fmadd,
    Fmsub,
    Fnmadd,
    Fnmsub,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FpToIntOp {
    Fcvtns,
    Fcvtnu,
    Fcvtps,
    Fcvtpu,
    Fcvtms,
    Fcvtmu,
    Fcvtzs,
    Fcvtzu,
    Fcvtas,
    Fcvtau,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Inst {
    AddImm {
        op: AddOp,
        flags: bool,
        size: Size,
        rd: Reg,
        rn: Reg,
        imm12: u16,
        shift12: bool,
    },
    AddShifted {
        op: AddOp,
        flags: bool,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        shift: Shift,
        amount: u8,
    },
    AddExtended {
        op: AddOp,
        flags: bool,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        extend: Extend,
        amount: u8,
    },
    AddCarry {
        op: AddOp,
        flags: bool,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Logical {
        op: LogicOp,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        shift: Shift,
        amount: u8,
    },
    LogicalImm {
        op: LogicImmOp,
        size: Size,
        rd: Reg,
        rn: Reg,
        imm: u64,
    },
    MovWide {
        op: MovOp,
        size: Size,
        rd: Reg,
        imm16: u16,
        shift: u8,
    },
    Bitfield {
        op: BitfieldOp,
        size: Size,
        rd: Reg,
        rn: Reg,
        immr: u8,
        imms: u8,
    },
    Extr {
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        lsb: u8,
    },
    DataProc2 {
        op: Op2,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    DataProc1 {
        op: Op1,
        size: Size,
        rd: Reg,
        rn: Reg,
    },
    MulAdd {
        op: MulOp,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },
    CondSel {
        op: CselOp,
        size: Size,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        cond: Cond,
    },
    CondCmp {
        negate: bool,
        size: Size,
        rn: Reg,
        operand: CcmpOperand,
        nzcv: u8,
        cond: Cond,
    },
    Adr {
        rd: Reg,
        offset: i32,
    },
    Adrp {
        rd: Reg,
        pages: i32,
    },
    B {
        offset: i32,
    },
    Bl {
        offset: i32,
    },
    BCond {
        cond: Cond,
        offset: i32,
    },
    Cbz {
        nonzero: bool,
        size: Size,
        rt: Reg,
        offset: i32,
    },
    Tbz {
        nonzero: bool,
        rt: Reg,
        bit: u8,
        offset: i32,
    },
    Br {
        rn: Reg,
    },
    Blr {
        rn: Reg,
    },
    Ret {
        rn: Reg,
    },
    Mem {
        op: MemOp,
        rt: Reg,
        addr: Addr,
    },
    Pair {
        op: PairOp,
        class: PairClass,
        rt: Reg,
        rt2: Reg,
        base: Reg,
        offset: i16,
        mode: PairMode,
    },
    LoadExclusive {
        acquire: bool,
        size: MemSize,
        rt: Reg,
        rn: Reg,
    },
    StoreExclusive {
        release: bool,
        size: MemSize,
        rs: Reg,
        rt: Reg,
        rn: Reg,
    },
    LoadExclusivePair {
        acquire: bool,
        rt: Reg,
        rt2: Reg,
        rn: Reg,
    },
    StoreExclusivePair {
        release: bool,
        rs: Reg,
        rt: Reg,
        rt2: Reg,
        rn: Reg,
    },
    LoadAcquire {
        size: MemSize,
        rt: Reg,
        rn: Reg,
    },
    StoreRelease {
        size: MemSize,
        rt: Reg,
        rn: Reg,
    },
    AtomicRmw {
        op: RmwOp,
        size: MemSize,
        acquire: bool,
        release: bool,
        rs: Reg,
        rt: Reg,
        rn: Reg,
    },
    Cas {
        size: MemSize,
        acquire: bool,
        release: bool,
        rs: Reg,
        rt: Reg,
        rn: Reg,
    },
    Barrier {
        barrier: Barrier,
    },
    Nop,
    Brk {
        imm: u16,
    },
    Udf {
        imm: u16,
    },
    Svc {
        imm: u16,
    },
    Mrs {
        rt: Reg,
        sysreg: SysReg,
    },
    Msr {
        sysreg: SysReg,
        rt: Reg,
    },
    FpBinary {
        op: FpBinOp,
        ty: Fp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    FpUnary {
        op: FpUnOp,
        ty: Fp,
        rd: Reg,
        rn: Reg,
    },
    FpConvert {
        from: Fp,
        to: Fp,
        rd: Reg,
        rn: Reg,
    },
    FpCompare {
        ty: Fp,
        rn: Reg,
        rm: Option<Reg>,
        signaling: bool,
    },
    FpCondSel {
        ty: Fp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        cond: Cond,
    },
    FpMulAdd {
        op: FpMulAddOp,
        ty: Fp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },
    FpToInt {
        op: FpToIntOp,
        ty: Fp,
        size: Size,
        rd: Reg,
        rn: Reg,
    },
    IntToFp {
        signed: bool,
        size: Size,
        ty: Fp,
        rd: Reg,
        rn: Reg,
    },
    FmovToGpr {
        ty: Fp,
        size: Size,
        rd: Reg,
        rn: Reg,
    },
    FmovFromGpr {
        ty: Fp,
        size: Size,
        rd: Reg,
        rn: Reg,
    },
    FmovImm {
        ty: Fp,
        rd: Reg,
        imm8: u8,
    },
    VecMov {
        rd: Reg,
        rn: Reg,
    },
    Cnt8 {
        rd: Reg,
        rn: Reg,
    },
    Uaddlv8 {
        rd: Reg,
        rn: Reg,
    },
    Neon(crate::neon::Neon),
}
