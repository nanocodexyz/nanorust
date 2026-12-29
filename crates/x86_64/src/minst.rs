use crate::inst::{
    AluOp, BitCountOp, BitImmOp, DoubleShiftOp, EvexCmpMaskOp, EvexIfmaOp, EvexPackedOp, EvexWidth, FloatPredicate, Label, LogicOp, Scale,
    ShiftOp, SseOp, Symbol, SymbolAccess, UnaryOp, VexBroadcastOp, VexFmaKind, VexPackedImmOp, VexPackedOp, VexShiftImmOp, VexShuffleImmOp,
    VexVarShiftOp,
};
use crate::regs::{Cond, Gpr, Precision, Width};
use nanorust_codegen::{MachInst, Operand, OperandKind, PReg, PRegSet, Reg, RegClass};

pub const LANDING_PAD_NONE: u32 = u32::MAX;

pub fn gpr_preg(gpr: Gpr) -> PReg {
    PReg::new(RegClass::Int, gpr.number())
}

pub fn xmm_preg(number: u8) -> PReg {
    PReg::new(RegClass::Float, number)
}

pub fn gpr_reg(gpr: Gpr) -> Reg {
    Reg::Physical(gpr_preg(gpr))
}

pub fn xmm_reg(number: u8) -> Reg {
    Reg::Physical(xmm_preg(number))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Amode {
    Base { base: Reg, index: Option<(Reg, Scale)>, disp: i32 },
    Slot { slot: u32, offset: i32 },
    SlotIndexed { slot: u32, offset: i32, index: Reg, scale: Scale },
    Incoming { offset: i32 },
    Outgoing { offset: i32 },
    Symbol { symbol: Symbol, addend: i32, access: SymbolAccess },
    Label { label: Label, addend: i32 },
}

impl Amode {
    pub fn base(base: Reg, disp: i32) -> Amode {
        Amode::Base { base, index: None, disp }
    }

    fn visit(&mut self, f: &mut impl FnMut(&mut Reg, OperandKind)) {
        if let Amode::SlotIndexed { index, .. } = self {
            f(index, OperandKind::Use);
        }
        if let Amode::Base { base, index, .. } = self {
            f(base, OperandKind::Use);
            if let Some((index, _)) = index {
                f(index, OperandKind::Use);
            }
        }
    }

    #[inline(always)]
    fn instantiate_amode(&mut self, pregs: &[PReg], cursor: &mut usize) {
        match self {
            Amode::Base { base, index, .. } => {
                *base = Reg::Physical(pregs[*cursor]);
                *cursor += 1;
                if let Some((index, _)) = index {
                    *index = Reg::Physical(pregs[*cursor]);
                    *cursor += 1;
                }
            }
            Amode::SlotIndexed { index, .. } => {
                *index = Reg::Physical(pregs[*cursor]);
                *cursor += 1;
            }
            Amode::Slot { .. } | Amode::Incoming { .. } | Amode::Outgoing { .. } | Amode::Symbol { .. } | Amode::Label { .. } => {}
        }
    }

    #[inline(always)]
    fn gpr_use_mask(&self, pregs: &[PReg], cursor: &mut usize) -> u16 {
        let mut used = 0u16;
        match self {
            Amode::Base { index, .. } => {
                let p = pregs[*cursor];
                *cursor += 1;
                if p.class() == RegClass::Int {
                    used |= 1u16 << p.index();
                }
                if index.is_some() {
                    let p = pregs[*cursor];
                    *cursor += 1;
                    if p.class() == RegClass::Int {
                        used |= 1u16 << p.index();
                    }
                }
            }
            Amode::SlotIndexed { .. } => {
                let p = pregs[*cursor];
                *cursor += 1;
                if p.class() == RegClass::Int {
                    used |= 1u16 << p.index();
                }
            }
            Amode::Slot { .. } | Amode::Incoming { .. } | Amode::Outgoing { .. } | Amode::Symbol { .. } | Amode::Label { .. } => {}
        }
        used
    }

    #[inline(always)]
    fn push_operands(&self, operands: &mut Vec<Operand>) {
        match *self {
            Amode::Base { base, index, .. } => {
                operands.push(Operand::use_of(base));
                if let Some((index, _)) = index {
                    operands.push(Operand::use_of(index));
                }
            }
            Amode::SlotIndexed { index, .. } => operands.push(Operand::use_of(index)),
            Amode::Slot { .. } | Amode::Incoming { .. } | Amode::Outgoing { .. } | Amode::Symbol { .. } | Amode::Label { .. } => {}
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Extend {
    None,
    Zero,
    Sign,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CallTarget {
    Symbol(Symbol),
    GotSymbol(Symbol),
    Reg(Reg),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MInst {
    Alu {
        op: AluOp,
        width: Width,
        dst: Reg,
        src: Reg,
    },
    AluImm {
        op: AluOp,
        width: Width,
        dst: Reg,
        imm: i32,
    },
    AluMem {
        op: AluOp,
        width: Width,
        dst: Reg,
        src: Amode,
    },
    CmpMemImm {
        width: Width,
        dst: Amode,
        imm: i32,
    },
    AluMemImm {
        op: AluOp,
        width: Width,
        dst: Amode,
        imm: i32,
    },
    AluMemReg {
        op: AluOp,
        width: Width,
        dst: Amode,
        src: Reg,
    },
    PrefetchT0 {
        src: Amode,
    },
    Lea32 {
        dst: Reg,
        src: Amode,
    },
    ImulMem {
        width: Width,
        dst: Reg,
        src: Amode,
    },
    Test {
        width: Width,
        left: Reg,
        right: Reg,
    },
    TestImm {
        width: Width,
        left: Reg,
        imm: i32,
    },
    TestMemImm {
        width: Width,
        dst: Amode,
        imm: i32,
    },
    BtImm {
        width: Width,
        left: Reg,
        bit: u8,
    },
    Bt {
        width: Width,
        left: Reg,
        bit: Reg,
    },
    BitImm {
        op: BitImmOp,
        width: Width,
        dst: Reg,
        bit: u8,
    },
    Copy {
        class: RegClass,
        dst: Reg,
        src: Reg,
    },
    MovImm {
        width: Width,
        dst: Reg,
        imm: i64,
    },
    Load {
        width: Width,
        extend: Extend,
        dst: Reg,
        src: Amode,
    },
    Store {
        width: Width,
        src: Reg,
        dst: Amode,
    },
    StoreImm {
        width: Width,
        imm: i32,
        dst: Amode,
    },
    Extend {
        signed: bool,
        from: Width,
        to: Width,
        dst: Reg,
        src: Reg,
    },
    Lea {
        dst: Reg,
        src: Amode,
    },
    Shift {
        op: ShiftOp,
        width: Width,
        dst: Reg,
        amount: u8,
    },
    ShiftCl {
        op: ShiftOp,
        width: Width,
        dst: Reg,
    },
    DoubleShift {
        op: DoubleShiftOp,
        width: Width,
        dst: Reg,
        src: Reg,
        amount: u8,
    },
    DoubleShiftCl {
        op: DoubleShiftOp,
        width: Width,
        dst: Reg,
        src: Reg,
    },
    Unary {
        op: UnaryOp,
        width: Width,
        dst: Reg,
    },
    MulDiv {
        op: UnaryOp,
        width: Width,
        src: Reg,
    },
    Imul {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    ImulImm {
        width: Width,
        dst: Reg,
        src: Reg,
        imm: i32,
    },
    ImulMemImm {
        width: Width,
        dst: Reg,
        src: Amode,
        imm: i32,
    },
    SignExtendAccumulator {
        width: Width,
    },
    Setcc {
        cond: Cond,
        dst: Reg,
    },
    Cmov {
        cond: Cond,
        width: Width,
        dst: Reg,
        src: Reg,
    },
    CmovMem {
        cond: Cond,
        width: Width,
        dst: Reg,
        src: Amode,
    },
    BitScan {
        op: BitCountOp,
        width: Width,
        dst: Reg,
        src: Reg,
    },
    Andn {
        width: Width,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    AndnMem {
        width: Width,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    Rorx {
        width: Width,
        dst: Reg,
        src: Reg,
        amount: u8,
    },
    RorxMem {
        width: Width,
        dst: Reg,
        src: Amode,
        amount: u8,
    },
    Mulx {
        width: Width,
        dst_hi: Reg,
        dst_lo: Reg,
        src: Reg,
    },
    MulxMem {
        width: Width,
        dst_hi: Reg,
        dst_lo: Reg,
        src: Amode,
    },
    Adcx {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    AdcxMem {
        width: Width,
        dst: Reg,
        src: Amode,
    },
    Adox {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    AdoxMem {
        width: Width,
        dst: Reg,
        src: Amode,
    },
    Bswap {
        width: Width,
        dst: Reg,
    },
    Xchg {
        width: Width,
        src: Reg,
        dst: Amode,
    },
    LockXadd {
        width: Width,
        src: Reg,
        dst: Amode,
    },
    LockCmpxchg {
        width: Width,
        src: Reg,
        dst: Amode,
    },
    LockAlu {
        op: AluOp,
        width: Width,
        src: Reg,
        dst: Amode,
    },
    Mfence,
    Jmp {
        target: u32,
    },
    Jcc {
        cond: Cond,
        taken: u32,
        not_taken: u32,
    },
    Call {
        target: CallTarget,
        uses: PRegSet,
        defs: PRegSet,
        clobbers: PRegSet,
        landing_pad: u32,
    },
    TailCall {
        target: CallTarget,
        uses: PRegSet,
    },
    Ret {
        uses: PRegSet,
    },
    Trap,
    Unreachable,
    Sse {
        op: SseOp,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    SseMem {
        op: SseOp,
        precision: Precision,
        dst: Reg,
        src: Amode,
    },
    FloatLoad {
        precision: Precision,
        dst: Reg,
        src: Amode,
    },
    FloatStore {
        precision: Precision,
        src: Reg,
        dst: Amode,
    },
    MovToXmm {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    MovFromXmm {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    Ucomi {
        precision: Precision,
        left: Reg,
        right: Reg,
    },
    UcomiMem {
        precision: Precision,
        left: Reg,
        right: Amode,
    },
    CvtIntToFloat {
        width: Width,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    CvtFloatToInt {
        width: Width,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    CvtFloatToFloat {
        from: Precision,
        dst: Reg,
        src: Reg,
    },
    FloatRound {
        precision: Precision,
        dst: Reg,
        src: Reg,
        mode: u8,
    },
    RoundScalarVec {
        precision: Precision,
        dst: Reg,
        src: Reg,
        mode: u8,
    },
    RoundPacked {
        precision: Precision,
        dst: Reg,
        src: Reg,
        mode: u8,
    },
    CvtFloatToIntRound {
        width: Width,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    CvtPackedFloatToInt {
        precision: Precision,
        truncate: bool,
        dst: Reg,
        src: Reg,
    },
    VexVarShift {
        op: VexVarShiftOp,
        dst: Reg,
        src: Reg,
        count: Reg,
    },
    VexFma {
        kind: VexFmaKind,
        wide: bool,
        precision: Precision,
        scalar: bool,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    VexFmaMem {
        kind: VexFmaKind,
        wide: bool,
        precision: Precision,
        scalar: bool,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    Vex256FmaMem {
        kind: VexFmaKind,
        precision: Precision,
        dst_ptr: Reg,
        a_ptr: Reg,
        b_ptr: Reg,
        c_ptr: Reg,
    },
    Vex256VarShiftMem {
        op: VexVarShiftOp,
        dst_ptr: Reg,
        a_ptr: Reg,
        b_ptr: Reg,
    },
    VexLoadDquYmm {
        dst: Reg,
        src: Amode,
    },
    VexStoreDquYmm {
        src: Reg,
        dst: Amode,
    },
    VexMovYmm {
        dst: Reg,
        src: Reg,
    },
    VexMovToXmm {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    VexMovFromXmm {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    VexBroadcast {
        op: VexBroadcastOp,
        wide: bool,
        dst: Reg,
        src: Reg,
    },
    VexBroadcastI128 {
        dst: Reg,
        src: Amode,
    },
    VexInsertI128 {
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    VexExtractI128 {
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    VexPackedRR {
        op: VexPackedOp,
        wide: bool,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    VexPackedRM {
        op: VexPackedOp,
        wide: bool,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    VexPackedImmRR {
        op: VexPackedImmOp,
        wide: bool,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    VexPackedImmRM {
        op: VexPackedImmOp,
        wide: bool,
        dst: Reg,
        src1: Reg,
        src2: Amode,
        imm: u8,
    },
    VexShuffleImm {
        op: VexShuffleImmOp,
        wide: bool,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    VexShuffleImmRM {
        op: VexShuffleImmOp,
        wide: bool,
        dst: Reg,
        src: Amode,
        imm: u8,
    },
    VexShiftImm {
        op: VexShiftImmOp,
        wide: bool,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    VexPblendvb {
        wide: bool,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        mask: Reg,
    },
    VexMovmsk {
        op: crate::packed::MovmskOp,
        wide: bool,
        dst: Reg,
        src: Reg,
    },
    VexPtest {
        wide: bool,
        a: Reg,
        b: Reg,
    },
    VexOnesYmm {
        dst: Reg,
    },
    EvexLoadZmm {
        dst: Reg,
        src: Amode,
        fp: bool,
    },
    EvexStoreZmm {
        src: Reg,
        dst: Amode,
        fp: bool,
    },
    EvexMovZmm {
        dst: Reg,
        src: Reg,
    },
    EvexMovXmm {
        dst: Reg,
        src: Reg,
    },
    EvexMovqLoad {
        dst: Reg,
        src: Amode,
    },
    EvexMovqStore {
        src: Reg,
        dst: Amode,
    },
    EvexMovqToXmm {
        dst: Reg,
        src: Reg,
    },
    EvexMovqFromXmm {
        dst: Reg,
        src: Reg,
    },
    EvexBroadcastI32x4 {
        dst: Reg,
        src: Amode,
    },
    EvexBroadcastQFromGpr {
        dst: Reg,
        src: Reg,
    },
    EvexExtractI64x4 {
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    EvexInsertI64x4 {
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    EvexPackedRR {
        op: EvexPackedOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    EvexPackedRM {
        op: EvexPackedOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    EvexRotateImm {
        right: bool,
        qword: bool,
        width: EvexWidth,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    EvexShiftImm {
        op: VexShiftImmOp,
        width: EvexWidth,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    EvexShuffleImm {
        op: VexShuffleImmOp,
        width: EvexWidth,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    EvexAlignD {
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    EvexShufpd {
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    EvexFma {
        kind: VexFmaKind,
        width: EvexWidth,
        precision: Precision,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    EvexFmaMem {
        kind: VexFmaKind,
        width: EvexWidth,
        precision: Precision,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    EvexTernlog {
        qword: bool,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    EvexTernlogMem {
        qword: bool,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Amode,
        imm: u8,
    },
    EvexCmpMaskToGpr {
        op: EvexCmpMaskOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    EvexCmpMaskMemToGpr {
        op: EvexCmpMaskOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    EvexCmpImmToGpr {
        unsigned: bool,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
        imm: u8,
    },
    EvexCmpImmMemToGpr {
        unsigned: bool,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Amode,
        imm: u8,
    },
    EvexIfma {
        op: EvexIfmaOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Reg,
    },
    EvexIfmaMem {
        op: EvexIfmaOp,
        width: EvexWidth,
        dst: Reg,
        src1: Reg,
        src2: Amode,
    },
    EvexTestMask {
        op: EvexCmpMaskOp,
        width: EvexWidth,
        src1: Reg,
        src2: Reg,
    },
    Logic {
        op: LogicOp,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    CmpScalar {
        predicate: FloatPredicate,
        precision: Precision,
        dst: Reg,
        src: Reg,
    },
    RepMovsb,
    RepStosb,
    Std,
    Cld,
    FloatZero {
        dst: Reg,
    },
    Punpcklqdq {
        dst: Reg,
        src: Reg,
    },
    Movhlps {
        dst: Reg,
        src: Reg,
    },
    LockCmpxchg16b {
        dst: Amode,
    },
    Packed {
        op: crate::packed::PackedOp,
        dst: Reg,
        src: Reg,
    },
    PackedImm {
        op: crate::packed::PackedImmOp,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    PackedShiftImm {
        op: crate::packed::PackedShiftOp,
        dst: Reg,
        imm: u8,
    },
    Pextrw {
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    Pinsrw {
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    Pextr {
        width: Width,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    Pinsr {
        width: Width,
        dst: Reg,
        src: Reg,
        imm: u8,
    },
    Movmsk {
        op: crate::packed::MovmskOp,
        dst: Reg,
        src: Reg,
    },
    Crc32 {
        width: Width,
        dst: Reg,
        src: Reg,
    },
    VectorLoad {
        dst: Reg,
        src: Amode,
    },
    VectorStore {
        src: Reg,
        dst: Amode,
    },
    JumpTable {
        target: Reg,
        table: u32,
    },
    TlsGetAddr {
        symbol: Symbol,
        get_addr: Symbol,
        clobbers: PRegSet,
    },
}

fn alu_dst_kind(op: AluOp) -> OperandKind {
    if op == AluOp::Cmp { OperandKind::Use } else { OperandKind::Mod }
}

fn fixed(f: &mut impl FnMut(&mut Reg, OperandKind), gpr: Gpr, kind: OperandKind) {
    let mut reg = gpr_reg(gpr);
    f(&mut reg, kind);
    assert!(reg == gpr_reg(gpr), "fixed operands keep their register");
}

fn set_operands(f: &mut impl FnMut(&mut Reg, OperandKind), set: PRegSet, kind: OperandKind) {
    for preg in set.iter() {
        let mut reg = Reg::Physical(preg);
        f(&mut reg, kind);
        assert!(reg == Reg::Physical(preg), "fixed operands keep their register");
    }
}

impl MInst {
    pub fn visit(&mut self, f: &mut impl FnMut(&mut Reg, OperandKind)) {
        use OperandKind::{Def, Mod, Use};
        match self {
            MInst::Alu { op, dst, src, .. } => {
                f(dst, alu_dst_kind(*op));
                f(src, Use);
            }
            MInst::AluImm { op, dst, .. } => f(dst, alu_dst_kind(*op)),
            MInst::AluMem { op, dst, src, .. } => {
                f(dst, alu_dst_kind(*op));
                src.visit(f);
            }
            MInst::CmpMemImm { dst, .. } | MInst::AluMemImm { dst, .. } | MInst::PrefetchT0 { src: dst } => dst.visit(f),
            MInst::AluMemReg { dst, src, .. } => {
                f(src, Use);
                dst.visit(f);
            }
            MInst::Lea32 { dst, src } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::ImulMem { dst, src, .. } | MInst::CmovMem { dst, src, .. } | MInst::SseMem { dst, src, .. } => {
                f(dst, Mod);
                src.visit(f);
            }
            MInst::ImulMemImm { dst, src, .. } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::Test { left, right, .. } => {
                f(left, Use);
                f(right, Use);
            }
            MInst::Bt { left, bit, .. } => {
                f(left, Use);
                f(bit, Use);
            }
            MInst::UcomiMem { left, right, .. } => {
                f(left, Use);
                right.visit(f);
            }
            MInst::TestImm { left, .. } | MInst::BtImm { left, .. } => f(left, Use),
            MInst::BitImm { dst, .. } => f(dst, Mod),
            MInst::TestMemImm { dst, .. } => dst.visit(f),
            MInst::Copy { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::MovImm { dst, .. } => f(dst, Def),
            MInst::Load { dst, src, .. } | MInst::FloatLoad { dst, src, .. } | MInst::Lea { dst, src } | MInst::VectorLoad { dst, src } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::Store { src, dst, .. } | MInst::FloatStore { src, dst, .. } | MInst::VectorStore { src, dst } => {
                f(src, Use);
                dst.visit(f);
            }
            MInst::StoreImm { dst, .. } => dst.visit(f),
            MInst::Extend { dst, src, .. }
            | MInst::MovToXmm { dst, src, .. }
            | MInst::MovFromXmm { dst, src, .. }
            | MInst::CvtIntToFloat { dst, src, .. }
            | MInst::CvtFloatToInt { dst, src, .. }
            | MInst::CvtFloatToIntRound { dst, src, .. }
            | MInst::CvtPackedFloatToInt { dst, src, .. }
            | MInst::CvtFloatToFloat { dst, src, .. }
            | MInst::FloatRound { dst, src, .. }
            | MInst::RoundPacked { dst, src, .. }
            | MInst::ImulImm { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::Shift { dst, .. } | MInst::Unary { dst, .. } | MInst::Bswap { dst, .. } => f(dst, Mod),
            MInst::ShiftCl { dst, .. } => {
                f(dst, Mod);
                fixed(f, Gpr::Rcx, Use);
            }
            MInst::DoubleShift { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::DoubleShiftCl { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
                fixed(f, Gpr::Rcx, Use);
            }
            MInst::MulDiv { op, src, width } => {
                f(src, Use);
                fixed(f, Gpr::Rax, Mod);
                let divides = matches!(op, UnaryOp::Div | UnaryOp::Idiv);
                if *width != Width::W8 {
                    fixed(f, Gpr::Rdx, if divides { Mod } else { Def });
                }
            }
            MInst::BitScan { dst, src, .. } | MInst::Rorx { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::RorxMem { dst, src, .. } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::Andn { dst, src1, src2, .. } => {
                f(src1, Use);
                f(src2, Use);
                f(dst, Def);
            }
            MInst::AndnMem { dst, src1, src2, .. } => {
                f(src1, Use);
                src2.visit(f);
                f(dst, Def);
            }
            MInst::Mulx { dst_hi, dst_lo, src, .. } => {
                fixed(f, Gpr::Rdx, Use);
                f(src, Use);
                f(dst_hi, Def);
                f(dst_lo, Def);
            }
            MInst::MulxMem { dst_hi, dst_lo, src, .. } => {
                fixed(f, Gpr::Rdx, Use);
                src.visit(f);
                f(dst_hi, Def);
                f(dst_lo, Def);
            }
            MInst::Adcx { dst, src, .. } | MInst::Adox { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::AdcxMem { dst, src, .. } | MInst::AdoxMem { dst, src, .. } => {
                f(dst, Mod);
                src.visit(f);
            }
            MInst::Punpcklqdq { dst, src } | MInst::Movhlps { dst, src } | MInst::RoundScalarVec { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::VexVarShift { dst, src, count, .. } => {
                f(src, Use);
                f(count, Use);
                f(dst, Def);
            }
            MInst::VexFma { dst, src1, src2, .. } => {
                f(dst, Mod);
                f(src1, Use);
                f(src2, Use);
            }
            MInst::VexFmaMem { dst, src1, src2, .. } => {
                f(dst, Mod);
                f(src1, Use);
                src2.visit(f);
            }
            MInst::Vex256FmaMem {
                dst_ptr,
                a_ptr,
                b_ptr,
                c_ptr,
                ..
            } => {
                f(dst_ptr, Use);
                f(a_ptr, Use);
                f(b_ptr, Use);
                f(c_ptr, Use);
            }
            MInst::Vex256VarShiftMem { dst_ptr, a_ptr, b_ptr, .. } => {
                f(dst_ptr, Use);
                f(a_ptr, Use);
                f(b_ptr, Use);
            }
            MInst::VexLoadDquYmm { dst, src } | MInst::VexBroadcastI128 { dst, src } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::VexStoreDquYmm { src, dst } => {
                f(src, Use);
                dst.visit(f);
            }
            MInst::VexMovYmm { dst, src }
            | MInst::VexMovToXmm { dst, src, .. }
            | MInst::VexMovFromXmm { dst, src, .. }
            | MInst::VexBroadcast { dst, src, .. }
            | MInst::VexExtractI128 { dst, src, .. }
            | MInst::VexShuffleImm { dst, src, .. }
            | MInst::VexShiftImm { dst, src, .. }
            | MInst::VexMovmsk { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::VexInsertI128 { dst, src1, src2, .. }
            | MInst::VexPackedRR { dst, src1, src2, .. }
            | MInst::VexPackedImmRR { dst, src1, src2, .. } => {
                f(src1, Use);
                f(src2, Use);
                f(dst, Def);
            }
            MInst::VexPackedRM { dst, src1, src2, .. } | MInst::VexPackedImmRM { dst, src1, src2, .. } => {
                f(src1, Use);
                src2.visit(f);
                f(dst, Def);
            }
            MInst::VexShuffleImmRM { dst, src, .. } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::VexPblendvb { dst, src1, src2, mask, .. } => {
                f(src1, Use);
                f(src2, Use);
                f(mask, Use);
                f(dst, Def);
            }
            MInst::VexPtest { a, b, .. } => {
                f(a, Use);
                f(b, Use);
            }
            MInst::VexOnesYmm { dst } => f(dst, Def),
            MInst::EvexLoadZmm { dst, src, .. } | MInst::EvexMovqLoad { dst, src } | MInst::EvexBroadcastI32x4 { dst, src } => {
                src.visit(f);
                f(dst, Def);
            }
            MInst::EvexStoreZmm { src, dst, .. } | MInst::EvexMovqStore { src, dst } => {
                f(src, Use);
                dst.visit(f);
            }
            MInst::EvexMovZmm { dst, src }
            | MInst::EvexMovXmm { dst, src }
            | MInst::EvexMovqToXmm { dst, src }
            | MInst::EvexMovqFromXmm { dst, src }
            | MInst::EvexBroadcastQFromGpr { dst, src }
            | MInst::EvexExtractI64x4 { dst, src, .. }
            | MInst::EvexRotateImm { dst, src, .. }
            | MInst::EvexShiftImm { dst, src, .. }
            | MInst::EvexShuffleImm { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::EvexInsertI64x4 { dst, src1, src2, .. }
            | MInst::EvexPackedRR { dst, src1, src2, .. }
            | MInst::EvexAlignD { dst, src1, src2, .. }
            | MInst::EvexShufpd { dst, src1, src2, .. }
            | MInst::EvexCmpMaskToGpr { dst, src1, src2, .. }
            | MInst::EvexCmpImmToGpr { dst, src1, src2, .. } => {
                f(src1, Use);
                f(src2, Use);
                f(dst, Def);
            }
            MInst::EvexPackedRM { dst, src1, src2, .. }
            | MInst::EvexCmpMaskMemToGpr { dst, src1, src2, .. }
            | MInst::EvexCmpImmMemToGpr { dst, src1, src2, .. } => {
                f(src1, Use);
                src2.visit(f);
                f(dst, Def);
            }
            MInst::EvexFma { dst, src1, src2, .. }
            | MInst::EvexTernlog { dst, src1, src2, .. }
            | MInst::EvexIfma { dst, src1, src2, .. } => {
                f(dst, Mod);
                f(src1, Use);
                f(src2, Use);
            }
            MInst::EvexFmaMem { dst, src1, src2, .. }
            | MInst::EvexTernlogMem { dst, src1, src2, .. }
            | MInst::EvexIfmaMem { dst, src1, src2, .. } => {
                f(dst, Mod);
                f(src1, Use);
                src2.visit(f);
            }
            MInst::EvexTestMask { src1, src2, .. } => {
                f(src1, Use);
                f(src2, Use);
            }
            MInst::Imul { dst, src, .. }
            | MInst::Cmov { dst, src, .. }
            | MInst::Sse { dst, src, .. }
            | MInst::Logic { dst, src, .. }
            | MInst::CmpScalar { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::SignExtendAccumulator { width } => {
                if *width == Width::W8 {
                    fixed(f, Gpr::Rax, Mod);
                } else {
                    fixed(f, Gpr::Rax, Use);
                    fixed(f, Gpr::Rdx, Def);
                }
            }
            MInst::Setcc { dst, .. } | MInst::FloatZero { dst } => f(dst, Def),
            MInst::Xchg { src, dst, .. } | MInst::LockXadd { src, dst, .. } => {
                f(src, Mod);
                dst.visit(f);
            }
            MInst::LockCmpxchg { src, dst, .. } => {
                f(src, Use);
                dst.visit(f);
                fixed(f, Gpr::Rax, Mod);
            }
            MInst::LockAlu { src, dst, .. } => {
                f(src, Use);
                dst.visit(f);
            }
            MInst::Ucomi { left, right, .. } => {
                f(left, Use);
                f(right, Use);
            }
            MInst::Call { target, uses, defs, .. } => {
                if let CallTarget::Reg(reg) = target {
                    f(reg, Use);
                }
                set_operands(f, *uses, Use);
                set_operands(f, *defs, Def);
            }
            MInst::TailCall { target, uses } => {
                if let CallTarget::Reg(reg) = target {
                    f(reg, Use);
                }
                set_operands(f, *uses, Use);
            }
            MInst::Ret { uses } => set_operands(f, *uses, Use),
            MInst::JumpTable { target, .. } => f(target, Use),
            MInst::Packed { op, dst, src } => {
                f(dst, Mod);
                f(src, Use);
                if op.implicit_xmm0() {
                    let mut reg = xmm_reg(0);
                    f(&mut reg, Use);
                    assert!(reg == xmm_reg(0), "fixed operands keep their register");
                }
            }
            MInst::PackedImm { op, dst, src, .. } => {
                use crate::packed::PackedImmOp;
                let kind = if matches!(op, PackedImmOp::Pshufd | PackedImmOp::Pshuflw | PackedImmOp::Pshufhw) {
                    Def
                } else {
                    Mod
                };
                f(src, Use);
                f(dst, kind);
            }
            MInst::PackedShiftImm { dst, .. } => f(dst, Mod),
            MInst::Pinsrw { dst, src, .. } | MInst::Pinsr { dst, src, .. } | MInst::Crc32 { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::Pextrw { dst, src, .. } | MInst::Pextr { dst, src, .. } | MInst::Movmsk { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::LockCmpxchg16b { dst } => {
                dst.visit(f);
                fixed(f, Gpr::Rax, Mod);
                fixed(f, Gpr::Rdx, Mod);
                fixed(f, Gpr::Rbx, Use);
                fixed(f, Gpr::Rcx, Use);
            }
            MInst::TlsGetAddr { .. } => {
                fixed(f, Gpr::Rdi, Def);
                fixed(f, Gpr::Rax, Def);
            }
            MInst::RepMovsb => {
                fixed(f, Gpr::Rdi, Mod);
                fixed(f, Gpr::Rsi, Mod);
                fixed(f, Gpr::Rcx, Mod);
            }
            MInst::RepStosb => {
                fixed(f, Gpr::Rdi, Mod);
                fixed(f, Gpr::Rcx, Mod);
                fixed(f, Gpr::Rax, Use);
            }
            MInst::Mfence | MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::Trap | MInst::Unreachable | MInst::Std | MInst::Cld => {}
        }
    }
}

#[inline(always)]
fn push_set_operands(operands: &mut Vec<Operand>, set: PRegSet, kind: OperandKind) {
    let mut bits = set.0;
    while bits != 0 {
        let idx = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        operands.push(Operand {
            reg: Reg::Physical(PReg::from_index(idx)),
            kind,
        });
    }
}

#[inline(always)]
fn gpr_bit(p: PReg) -> u16 {
    if p.class() == RegClass::Int { 1u16 << p.index() } else { 0 }
}

impl MInst {
    #[inline]
    pub(crate) fn preserves_flags(&self) -> bool {
        match self {
            MInst::Copy { .. }
            | MInst::Load { .. }
            | MInst::Store { .. }
            | MInst::FloatLoad { .. }
            | MInst::FloatStore { .. }
            | MInst::VectorLoad { .. }
            | MInst::VectorStore { .. }
            | MInst::PrefetchT0 { .. }
            | MInst::Lea { .. }
            | MInst::Lea32 { .. }
            | MInst::Extend { .. }
            | MInst::Rorx { .. }
            | MInst::RorxMem { .. }
            | MInst::Mulx { .. }
            | MInst::MulxMem { .. }
            | MInst::FloatZero { .. }
            | MInst::MovToXmm { .. }
            | MInst::MovFromXmm { .. }
            | MInst::CvtIntToFloat { .. }
            | MInst::CvtFloatToInt { .. }
            | MInst::CvtFloatToIntRound { .. }
            | MInst::CvtPackedFloatToInt { .. }
            | MInst::CvtFloatToFloat { .. }
            | MInst::FloatRound { .. }
            | MInst::RoundScalarVec { .. }
            | MInst::RoundPacked { .. }
            | MInst::VexVarShift { .. }
            | MInst::VexFma { .. }
            | MInst::VexFmaMem { .. }
            | MInst::VexLoadDquYmm { .. }
            | MInst::VexStoreDquYmm { .. }
            | MInst::VexMovYmm { .. }
            | MInst::VexMovToXmm { .. }
            | MInst::VexMovFromXmm { .. }
            | MInst::VexBroadcast { .. }
            | MInst::VexBroadcastI128 { .. }
            | MInst::VexInsertI128 { .. }
            | MInst::VexExtractI128 { .. }
            | MInst::VexPackedRR { .. }
            | MInst::VexPackedRM { .. }
            | MInst::VexPackedImmRR { .. }
            | MInst::VexPackedImmRM { .. }
            | MInst::VexShuffleImm { .. }
            | MInst::VexShuffleImmRM { .. }
            | MInst::VexShiftImm { .. }
            | MInst::VexPblendvb { .. }
            | MInst::VexMovmsk { .. }
            | MInst::VexOnesYmm { .. }
            | MInst::EvexLoadZmm { .. }
            | MInst::EvexStoreZmm { .. }
            | MInst::EvexMovZmm { .. }
            | MInst::EvexMovXmm { .. }
            | MInst::EvexMovqLoad { .. }
            | MInst::EvexMovqStore { .. }
            | MInst::EvexMovqToXmm { .. }
            | MInst::EvexMovqFromXmm { .. }
            | MInst::EvexBroadcastI32x4 { .. }
            | MInst::EvexBroadcastQFromGpr { .. }
            | MInst::EvexExtractI64x4 { .. }
            | MInst::EvexInsertI64x4 { .. }
            | MInst::EvexPackedRR { .. }
            | MInst::EvexPackedRM { .. }
            | MInst::EvexRotateImm { .. }
            | MInst::EvexShiftImm { .. }
            | MInst::EvexShuffleImm { .. }
            | MInst::EvexAlignD { .. }
            | MInst::EvexShufpd { .. }
            | MInst::EvexFma { .. }
            | MInst::EvexFmaMem { .. }
            | MInst::EvexTernlog { .. }
            | MInst::EvexTernlogMem { .. }
            | MInst::EvexCmpMaskToGpr { .. }
            | MInst::EvexCmpMaskMemToGpr { .. }
            | MInst::EvexCmpImmToGpr { .. }
            | MInst::EvexCmpImmMemToGpr { .. }
            | MInst::EvexIfma { .. }
            | MInst::EvexIfmaMem { .. }
            | MInst::Sse { .. }
            | MInst::Logic { .. }
            | MInst::CmpScalar { .. }
            | MInst::Punpcklqdq { .. }
            | MInst::Movhlps { .. } => true,
            MInst::MovImm { imm, .. } => *imm != 0,
            _ => false,
        }
    }

    #[inline]
    pub fn instantiate(&mut self, pregs: &[PReg]) {
        if pregs.is_empty() {
            return;
        }
        match self {
            MInst::Alu { dst, src, .. }
            | MInst::Imul { dst, src, .. }
            | MInst::Cmov { dst, src, .. }
            | MInst::Sse { dst, src, .. }
            | MInst::Logic { dst, src, .. }
            | MInst::CmpScalar { dst, src, .. }
            | MInst::DoubleShift { dst, src, .. }
            | MInst::Punpcklqdq { dst, src }
            | MInst::Movhlps { dst, src }
            | MInst::RoundScalarVec { dst, src, .. }
            | MInst::Pinsrw { dst, src, .. }
            | MInst::Pinsr { dst, src, .. }
            | MInst::Crc32 { dst, src, .. } => {
                *dst = Reg::Physical(pregs[0]);
                *src = Reg::Physical(pregs[1]);
            }
            MInst::AluImm { dst, .. }
            | MInst::MovImm { dst, .. }
            | MInst::Shift { dst, .. }
            | MInst::Unary { dst, .. }
            | MInst::Bswap { dst, .. }
            | MInst::BitImm { dst, .. }
            | MInst::Setcc { dst, .. }
            | MInst::FloatZero { dst }
            | MInst::PackedShiftImm { dst, .. } => {
                *dst = Reg::Physical(pregs[0]);
            }
            MInst::Copy { dst, src, .. }
            | MInst::Extend { dst, src, .. }
            | MInst::MovToXmm { dst, src, .. }
            | MInst::MovFromXmm { dst, src, .. }
            | MInst::CvtIntToFloat { dst, src, .. }
            | MInst::CvtFloatToInt { dst, src, .. }
            | MInst::CvtFloatToIntRound { dst, src, .. }
            | MInst::CvtPackedFloatToInt { dst, src, .. }
            | MInst::CvtFloatToFloat { dst, src, .. }
            | MInst::FloatRound { dst, src, .. }
            | MInst::RoundPacked { dst, src, .. }
            | MInst::ImulImm { dst, src, .. }
            | MInst::BitScan { dst, src, .. }
            | MInst::Pextrw { dst, src, .. }
            | MInst::Pextr { dst, src, .. }
            | MInst::Movmsk { dst, src, .. }
            | MInst::PackedImm { dst, src, .. } => {
                *src = Reg::Physical(pregs[0]);
                *dst = Reg::Physical(pregs[1]);
            }
            MInst::Load { dst, src, .. }
            | MInst::FloatLoad { dst, src, .. }
            | MInst::Lea { dst, src }
            | MInst::Lea32 { dst, src }
            | MInst::VectorLoad { dst, src }
            | MInst::ImulMemImm { dst, src, .. } => {
                let mut cursor = 0usize;
                src.instantiate_amode(pregs, &mut cursor);
                *dst = Reg::Physical(pregs[cursor]);
            }
            MInst::Store { src, dst, .. }
            | MInst::FloatStore { src, dst, .. }
            | MInst::VectorStore { src, dst }
            | MInst::AluMemReg { dst, src, .. }
            | MInst::LockAlu { src, dst, .. } => {
                *src = Reg::Physical(pregs[0]);
                let mut cursor = 1usize;
                dst.instantiate_amode(pregs, &mut cursor);
            }
            MInst::StoreImm { dst, .. }
            | MInst::CmpMemImm { dst, .. }
            | MInst::AluMemImm { dst, .. }
            | MInst::TestMemImm { dst, .. }
            | MInst::PrefetchT0 { src: dst } => {
                let mut cursor = 0usize;
                dst.instantiate_amode(pregs, &mut cursor);
            }
            MInst::AluMem { dst, src, .. }
            | MInst::ImulMem { dst, src, .. }
            | MInst::CmovMem { dst, src, .. }
            | MInst::SseMem { dst, src, .. } => {
                *dst = Reg::Physical(pregs[0]);
                let mut cursor = 1usize;
                src.instantiate_amode(pregs, &mut cursor);
            }
            MInst::Test { left, right, .. } | MInst::Bt { left, bit: right, .. } | MInst::Ucomi { left, right, .. } => {
                *left = Reg::Physical(pregs[0]);
                *right = Reg::Physical(pregs[1]);
            }
            MInst::TestImm { left, .. } | MInst::BtImm { left, .. } => {
                *left = Reg::Physical(pregs[0]);
            }
            MInst::JumpTable { target, .. } => {
                *target = Reg::Physical(pregs[0]);
            }
            _ => {
                let mut cursor = 0usize;
                self.visit(&mut |reg, _| {
                    *reg = Reg::Physical(pregs[cursor]);
                    cursor += 1;
                });
                assert!(cursor == pregs.len(), "operand order is stable");
            }
        }
    }

    #[inline]
    pub fn uses_ymm(&self) -> bool {
        matches!(
            *self,
            MInst::VexLoadDquYmm { .. }
                | MInst::VexStoreDquYmm { .. }
                | MInst::VexFma { wide: true, .. }
                | MInst::VexFmaMem { wide: true, .. }
                | MInst::VexMovYmm { .. }
                | MInst::VexBroadcastI128 { .. }
                | MInst::VexInsertI128 { .. }
                | MInst::VexExtractI128 { .. }
                | MInst::VexBroadcast { wide: true, .. }
                | MInst::VexPackedRR { wide: true, .. }
                | MInst::VexPackedRM { wide: true, .. }
                | MInst::VexPackedImmRR { wide: true, .. }
                | MInst::VexPackedImmRR {
                    op: VexPackedImmOp::Vperm2i128,
                    ..
                }
                | MInst::VexPackedImmRM { wide: true, .. }
                | MInst::VexPackedImmRM {
                    op: VexPackedImmOp::Vperm2i128,
                    ..
                }
                | MInst::VexShuffleImm { wide: true, .. }
                | MInst::VexShuffleImm {
                    op: VexShuffleImmOp::Vpermq,
                    ..
                }
                | MInst::VexShuffleImmRM { wide: true, .. }
                | MInst::VexShuffleImmRM {
                    op: VexShuffleImmOp::Vpermq,
                    ..
                }
                | MInst::VexShiftImm { wide: true, .. }
                | MInst::VexPblendvb { wide: true, .. }
                | MInst::VexMovmsk { wide: true, .. }
                | MInst::VexPtest { wide: true, .. }
                | MInst::VexOnesYmm { .. }
                | MInst::EvexLoadZmm { .. }
                | MInst::EvexStoreZmm { .. }
                | MInst::EvexMovZmm { .. }
                | MInst::EvexBroadcastI32x4 { .. }
                | MInst::EvexBroadcastQFromGpr { .. }
                | MInst::EvexExtractI64x4 { .. }
                | MInst::EvexInsertI64x4 { .. }
                | MInst::EvexPackedRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexPackedRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexRotateImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexShiftImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexShuffleImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexAlignD {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexShufpd {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexFma {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexFmaMem {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexTernlog {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexTernlogMem {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpMaskToGpr {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpMaskMemToGpr {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpImmToGpr {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpImmMemToGpr {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexIfma {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexIfmaMem {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | MInst::EvexTestMask {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
        )
    }

    #[inline]
    pub fn uses_evex_xmm(&self) -> bool {
        matches!(
            *self,
            MInst::EvexMovXmm { .. }
                | MInst::EvexMovqLoad { .. }
                | MInst::EvexMovqStore { .. }
                | MInst::EvexMovqToXmm { .. }
                | MInst::EvexMovqFromXmm { .. }
                | MInst::EvexPackedRR {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexRotateImm {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexShiftImm {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexPackedRM {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexShuffleImm {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexShufpd {
                    width: EvexWidth::W128,
                    ..
                }
                | MInst::EvexTernlog {
                    width: EvexWidth::W128,
                    ..
                }
        )
    }

    #[inline]
    pub fn uses_zmm(&self) -> bool {
        matches!(
            *self,
            MInst::EvexLoadZmm { .. }
                | MInst::EvexStoreZmm { .. }
                | MInst::EvexMovZmm { .. }
                | MInst::EvexBroadcastI32x4 { .. }
                | MInst::EvexBroadcastQFromGpr { .. }
                | MInst::EvexExtractI64x4 { .. }
                | MInst::EvexInsertI64x4 { .. }
                | MInst::EvexPackedRR {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexPackedRM {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexRotateImm {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexShiftImm {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexShuffleImm {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexAlignD {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexShufpd {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexFma {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexFmaMem {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexTernlog {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexTernlogMem {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpMaskToGpr {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpMaskMemToGpr {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpImmToGpr {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexCmpImmMemToGpr {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexIfma {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexIfmaMem {
                    width: EvexWidth::W512,
                    ..
                }
                | MInst::EvexTestMask {
                    width: EvexWidth::W512,
                    ..
                }
        )
    }

    #[inline]
    pub fn gpr_use_def(&self, pregs: &[PReg]) -> (u16, u16) {
        if pregs.is_empty() {
            return (0, 0);
        }
        match *self {
            MInst::Alu { op, .. } => {
                let b0 = gpr_bit(pregs[0]);
                let b1 = gpr_bit(pregs[1]);
                let _ = op;
                (b0 | b1, 0)
            }
            MInst::Mulx { .. } => (gpr_bit(pregs[0]) | gpr_bit(pregs[1]), gpr_bit(pregs[2]) | gpr_bit(pregs[3])),
            MInst::MulxMem { ref src, .. } => {
                let mut cursor = 1usize;
                let used = gpr_bit(pregs[0]) | src.gpr_use_mask(pregs, &mut cursor);
                (used, gpr_bit(pregs[cursor]) | gpr_bit(pregs[cursor + 1]))
            }
            MInst::AluImm { .. }
            | MInst::Shift { .. }
            | MInst::Unary { .. }
            | MInst::Bswap { .. }
            | MInst::BitImm { .. }
            | MInst::TestImm { .. }
            | MInst::BtImm { .. }
            | MInst::PackedShiftImm { .. } => (gpr_bit(pregs[0]), 0),
            MInst::MovImm { .. } | MInst::Setcc { .. } | MInst::FloatZero { .. } => (0, gpr_bit(pregs[0])),
            MInst::Copy { .. }
            | MInst::Extend { .. }
            | MInst::MovToXmm { .. }
            | MInst::MovFromXmm { .. }
            | MInst::CvtIntToFloat { .. }
            | MInst::CvtFloatToInt { .. }
            | MInst::CvtFloatToIntRound { .. }
            | MInst::CvtPackedFloatToInt { .. }
            | MInst::CvtFloatToFloat { .. }
            | MInst::FloatRound { .. }
            | MInst::RoundPacked { .. }
            | MInst::ImulImm { .. }
            | MInst::BitScan { .. }
            | MInst::Rorx { .. }
            | MInst::Pextrw { .. }
            | MInst::Pextr { .. }
            | MInst::Movmsk { .. } => (gpr_bit(pregs[0]), gpr_bit(pregs[1])),
            MInst::Load { ref src, .. }
            | MInst::FloatLoad { ref src, .. }
            | MInst::Lea { ref src, .. }
            | MInst::Lea32 { ref src, .. }
            | MInst::VectorLoad { ref src, .. }
            | MInst::ImulMemImm { ref src, .. }
            | MInst::RorxMem { ref src, .. } => {
                let mut cursor = 0usize;
                let used = src.gpr_use_mask(pregs, &mut cursor);
                (used, gpr_bit(pregs[cursor]))
            }
            MInst::Store { ref dst, .. }
            | MInst::FloatStore { ref dst, .. }
            | MInst::VectorStore { ref dst, .. }
            | MInst::AluMemReg { ref dst, .. }
            | MInst::LockAlu { ref dst, .. } => {
                let mut cursor = 1usize;
                let used = gpr_bit(pregs[0]) | dst.gpr_use_mask(pregs, &mut cursor);
                (used, 0)
            }
            MInst::StoreImm { ref dst, .. }
            | MInst::CmpMemImm { ref dst, .. }
            | MInst::AluMemImm { ref dst, .. }
            | MInst::TestMemImm { ref dst, .. }
            | MInst::PrefetchT0 { src: ref dst } => {
                let mut cursor = 0usize;
                (dst.gpr_use_mask(pregs, &mut cursor), 0)
            }
            MInst::AluMem { ref src, .. }
            | MInst::ImulMem { ref src, .. }
            | MInst::AdcxMem { ref src, .. }
            | MInst::AdoxMem { ref src, .. }
            | MInst::CmovMem { ref src, .. }
            | MInst::SseMem { ref src, .. } => {
                let mut cursor = 1usize;
                let used = gpr_bit(pregs[0]) | src.gpr_use_mask(pregs, &mut cursor);
                (used, 0)
            }
            MInst::Test { .. }
            | MInst::Bt { .. }
            | MInst::Ucomi { .. }
            | MInst::Imul { .. }
            | MInst::Adcx { .. }
            | MInst::Adox { .. }
            | MInst::Cmov { .. }
            | MInst::Sse { .. }
            | MInst::Logic { .. }
            | MInst::CmpScalar { .. }
            | MInst::DoubleShift { .. }
            | MInst::Punpcklqdq { .. }
            | MInst::Movhlps { .. }
            | MInst::RoundScalarVec { .. }
            | MInst::Pinsrw { .. }
            | MInst::Pinsr { .. }
            | MInst::Crc32 { .. } => (gpr_bit(pregs[0]) | gpr_bit(pregs[1]), 0),
            _ => {
                let mut cursor = 0usize;
                let mut used = 0u16;
                let mut defined = 0u16;
                let mut copy = *self;
                copy.visit(&mut |_, role| {
                    let bit = gpr_bit(pregs[cursor]);
                    cursor += 1;
                    match role {
                        OperandKind::Use | OperandKind::Mod => used |= bit,
                        OperandKind::Def => defined |= bit,
                    }
                });
                (used, defined)
            }
        }
    }
}

impl MachInst for MInst {
    #[inline]
    fn collect_operands(&self, operands: &mut Vec<Operand>) {
        use OperandKind::{Def, Mod, Use};
        match *self {
            MInst::Alu { op, dst, src, .. } => {
                operands.push(Operand {
                    reg: dst,
                    kind: alu_dst_kind(op),
                });
                operands.push(Operand::use_of(src));
            }
            MInst::AluImm { op, dst, .. } => operands.push(Operand {
                reg: dst,
                kind: alu_dst_kind(op),
            }),
            MInst::Copy { dst, src, .. }
            | MInst::Extend { dst, src, .. }
            | MInst::MovToXmm { dst, src, .. }
            | MInst::MovFromXmm { dst, src, .. }
            | MInst::CvtIntToFloat { dst, src, .. }
            | MInst::CvtFloatToInt { dst, src, .. }
            | MInst::CvtFloatToIntRound { dst, src, .. }
            | MInst::CvtPackedFloatToInt { dst, src, .. }
            | MInst::CvtFloatToFloat { dst, src, .. }
            | MInst::FloatRound { dst, src, .. }
            | MInst::RoundPacked { dst, src, .. }
            | MInst::ImulImm { dst, src, .. }
            | MInst::BitScan { dst, src, .. }
            | MInst::Rorx { dst, src, .. }
            | MInst::Pextrw { dst, src, .. }
            | MInst::Pextr { dst, src, .. }
            | MInst::Movmsk { dst, src, .. } => {
                operands.push(Operand::use_of(src));
                operands.push(Operand::def_of(dst));
            }
            MInst::Andn { dst, src1, src2, .. } => {
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
                operands.push(Operand::def_of(dst));
            }
            MInst::AndnMem { dst, src1, ref src2, .. } => {
                operands.push(Operand::use_of(src1));
                src2.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::Mulx { dst_hi, dst_lo, src, .. } => {
                operands.push(Operand::use_of(gpr_reg(Gpr::Rdx)));
                operands.push(Operand::use_of(src));
                operands.push(Operand::def_of(dst_hi));
                operands.push(Operand::def_of(dst_lo));
            }
            MInst::MulxMem {
                dst_hi, dst_lo, ref src, ..
            } => {
                operands.push(Operand::use_of(gpr_reg(Gpr::Rdx)));
                src.push_operands(operands);
                operands.push(Operand::def_of(dst_hi));
                operands.push(Operand::def_of(dst_lo));
            }
            MInst::Adcx { dst, src, .. } | MInst::Adox { dst, src, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src));
            }
            MInst::AdcxMem { dst, ref src, .. } | MInst::AdoxMem { dst, ref src, .. } => {
                operands.push(Operand::mod_of(dst));
                src.push_operands(operands);
            }
            MInst::MovImm { dst, .. } | MInst::Setcc { dst, .. } | MInst::FloatZero { dst } => {
                operands.push(Operand::def_of(dst));
            }
            MInst::Load { dst, ref src, .. }
            | MInst::FloatLoad { dst, ref src, .. }
            | MInst::Lea { dst, ref src }
            | MInst::Lea32 { dst, ref src }
            | MInst::VectorLoad { dst, ref src }
            | MInst::ImulMemImm { dst, ref src, .. }
            | MInst::RorxMem { dst, ref src, .. } => {
                src.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::Store { src, ref dst, .. }
            | MInst::FloatStore { src, ref dst, .. }
            | MInst::VectorStore { src, ref dst }
            | MInst::AluMemReg { ref dst, src, .. }
            | MInst::LockAlu { src, ref dst, .. } => {
                operands.push(Operand::use_of(src));
                dst.push_operands(operands);
            }
            MInst::StoreImm { ref dst, .. }
            | MInst::CmpMemImm { ref dst, .. }
            | MInst::AluMemImm { ref dst, .. }
            | MInst::TestMemImm { ref dst, .. }
            | MInst::PrefetchT0 { src: ref dst } => dst.push_operands(operands),
            MInst::AluMem { op, dst, ref src, .. } => {
                operands.push(Operand {
                    reg: dst,
                    kind: alu_dst_kind(op),
                });
                src.push_operands(operands);
            }
            MInst::Test { left, right, .. } | MInst::Bt { left, bit: right, .. } | MInst::Ucomi { left, right, .. } => {
                operands.push(Operand::use_of(left));
                operands.push(Operand::use_of(right));
            }
            MInst::TestImm { left, .. } | MInst::BtImm { left, .. } => operands.push(Operand::use_of(left)),
            MInst::Shift { dst, .. }
            | MInst::Unary { dst, .. }
            | MInst::Bswap { dst, .. }
            | MInst::BitImm { dst, .. }
            | MInst::PackedShiftImm { dst, .. } => operands.push(Operand::mod_of(dst)),
            MInst::Imul { dst, src, .. }
            | MInst::Cmov { dst, src, .. }
            | MInst::Sse { dst, src, .. }
            | MInst::Logic { dst, src, .. }
            | MInst::CmpScalar { dst, src, .. }
            | MInst::DoubleShift { dst, src, .. }
            | MInst::Punpcklqdq { dst, src }
            | MInst::Movhlps { dst, src }
            | MInst::RoundScalarVec { dst, src, .. }
            | MInst::Pinsrw { dst, src, .. }
            | MInst::Pinsr { dst, src, .. }
            | MInst::Crc32 { dst, src, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src));
            }
            MInst::ImulMem { dst, ref src, .. } | MInst::CmovMem { dst, ref src, .. } | MInst::SseMem { dst, ref src, .. } => {
                operands.push(Operand::mod_of(dst));
                src.push_operands(operands);
            }
            MInst::UcomiMem { left, ref right, .. } => {
                operands.push(Operand::use_of(left));
                right.push_operands(operands);
            }
            MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::Mfence | MInst::Trap | MInst::Unreachable | MInst::Std | MInst::Cld => {}
            MInst::JumpTable { target, .. } => operands.push(Operand::use_of(target)),
            MInst::Call { target, uses, defs, .. } => {
                if let CallTarget::Reg(reg) = target {
                    operands.push(Operand::use_of(reg));
                }
                push_set_operands(operands, uses, Use);
                push_set_operands(operands, defs, Def);
            }
            MInst::TailCall { target, uses } => {
                if let CallTarget::Reg(reg) = target {
                    operands.push(Operand::use_of(reg));
                }
                push_set_operands(operands, uses, Use);
            }
            MInst::Ret { uses } => push_set_operands(operands, uses, Use),
            MInst::ShiftCl { dst, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(gpr_reg(Gpr::Rcx)));
            }
            MInst::DoubleShiftCl { dst, src, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src));
                operands.push(Operand::use_of(gpr_reg(Gpr::Rcx)));
            }
            MInst::MulDiv { op, src, width } => {
                operands.push(Operand::use_of(src));
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rax)));
                let divides = matches!(op, UnaryOp::Div | UnaryOp::Idiv);
                if width != Width::W8 {
                    operands.push(Operand {
                        reg: gpr_reg(Gpr::Rdx),
                        kind: if divides { Mod } else { Def },
                    });
                }
            }
            MInst::SignExtendAccumulator { width } => {
                if width == Width::W8 {
                    operands.push(Operand::mod_of(gpr_reg(Gpr::Rax)));
                } else {
                    operands.push(Operand::use_of(gpr_reg(Gpr::Rax)));
                    operands.push(Operand::def_of(gpr_reg(Gpr::Rdx)));
                }
            }
            MInst::Xchg { src, ref dst, .. } | MInst::LockXadd { src, ref dst, .. } => {
                operands.push(Operand::mod_of(src));
                dst.push_operands(operands);
            }
            MInst::LockCmpxchg { src, ref dst, .. } => {
                operands.push(Operand::use_of(src));
                dst.push_operands(operands);
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rax)));
            }
            MInst::Packed { op, dst, src } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src));
                if op.implicit_xmm0() {
                    operands.push(Operand::use_of(xmm_reg(0)));
                }
            }
            MInst::PackedImm { op, dst, src, .. } => {
                use crate::packed::PackedImmOp;
                let kind = if matches!(op, PackedImmOp::Pshufd | PackedImmOp::Pshuflw | PackedImmOp::Pshufhw) {
                    Def
                } else {
                    Mod
                };
                operands.push(Operand::use_of(src));
                operands.push(Operand { reg: dst, kind });
            }
            MInst::LockCmpxchg16b { ref dst } => {
                dst.push_operands(operands);
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rax)));
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rdx)));
                operands.push(Operand::use_of(gpr_reg(Gpr::Rbx)));
                operands.push(Operand::use_of(gpr_reg(Gpr::Rcx)));
            }
            MInst::TlsGetAddr { .. } => {
                operands.push(Operand::def_of(gpr_reg(Gpr::Rdi)));
                operands.push(Operand::def_of(gpr_reg(Gpr::Rax)));
            }
            MInst::RepMovsb => {
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rdi)));
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rsi)));
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rcx)));
            }
            MInst::VexVarShift { dst, src, count, .. } => {
                operands.push(Operand::use_of(src));
                operands.push(Operand::use_of(count));
                operands.push(Operand::def_of(dst));
            }
            MInst::VexFma { dst, src1, src2, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
            }
            MInst::VexFmaMem { dst, src1, ref src2, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src1));
                src2.push_operands(operands);
            }
            MInst::Vex256FmaMem {
                dst_ptr,
                a_ptr,
                b_ptr,
                c_ptr,
                ..
            } => {
                operands.push(Operand::use_of(dst_ptr));
                operands.push(Operand::use_of(a_ptr));
                operands.push(Operand::use_of(b_ptr));
                operands.push(Operand::use_of(c_ptr));
            }
            MInst::Vex256VarShiftMem { dst_ptr, a_ptr, b_ptr, .. } => {
                operands.push(Operand::use_of(dst_ptr));
                operands.push(Operand::use_of(a_ptr));
                operands.push(Operand::use_of(b_ptr));
            }
            MInst::VexLoadDquYmm { dst, ref src } | MInst::VexBroadcastI128 { dst, ref src } => {
                src.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::VexStoreDquYmm { src, ref dst } => {
                operands.push(Operand::use_of(src));
                dst.push_operands(operands);
            }
            MInst::VexMovYmm { dst, src }
            | MInst::VexMovToXmm { dst, src, .. }
            | MInst::VexMovFromXmm { dst, src, .. }
            | MInst::VexBroadcast { dst, src, .. }
            | MInst::VexExtractI128 { dst, src, .. }
            | MInst::VexShuffleImm { dst, src, .. }
            | MInst::VexShiftImm { dst, src, .. }
            | MInst::VexMovmsk { dst, src, .. } => {
                operands.push(Operand::use_of(src));
                operands.push(Operand::def_of(dst));
            }
            MInst::VexInsertI128 { dst, src1, src2, .. }
            | MInst::VexPackedRR { dst, src1, src2, .. }
            | MInst::VexPackedImmRR { dst, src1, src2, .. } => {
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
                operands.push(Operand::def_of(dst));
            }
            MInst::VexPackedRM { dst, src1, ref src2, .. } | MInst::VexPackedImmRM { dst, src1, ref src2, .. } => {
                operands.push(Operand::use_of(src1));
                src2.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::VexShuffleImmRM { dst, ref src, .. } => {
                src.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::VexPblendvb { dst, src1, src2, mask, .. } => {
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
                operands.push(Operand::use_of(mask));
                operands.push(Operand::def_of(dst));
            }
            MInst::VexPtest { a, b, .. } => {
                operands.push(Operand::use_of(a));
                operands.push(Operand::use_of(b));
            }
            MInst::VexOnesYmm { dst } => operands.push(Operand::def_of(dst)),
            MInst::EvexLoadZmm { dst, ref src, .. } | MInst::EvexMovqLoad { dst, ref src } | MInst::EvexBroadcastI32x4 { dst, ref src } => {
                src.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::EvexStoreZmm { src, ref dst, .. } | MInst::EvexMovqStore { src, ref dst } => {
                operands.push(Operand::use_of(src));
                dst.push_operands(operands);
            }
            MInst::EvexMovZmm { dst, src }
            | MInst::EvexMovXmm { dst, src }
            | MInst::EvexMovqToXmm { dst, src }
            | MInst::EvexMovqFromXmm { dst, src }
            | MInst::EvexBroadcastQFromGpr { dst, src }
            | MInst::EvexExtractI64x4 { dst, src, .. }
            | MInst::EvexRotateImm { dst, src, .. }
            | MInst::EvexShiftImm { dst, src, .. }
            | MInst::EvexShuffleImm { dst, src, .. } => {
                operands.push(Operand::use_of(src));
                operands.push(Operand::def_of(dst));
            }
            MInst::EvexInsertI64x4 { dst, src1, src2, .. }
            | MInst::EvexPackedRR { dst, src1, src2, .. }
            | MInst::EvexAlignD { dst, src1, src2, .. }
            | MInst::EvexShufpd { dst, src1, src2, .. }
            | MInst::EvexCmpMaskToGpr { dst, src1, src2, .. }
            | MInst::EvexCmpImmToGpr { dst, src1, src2, .. } => {
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
                operands.push(Operand::def_of(dst));
            }
            MInst::EvexPackedRM { dst, src1, ref src2, .. }
            | MInst::EvexCmpMaskMemToGpr { dst, src1, ref src2, .. }
            | MInst::EvexCmpImmMemToGpr { dst, src1, ref src2, .. } => {
                operands.push(Operand::use_of(src1));
                src2.push_operands(operands);
                operands.push(Operand::def_of(dst));
            }
            MInst::EvexFma { dst, src1, src2, .. }
            | MInst::EvexTernlog { dst, src1, src2, .. }
            | MInst::EvexIfma { dst, src1, src2, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
            }
            MInst::EvexFmaMem { dst, src1, ref src2, .. }
            | MInst::EvexTernlogMem { dst, src1, ref src2, .. }
            | MInst::EvexIfmaMem { dst, src1, ref src2, .. } => {
                operands.push(Operand::mod_of(dst));
                operands.push(Operand::use_of(src1));
                src2.push_operands(operands);
            }
            MInst::EvexTestMask { src1, src2, .. } => {
                operands.push(Operand::use_of(src1));
                operands.push(Operand::use_of(src2));
            }
            MInst::RepStosb => {
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rdi)));
                operands.push(Operand::mod_of(gpr_reg(Gpr::Rcx)));
                operands.push(Operand::use_of(gpr_reg(Gpr::Rax)));
            }
        }
    }

    fn clobbers(&self) -> PRegSet {
        match self {
            MInst::Call { clobbers, .. } | MInst::TlsGetAddr { clobbers, .. } => *clobbers,
            MInst::Vex256FmaMem { .. } => {
                let mut set = PRegSet::EMPTY;
                set.insert(xmm_preg(0));
                set.insert(xmm_preg(1));
                set.insert(xmm_preg(2));
                set
            }
            MInst::Vex256VarShiftMem { .. } => {
                let mut set = PRegSet::EMPTY;
                set.insert(xmm_preg(0));
                set.insert(xmm_preg(1));
                set
            }
            _ => PRegSet::EMPTY,
        }
    }

    fn copy_regs(&self) -> Option<(Reg, Reg)> {
        match self {
            MInst::Copy { dst, src, .. } => Some((*dst, *src)),
            _ => None,
        }
    }

    fn branch_targets(&self, targets: &mut Vec<u32>) {
        match self {
            MInst::Jmp { target } => targets.push(*target),
            MInst::Call { landing_pad, .. } if *landing_pad != LANDING_PAD_NONE => targets.push(*landing_pad),
            MInst::Jcc { taken, not_taken, .. } => {
                targets.push(*taken);
                targets.push(*not_taken);
            }
            _ => {}
        }
    }

    fn has_table_targets(&self) -> bool {
        matches!(self, MInst::JumpTable { .. })
    }

    fn is_rematerializable(&self) -> bool {
        matches!(
            self,
            MInst::MovImm { dst: Reg::Virtual(_), .. }
                | MInst::FloatZero { dst: Reg::Virtual(_) }
                | MInst::Lea {
                    dst: Reg::Virtual(_),
                    src: Amode::Slot { .. }
                        | Amode::Label { .. }
                        | Amode::Symbol {
                            access: SymbolAccess::Direct,
                            ..
                        },
                }
        )
    }

    fn remat_cost(&self) -> u8 {
        match *self {
            MInst::MovImm {
                width: Width::W64, imm, ..
            } if imm < i64::from(i32::MIN) || imm > i64::from(u32::MAX) => 4,
            MInst::Lea {
                src: Amode::Label { .. }, ..
            } => 3,
            MInst::Lea {
                src: Amode::Symbol { .. }, ..
            } => 2,
            _ => 1,
        }
    }

    fn is_terminator(&self) -> bool {
        matches!(
            self,
            MInst::Jmp { .. }
                | MInst::Jcc { .. }
                | MInst::TailCall { .. }
                | MInst::Ret { .. }
                | MInst::Trap
                | MInst::Unreachable
                | MInst::JumpTable { .. }
        )
    }
}
