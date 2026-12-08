use crate::inst::{
    AluOp, BitCountOp, BitImmOp, DoubleShiftOp, FloatPredicate, Label, LogicOp, Scale, ShiftOp, SseOp, Symbol, SymbolAccess, UnaryOp,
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
        target: Symbol,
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
            MInst::CmpMemImm { dst, .. } | MInst::AluMemImm { dst, .. } => dst.visit(f),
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
            | MInst::CvtFloatToFloat { dst, src, .. }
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
            MInst::BitScan { dst, src, .. } => {
                f(src, Use);
                f(dst, Def);
            }
            MInst::Punpcklqdq { dst, src } | MInst::Movhlps { dst, src } => {
                f(dst, Mod);
                f(src, Use);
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
            MInst::TailCall { uses, .. } => set_operands(f, *uses, Use),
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
            MInst::Pinsrw { dst, src, .. } | MInst::Crc32 { dst, src, .. } => {
                f(dst, Mod);
                f(src, Use);
            }
            MInst::Pextrw { dst, src, .. } | MInst::Movmsk { dst, src, .. } => {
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

impl MachInst for MInst {
    fn collect_operands(&self, operands: &mut Vec<Operand>) {
        let mut copy = *self;
        copy.visit(&mut |reg, kind| operands.push(Operand { reg: *reg, kind }));
    }

    fn clobbers(&self) -> PRegSet {
        match self {
            MInst::Call { clobbers, .. } | MInst::TlsGetAddr { clobbers, .. } => *clobbers,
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
