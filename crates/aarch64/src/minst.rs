use crate::encode::Sym;
use crate::inst::{Inst, MemOp, MemSize};
use crate::regs::{Cond, Reg as Hw};
use nanorust_codegen::{MachInst, Operand, OperandKind, PReg, PRegSet, Reg, RegClass, VReg};

pub const OPERANDS_MAX: usize = 4;
pub const LANDING_PAD_NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ops {
    pub list: [Operand; OPERANDS_MAX],
    pub len: u8,
}

impl Ops {
    pub fn new(operands: &[Operand]) -> Ops {
        assert!(operands.len() <= OPERANDS_MAX);
        let mut list = [Operand::use_of(Reg::Physical(PReg::new(RegClass::Int, 0))); OPERANDS_MAX];
        list[..operands.len()].copy_from_slice(operands);
        Ops {
            list,
            len: operands.len() as u8,
        }
    }

    pub fn as_slice(&self) -> &[Operand] {
        &self.list[..self.len as usize]
    }
}

pub fn int_preg(number: u8) -> PReg {
    PReg::new(RegClass::Int, number)
}

pub fn float_preg(number: u8) -> PReg {
    PReg::new(RegClass::Float, number)
}

pub fn int_reg(number: u8) -> Reg {
    Reg::Physical(int_preg(number))
}

pub fn float_reg(number: u8) -> Reg {
    Reg::Physical(float_preg(number))
}

pub fn x(index: usize) -> Hw {
    Hw::x(index as u8)
}

pub fn v(index: usize) -> Hw {
    Hw::v(index as u8)
}

pub fn def(vreg: VReg) -> Operand {
    Operand::def_of(Reg::Virtual(vreg))
}

pub fn use_(vreg: VReg) -> Operand {
    Operand::use_of(Reg::Virtual(vreg))
}

pub fn mod_(vreg: VReg) -> Operand {
    Operand::mod_of(Reg::Virtual(vreg))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CallTarget {
    Symbol(Sym),
    Reg(Reg),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RmwKind {
    Xchg,
    Add,
    Sub,
    And,
    Nand,
    Or,
    Xor,
    Smax,
    Smin,
    Umax,
    Umin,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PairLoopOp {
    Load,
    Store,
    Rmw(RmwKind),
    Cas,
}

pub const PAIR_LOOP_REGS: usize = 10;
pub const PAIR_LOOP_WRITTEN: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MInst {
    Op {
        inst: Inst,
        ops: Ops,
    },
    Copy {
        class: RegClass,
        dst: Reg,
        src: Reg,
    },
    SymAddr {
        dst: Reg,
        symbol: Sym,
        addend: i64,
        got: bool,
    },
    SlotAddr {
        dst: Reg,
        slot: u32,
        offset: i64,
    },
    SlotMem {
        op: MemOp,
        rt: Reg,
        slot: u32,
        offset: i64,
    },
    SlotZero {
        op: MemOp,
        slot: u32,
        offset: i64,
    },
    SymMem {
        op: MemOp,
        rt: Reg,
        symbol: Sym,
        addend: i32,
    },
    SymZero {
        op: MemOp,
        symbol: Sym,
        addend: i32,
    },
    ArgMem {
        op: MemOp,
        rt: Reg,
        offset: u32,
        incoming: bool,
    },
    ArgAddr {
        dst: Reg,
        offset: u32,
        incoming: bool,
    },
    RmwLoop {
        op: RmwKind,
        size: MemSize,
        acquire: bool,
        release: bool,
        old: Reg,
        temp: Reg,
        status: Reg,
        addr: Reg,
        value: Reg,
    },
    CasLoop {
        size: MemSize,
        acquire: bool,
        release: bool,
        old: Reg,
        status: Reg,
        addr: Reg,
        expected: Reg,
        new: Reg,
    },
    PairLoop {
        op: PairLoopOp,
        acquire: bool,
        release: bool,
        regs: [Reg; PAIR_LOOP_REGS],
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
    TlsAddr {
        symbol: Sym,
        darwin: bool,
        clobbers: PRegSet,
    },
    Jump {
        target: u32,
    },
    CondJump {
        cond: Cond,
        taken: u32,
        not_taken: u32,
    },
    CbzJump {
        nonzero: bool,
        size: crate::regs::Size,
        rt: Reg,
        taken: u32,
        not_taken: u32,
    },
    TbzJump {
        nonzero: bool,
        rt: Reg,
        bit: u8,
        taken: u32,
        not_taken: u32,
    },
    Ret {
        uses: PRegSet,
    },
    Trap,
}

fn set_operands(f: &mut dyn FnMut(&mut Reg, OperandKind), set: PRegSet, kind: OperandKind) {
    for preg in set.iter() {
        let mut reg = Reg::Physical(preg);
        f(&mut reg, kind);
    }
}

impl MInst {
    pub fn visit(&mut self, f: &mut dyn FnMut(&mut Reg, OperandKind)) {
        use OperandKind::{Def, Mod, Use};
        match self {
            MInst::Op { ops, .. } => {
                let len = ops.len as usize;
                for operand in &mut ops.list[..len] {
                    f(&mut operand.reg, operand.kind);
                }
            }
            MInst::Copy { dst, src, .. } => {
                f(dst, Def);
                f(src, Use);
            }
            MInst::SymAddr { dst, .. } | MInst::SlotAddr { dst, .. } | MInst::ArgAddr { dst, .. } => f(dst, Def),
            MInst::SlotMem { op, rt, .. } | MInst::ArgMem { op, rt, .. } | MInst::SymMem { op, rt, .. } => {
                f(rt, if op.info().load { Def } else { Use })
            }
            MInst::SlotZero { .. } | MInst::SymZero { .. } => {}
            MInst::RmwLoop {
                old,
                temp,
                status,
                addr,
                value,
                ..
            } => {
                f(old, Mod);
                f(temp, Mod);
                f(status, Mod);
                f(addr, Use);
                f(value, Use);
            }
            MInst::CasLoop {
                old,
                status,
                addr,
                expected,
                new,
                ..
            } => {
                f(old, Mod);
                f(status, Mod);
                f(addr, Use);
                f(expected, Use);
                f(new, Use);
            }
            MInst::PairLoop { regs, .. } => {
                for (index, reg) in regs.iter_mut().enumerate() {
                    f(reg, if index < PAIR_LOOP_WRITTEN { Mod } else { Use });
                }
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
            MInst::TlsAddr { .. } => {
                let mut reg = int_reg(0);
                f(&mut reg, Def);
            }
            MInst::CbzJump { rt, .. } | MInst::TbzJump { rt, .. } => f(rt, Use),
            MInst::Jump { .. } | MInst::CondJump { .. } | MInst::Trap => {}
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
            MInst::Call { clobbers, .. } | MInst::TlsAddr { clobbers, .. } => *clobbers,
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
            MInst::Jump { target } => targets.push(*target),
            MInst::Call { landing_pad, .. } if *landing_pad != LANDING_PAD_NONE => targets.push(*landing_pad),
            MInst::CondJump { taken, not_taken, .. }
            | MInst::CbzJump { taken, not_taken, .. }
            | MInst::TbzJump { taken, not_taken, .. } => {
                targets.push(*taken);
                targets.push(*not_taken);
            }
            _ => {}
        }
    }

    fn is_terminator(&self) -> bool {
        matches!(
            self,
            MInst::Jump { .. }
                | MInst::CondJump { .. }
                | MInst::CbzJump { .. }
                | MInst::TbzJump { .. }
                | MInst::TailCall { .. }
                | MInst::Ret { .. }
                | MInst::Trap
        )
    }
}
