use crate::encode::Sym;
use crate::inst::{Inst, MemOp, MemSize};
use crate::regs::{Cond, Reg as Hw};
use nanorust_codegen::{MachInst, Operand, OperandKind, PReg, PRegSet, Reg, RegClass, VReg};

pub const OPERANDS_MAX: usize = 4;
pub const LANDING_PAD_NONE: u32 = u32::MAX;

const PHYS_TAG: u32 = 0x8000_0000;

#[inline(always)]
pub fn pack_reg(reg: Reg) -> u32 {
    match reg {
        Reg::Virtual(v) => {
            debug_assert!(v.0 < PHYS_TAG);
            v.0
        }
        Reg::Physical(p) => PHYS_TAG | (p.index() as u32),
    }
}

#[inline(always)]
pub fn unpack_reg(raw: u32) -> Reg {
    if raw & PHYS_TAG != 0 {
        Reg::Physical(PReg::from_index((raw & !PHYS_TAG) as usize))
    } else {
        Reg::Virtual(VReg(raw))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ops {
    pub regs: [u32; OPERANDS_MAX],
    pub kinds: [OperandKind; OPERANDS_MAX],
    pub len: u8,
}

impl Ops {
    #[inline]
    pub fn new(operands: &[Operand]) -> Ops {
        assert!(operands.len() <= OPERANDS_MAX);
        let mut regs = [PHYS_TAG; OPERANDS_MAX];
        let mut kinds = [OperandKind::Use; OPERANDS_MAX];
        for (i, operand) in operands.iter().enumerate() {
            regs[i] = pack_reg(operand.reg);
            kinds[i] = operand.kind;
        }
        Ops {
            regs,
            kinds,
            len: operands.len() as u8,
        }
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
        old: VReg,
        temp: VReg,
        status: VReg,
        addr: VReg,
        value: VReg,
    },
    CasLoop {
        size: MemSize,
        acquire: bool,
        release: bool,
        old: VReg,
        status: VReg,
        addr: VReg,
        expected: VReg,
        new: VReg,
    },
    PairLoop {
        op: PairLoopOp,
        acquire: bool,
        release: bool,
        regs: [VReg; PAIR_LOOP_REGS],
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
    Table {
        len: u8,
        tbx: bool,
        arr: crate::neon::Arr,
        dst: Reg,
        index: Reg,
        table_base: u8,
    },
    Ret {
        uses: PRegSet,
    },
    Trap,
}

#[inline]
fn push_set_operands(operands: &mut Vec<Operand>, set: PRegSet, kind: OperandKind) {
    for preg in set.iter() {
        operands.push(Operand {
            reg: Reg::Physical(preg),
            kind,
        });
    }
}

impl MachInst for MInst {
    #[inline]
    fn collect_operands(&self, operands: &mut Vec<Operand>) {
        use OperandKind::{Def, Mod, Use};
        match *self {
            MInst::Op { ops, .. } => {
                let len = ops.len as usize;
                for i in 0..len {
                    operands.push(Operand {
                        reg: unpack_reg(ops.regs[i]),
                        kind: ops.kinds[i],
                    });
                }
            }
            MInst::Copy { dst, src, .. } => {
                operands.push(Operand { reg: dst, kind: Def });
                operands.push(Operand { reg: src, kind: Use });
            }
            MInst::SymAddr { dst, .. } | MInst::SlotAddr { dst, .. } | MInst::ArgAddr { dst, .. } => {
                operands.push(Operand { reg: dst, kind: Def });
            }
            MInst::SlotMem { op, rt, .. } | MInst::ArgMem { op, rt, .. } | MInst::SymMem { op, rt, .. } => {
                operands.push(Operand {
                    reg: rt,
                    kind: if op.info().load { Def } else { Use },
                });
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
                operands.push(Operand {
                    reg: Reg::Virtual(old),
                    kind: Mod,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(temp),
                    kind: Mod,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(status),
                    kind: Mod,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(addr),
                    kind: Use,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(value),
                    kind: Use,
                });
            }
            MInst::CasLoop {
                old,
                status,
                addr,
                expected,
                new,
                ..
            } => {
                operands.push(Operand {
                    reg: Reg::Virtual(old),
                    kind: Mod,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(status),
                    kind: Mod,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(addr),
                    kind: Use,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(expected),
                    kind: Use,
                });
                operands.push(Operand {
                    reg: Reg::Virtual(new),
                    kind: Use,
                });
            }
            MInst::PairLoop { regs, .. } => {
                for (index, reg) in regs.into_iter().enumerate() {
                    operands.push(Operand {
                        reg: Reg::Virtual(reg),
                        kind: if index < PAIR_LOOP_WRITTEN { Mod } else { Use },
                    });
                }
            }
            MInst::Call { target, uses, defs, .. } => {
                if let CallTarget::Reg(reg) = target {
                    operands.push(Operand { reg, kind: Use });
                }
                push_set_operands(operands, uses, Use);
                push_set_operands(operands, defs, Def);
            }
            MInst::TailCall { target, uses } => {
                if let CallTarget::Reg(reg) = target {
                    operands.push(Operand { reg, kind: Use });
                }
                push_set_operands(operands, uses, Use);
            }
            MInst::Ret { uses } => push_set_operands(operands, uses, Use),
            MInst::TlsAddr { .. } => {
                operands.push(Operand {
                    reg: int_reg(0),
                    kind: Def,
                });
            }
            MInst::CbzJump { rt, .. } | MInst::TbzJump { rt, .. } => {
                operands.push(Operand { reg: rt, kind: Use });
            }
            MInst::Table {
                len,
                tbx,
                dst,
                index,
                table_base,
                ..
            } => {
                operands.push(Operand {
                    reg: dst,
                    kind: if tbx { Mod } else { Def },
                });
                operands.push(Operand { reg: index, kind: Use });
                for k in 0..len {
                    operands.push(Operand {
                        reg: float_reg((table_base + k) & 31),
                        kind: Use,
                    });
                }
            }
            MInst::Jump { .. } | MInst::CondJump { .. } | MInst::Trap => {}
        }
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
