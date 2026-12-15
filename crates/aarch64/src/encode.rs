use crate::inst::{
    Addr, Barrier, BarrierOption, BitfieldOp, CcmpOperand, CselOp, FpMulAddOp, FpToIntOp, FpUnOp, IndexExtend, Inst, LogicImmOp, LogicOp,
    MemOp, MovOp, MulOp, Op1, Op2, PairClass, PairMode, PairOp, RmwOp, Shift, SysReg,
};
use crate::regs::{Fp, Reg, Size};
use nanorust_index::{Idx, IndexVec};
use nanorust_object::RelocKind;
use std::fmt;

pub const CODE_SIZE_MAX_BYTES: u32 = 1 << 30;
pub const LABEL_COUNT_MAX: u32 = 1 << 24;
pub const LOOP_ALIGN_BYTES: u32 = 64;
const NOP_WORD: u32 = 0xd503_201f;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Label(pub u32);

impl Idx for Label {
    #[inline]
    fn new(index: usize) -> Label {
        Label(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Sym(pub u32);

impl Idx for Sym {
    #[inline]
    fn new(index: usize) -> Sym {
        Sym(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeReloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub symbol: Sym,
    pub addend: i64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EncodeError {
    ImmediateOutOfRange { what: &'static str, value: i64 },
    BadRegister { what: &'static str, reg: Reg },
    BadOperands { what: &'static str },
    UnboundLabel { label: Label },
    CodeTooLarge { size_bytes: u64 },
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::ImmediateOutOfRange { what, value } => write!(f, "aarch64: {what} immediate {value} out of range"),
            EncodeError::BadRegister { what, reg } => write!(f, "aarch64: register {reg:?} not allowed as {what}"),
            EncodeError::BadOperands { what } => write!(f, "aarch64: invalid operands: {what}"),
            EncodeError::UnboundLabel { label } => write!(f, "aarch64: label {} never bound", label.0),
            EncodeError::CodeTooLarge { size_bytes } => write!(f, "aarch64: {size_bytes} bytes of code exceeds the limit"),
        }
    }
}

impl std::error::Error for EncodeError {}

type Encoded = Result<u32, EncodeError>;

#[inline(always)]
pub(crate) fn gz(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_gpr() || reg.is_zr() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

#[inline(always)]
pub(crate) fn gs(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_gpr() || reg.is_sp() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

#[inline(always)]
fn gpr(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_gpr() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

#[inline(always)]
pub(crate) fn vr(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_vector() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

#[inline(always)]
pub(crate) fn range(what: &'static str, value: i64, min: i64, max: i64) -> Result<(), EncodeError> {
    if value < min || value > max {
        Err(EncodeError::ImmediateOutOfRange { what, value })
    } else {
        Ok(())
    }
}

#[inline(always)]
fn branch_field(what: &'static str, offset: i32, bits: u32) -> Encoded {
    if offset % 4 != 0 {
        return Err(EncodeError::ImmediateOutOfRange {
            what,
            value: i64::from(offset),
        });
    }
    let words = i64::from(offset) / 4;
    range(what, words, -(1 << (bits - 1)), (1 << (bits - 1)) - 1)?;
    Ok((words as u32) & ((1u32 << bits) - 1))
}

pub fn logical_immediate(imm: u64, size: Size) -> Option<(u32, u32, u32)> {
    let value = match size {
        Size::X => imm,
        Size::W => {
            if imm >> 32 != 0 {
                return None;
            }
            imm | (imm << 32)
        }
    };
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut element = 64u32;
    while element > 2 {
        let half = element >> 1;
        let mask = (1u64 << half) - 1;
        if (value & mask) != ((value >> half) & mask) {
            break;
        }
        element = half;
    }
    let mask = if element == 64 { u64::MAX } else { (1u64 << element) - 1 };
    let pattern = value & mask;
    let ones = pattern.count_ones();
    assert!(ones > 0 && ones < element);
    let low = (1u64 << ones) - 1;
    let rotation = if (pattern & 1) == 0 {
        let tz = pattern.trailing_zeros();
        if (pattern >> tz) != low {
            return None;
        }
        element - tz
    } else {
        let inv = (!pattern) & mask;
        let tz_zero = inv.trailing_zeros();
        let zeros = element - ones;
        let zero_low = (1u64 << zeros) - 1;
        if (inv >> tz_zero) != zero_low {
            return None;
        }
        if tz_zero == ones { 0 } else { ones - tz_zero }
    };
    let n = u32::from(element == 64);
    let imms = (!((element << 1) - 1) & 0x3f) | (ones - 1);
    Some((n, rotation, imms))
}

fn sysreg_bits(sysreg: SysReg) -> u32 {
    let (op0, op1, crn, crm, op2) = match sysreg {
        SysReg::TpidrEl0 => (3u32, 3u32, 13u32, 0u32, 2u32),
        SysReg::Nzcv => (3, 3, 4, 2, 0),
        SysReg::Fpcr => (3, 3, 4, 4, 0),
        SysReg::Fpsr => (3, 3, 4, 4, 1),
    };
    ((op0 - 2) << 14) | (op1 << 11) | (crn << 7) | (crm << 3) | op2
}

fn barrier_crm(option: BarrierOption) -> u32 {
    match option {
        BarrierOption::Sy => 0xf,
        BarrierOption::Ish => 0xb,
        BarrierOption::Ishld => 0x9,
        BarrierOption::Ishst => 0xa,
    }
}

#[inline(always)]
pub(crate) fn shift_amount(size: Size, amount: u8) -> Encoded {
    range("shift amount", i64::from(amount), 0, i64::from(size.bits()) - 1)?;
    Ok(u32::from(amount))
}

fn mem_rt(op: MemOp, rt: Reg) -> Encoded {
    if op.info().vector {
        vr(rt, "vector transfer register")
    } else {
        gz(rt, "transfer register")
    }
}

#[inline]
pub(crate) fn encode_mem(op: MemOp, rt: Reg, addr: Addr) -> Encoded {
    let info = op.info();
    let top = (info.size_field << 30) | (u32::from(info.vector) << 26);
    let t = mem_rt(op, rt)?;
    let writeback_clash = |base: Reg| !info.vector && rt == base && !base.is_sp();
    match addr {
        Addr::Scaled { base, offset } => {
            let rn = gs(base, "base")?;
            let scale = info.access_bytes;
            if offset % scale != 0 {
                return Err(EncodeError::ImmediateOutOfRange {
                    what: "scaled offset",
                    value: i64::from(offset),
                });
            }
            range("scaled offset", i64::from(offset / scale), 0, 4095)?;
            Ok(0x3900_0000 | top | (info.opc << 22) | ((offset / scale) << 10) | (rn << 5) | t)
        }
        Addr::Unscaled { base, offset } | Addr::PreIndex { base, offset } | Addr::PostIndex { base, offset } => {
            let rn = gs(base, "base")?;
            range("unscaled offset", i64::from(offset), -256, 255)?;
            let mode = match addr {
                Addr::Unscaled { .. } => 0,
                Addr::PreIndex { .. } => 3,
                _ => 1,
            };
            if mode != 0 && writeback_clash(base) {
                return Err(EncodeError::BadOperands {
                    what: "writeback base equals transfer register",
                });
            }
            Ok(0x3800_0000 | top | (info.opc << 22) | (((offset as u32) & 0x1ff) << 12) | (mode << 10) | (rn << 5) | t)
        }
        Addr::Register {
            base,
            index,
            extend,
            shift,
        } => {
            let rn = gs(base, "base")?;
            let rm = gz(index, "index")?;
            let option = match extend {
                IndexExtend::Uxtw => 2,
                IndexExtend::Lsl => 3,
                IndexExtend::Sxtw if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64ExtendOption) => 7,
                IndexExtend::Sxtw => 6,
                IndexExtend::Sxtx => 7,
            };
            Ok(0x3820_0800 | top | (info.opc << 22) | (rm << 16) | (option << 13) | (u32::from(shift) << 12) | (rn << 5) | t)
        }
        Addr::Literal { offset } => {
            let (opc, vector) = match op {
                MemOp::LdrW => (0, 0),
                MemOp::LdrX => (1, 0),
                MemOp::Ldrsw => (2, 0),
                MemOp::LdrS => (0, 1),
                MemOp::LdrD => (1, 1),
                MemOp::LdrQ => (2, 1),
                _ => {
                    return Err(EncodeError::BadOperands {
                        what: "literal load of this kind",
                    });
                }
            };
            let imm19 = branch_field("literal offset", offset, 19)?;
            Ok(0x1800_0000 | (opc << 30) | (vector << 26) | (imm19 << 5) | t)
        }
    }
}

#[inline]
pub(crate) fn encode_pair(op: PairOp, class: PairClass, rt: Reg, rt2: Reg, base: Reg, offset: i16, mode: PairMode) -> Encoded {
    let (opc, vector, scale) = match (op, class) {
        (PairOp::Ldpsw, PairClass::X) => (1u32, false, 4i64),
        (PairOp::Ldpsw, _) => {
            return Err(EncodeError::BadOperands {
                what: "ldpsw needs X registers",
            });
        }
        (_, PairClass::W) => (0, false, 4),
        (_, PairClass::X) => (2, false, 8),
        (_, PairClass::S) => (0, true, 4),
        (_, PairClass::D) => (1, true, 8),
        (_, PairClass::Q) => (2, true, 16),
    };
    let (t, t2) = if vector {
        (vr(rt, "pair register")?, vr(rt2, "pair register")?)
    } else {
        (gz(rt, "pair register")?, gz(rt2, "pair register")?)
    };
    let rn = gs(base, "base")?;
    let load = op != PairOp::Stp;
    if load && rt == rt2 {
        return Err(EncodeError::BadOperands {
            what: "load pair into one register",
        });
    }
    if mode != PairMode::Offset && !vector && !base.is_sp() && (rt == base || rt2 == base) {
        return Err(EncodeError::BadOperands {
            what: "writeback base equals a pair register",
        });
    }
    let offset = i64::from(offset);
    if offset % scale != 0 {
        return Err(EncodeError::ImmediateOutOfRange {
            what: "pair offset",
            value: offset,
        });
    }
    range("pair offset", offset / scale, -64, 63)?;
    let imm7 = ((offset / scale) as u32) & 0x7f;
    let mode = match mode {
        PairMode::PostIndex => 1,
        PairMode::Offset => 2,
        PairMode::PreIndex => 3,
    };
    Ok(0x2800_0000
        | (opc << 30)
        | (u32::from(vector) << 26)
        | (mode << 23)
        | (u32::from(load) << 22)
        | (imm7 << 15)
        | (t2 << 10)
        | (rn << 5)
        | t)
}

pub fn encode(inst: &Inst) -> Encoded {
    match *inst {
        Inst::AddImm {
            op,
            flags,
            size,
            rd,
            rn,
            imm12,
            shift12,
        } => {
            let d = if flags { gz(rd, "destination")? } else { gs(rd, "destination")? };
            let n = gs(rn, "source")?;
            range("add immediate", i64::from(imm12), 0, 4095)?;
            Ok(0x1100_0000
                | (size.sf() << 31)
                | ((op as u32) << 30)
                | (u32::from(flags) << 29)
                | (u32::from(shift12) << 22)
                | (u32::from(imm12) << 10)
                | (n << 5)
                | d)
        }
        Inst::AddShifted {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => {
            if shift == Shift::Ror {
                return Err(EncodeError::BadOperands {
                    what: "ror shift on add/sub",
                });
            }
            let amount = shift_amount(size, amount)?;
            Ok(0x0b00_0000
                | (size.sf() << 31)
                | ((op as u32) << 30)
                | (u32::from(flags) << 29)
                | ((shift as u32) << 22)
                | (gz(rm, "source")? << 16)
                | (amount << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::AddExtended {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
            extend,
            amount,
        } => {
            let d = if flags { gz(rd, "destination")? } else { gs(rd, "destination")? };
            range("extend amount", i64::from(amount), 0, 4)?;
            Ok(0x0b20_0000
                | (size.sf() << 31)
                | ((op as u32) << 30)
                | (u32::from(flags) << 29)
                | (gz(rm, "source")? << 16)
                | ((extend as u32) << 13)
                | (u32::from(amount) << 10)
                | (gs(rn, "source")? << 5)
                | d)
        }
        Inst::AddCarry {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
        } => Ok(0x1a00_0000
            | (size.sf() << 31)
            | ((op as u32) << 30)
            | (u32::from(flags) << 29)
            | (gz(rm, "source")? << 16)
            | (gz(rn, "source")? << 5)
            | gz(rd, "destination")?),
        Inst::Logical {
            op,
            size,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => {
            let (opc, n) = match op {
                LogicOp::And => (0, 0),
                LogicOp::Bic => (0, 1),
                LogicOp::Orr => (1, 0),
                LogicOp::Orn => (1, 1),
                LogicOp::Eor => (2, 0),
                LogicOp::Eon => (2, 1),
                LogicOp::Ands => (3, 0),
                LogicOp::Bics => (3, 1),
            };
            let amount = shift_amount(size, amount)?;
            Ok(0x0a00_0000
                | (size.sf() << 31)
                | (opc << 29)
                | ((shift as u32) << 22)
                | (n << 21)
                | (gz(rm, "source")? << 16)
                | (amount << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::LogicalImm { op, size, rd, rn, imm } => {
            let d = if op == LogicImmOp::Ands {
                gz(rd, "destination")?
            } else {
                gs(rd, "destination")?
            };
            let Some((n, immr, imms)) = logical_immediate(imm, size) else {
                return Err(EncodeError::ImmediateOutOfRange {
                    what: "logical immediate",
                    value: imm as i64,
                });
            };
            Ok(0x1200_0000
                | (size.sf() << 31)
                | ((op as u32) << 29)
                | (n << 22)
                | (immr << 16)
                | (imms << 10)
                | (gz(rn, "source")? << 5)
                | d)
        }
        Inst::MovWide {
            op,
            size,
            rd,
            imm16,
            shift,
        } => {
            if shift % 16 != 0 || u32::from(shift) >= size.bits() {
                return Err(EncodeError::ImmediateOutOfRange {
                    what: "move wide shift",
                    value: i64::from(shift),
                });
            }
            let opc = match op {
                MovOp::Movn => 0,
                MovOp::Movz => 2,
                MovOp::Movk => 3,
            };
            Ok(0x1280_0000
                | (size.sf() << 31)
                | (opc << 29)
                | ((u32::from(shift) / 16) << 21)
                | (u32::from(imm16) << 5)
                | gz(rd, "destination")?)
        }
        Inst::Bitfield {
            op,
            size,
            rd,
            rn,
            immr,
            imms,
        } => {
            let immr = shift_amount(size, immr)?;
            let imms = shift_amount(size, imms)?;
            let opc = match op {
                BitfieldOp::Sbfm => 0,
                BitfieldOp::Bfm => 1,
                BitfieldOp::Ubfm => 2,
            };
            Ok(0x1300_0000
                | (size.sf() << 31)
                | (opc << 29)
                | (size.sf() << 22)
                | (immr << 16)
                | (imms << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::Extr { size, rd, rn, rm, lsb } => {
            let lsb = shift_amount(size, lsb)?;
            Ok(0x1380_0000
                | (size.sf() << 31)
                | (size.sf() << 22)
                | (gz(rm, "source")? << 16)
                | (lsb << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::DataProc2 { op, size, rd, rn, rm } => {
            let opcode = match op {
                Op2::Udiv => 2,
                Op2::Sdiv => 3,
                Op2::Lslv => 8,
                Op2::Lsrv => 9,
                Op2::Asrv => 10,
                Op2::Rorv => 11,
            };
            Ok(0x1ac0_0000
                | (size.sf() << 31)
                | (gz(rm, "source")? << 16)
                | (opcode << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::DataProc1 { op, size, rd, rn } => {
            let opcode = match (op, size) {
                (Op1::Rbit, _) => 0,
                (Op1::Rev16, _) => 1,
                (Op1::Rev32, Size::X) => 2,
                (Op1::Rev32, Size::W) => {
                    return Err(EncodeError::BadOperands {
                        what: "rev32 needs X registers",
                    });
                }
                (Op1::Rev, Size::W) => 2,
                (Op1::Rev, Size::X) => 3,
                (Op1::Clz, _) => 4,
                (Op1::Cls, _) => 5,
            };
            Ok(0x5ac0_0000 | (size.sf() << 31) | (opcode << 10) | (gz(rn, "source")? << 5) | gz(rd, "destination")?)
        }
        Inst::MulAdd { op, size, rd, rn, rm, ra } => {
            let (op31, o0) = match op {
                MulOp::Madd => (0, 0),
                MulOp::Msub => (0, 1),
                MulOp::Smaddl => (1, 0),
                MulOp::Smsubl => (1, 1),
                MulOp::Smulh => (2, 0),
                MulOp::Umaddl => (5, 0),
                MulOp::Umsubl => (5, 1),
                MulOp::Umulh => (6, 0),
            };
            if op31 != 0 && size != Size::X {
                return Err(EncodeError::BadOperands {
                    what: "long or high multiply needs X size",
                });
            }
            if matches!(op, MulOp::Smulh | MulOp::Umulh) && !ra.is_zr() {
                return Err(EncodeError::BadRegister {
                    what: "high multiply accumulator",
                    reg: ra,
                });
            }
            Ok(0x1b00_0000
                | (size.sf() << 31)
                | (op31 << 21)
                | (gz(rm, "source")? << 16)
                | (o0 << 15)
                | (gz(ra, "accumulator")? << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::CondSel {
            op,
            size,
            rd,
            rn,
            rm,
            cond,
        } => {
            let (o, o2) = match op {
                CselOp::Csel => (0, 0),
                CselOp::Csinc => (0, 1),
                CselOp::Csinv => (1, 0),
                CselOp::Csneg => (1, 1),
            };
            Ok(0x1a80_0000
                | (size.sf() << 31)
                | (o << 30)
                | (gz(rm, "source")? << 16)
                | (cond.bits() << 12)
                | (o2 << 10)
                | (gz(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::CondCmp {
            negate,
            size,
            rn,
            operand,
            nzcv,
            cond,
        } => {
            range("nzcv", i64::from(nzcv), 0, 15)?;
            let (field, immediate) = match operand {
                CcmpOperand::Reg(rm) => (gz(rm, "source")?, 0),
                CcmpOperand::Imm(imm) => {
                    range("conditional compare immediate", i64::from(imm), 0, 31)?;
                    (u32::from(imm), 1)
                }
            };
            Ok(0x3a40_0000
                | (size.sf() << 31)
                | (u32::from(!negate) << 30)
                | (field << 16)
                | (cond.bits() << 12)
                | (immediate << 11)
                | (gz(rn, "source")? << 5)
                | u32::from(nzcv))
        }
        Inst::Adr { rd, offset } => {
            range("adr offset", i64::from(offset), -(1 << 20), (1 << 20) - 1)?;
            let value = offset as u32;
            Ok(0x1000_0000 | ((value & 3) << 29) | (((value >> 2) & 0x7ffff) << 5) | gz(rd, "destination")?)
        }
        Inst::Adrp { rd, pages } => {
            range("adrp pages", i64::from(pages), -(1 << 20), (1 << 20) - 1)?;
            let value = pages as u32;
            Ok(0x9000_0000 | ((value & 3) << 29) | (((value >> 2) & 0x7ffff) << 5) | gz(rd, "destination")?)
        }
        Inst::B { offset } => Ok(0x1400_0000 | branch_field("branch offset", offset, 26)?),
        Inst::Bl { offset } => Ok(0x9400_0000 | branch_field("call offset", offset, 26)?),
        Inst::BCond { cond, offset } => Ok(0x5400_0000 | (branch_field("conditional branch offset", offset, 19)? << 5) | cond.bits()),
        Inst::Cbz { nonzero, size, rt, offset } => Ok(0x3400_0000
            | (size.sf() << 31)
            | (u32::from(nonzero) << 24)
            | (branch_field("compare and branch offset", offset, 19)? << 5)
            | gz(rt, "tested register")?),
        Inst::Tbz { nonzero, rt, bit, offset } => {
            range("test bit", i64::from(bit), 0, 63)?;
            let bit = u32::from(bit);
            Ok(0x3600_0000
                | ((bit >> 5) << 31)
                | (u32::from(nonzero) << 24)
                | ((bit & 31) << 19)
                | (branch_field("test and branch offset", offset, 14)? << 5)
                | gz(rt, "tested register")?)
        }
        Inst::Br { rn } => Ok(0xd61f_0000 | (gpr(rn, "branch target")? << 5)),
        Inst::Blr { rn } => Ok(0xd63f_0000 | (gpr(rn, "call target")? << 5)),
        Inst::Ret { rn } => Ok(0xd65f_0000 | (gpr(rn, "return address")? << 5)),
        Inst::Mem { op, rt, addr } => encode_mem(op, rt, addr),
        Inst::Pair {
            op,
            class,
            rt,
            rt2,
            base,
            offset,
            mode,
        } => encode_pair(op, class, rt, rt2, base, offset, mode),
        Inst::LoadExclusivePair { acquire, rt, rt2, rn } => {
            if rt == rt2 {
                return Err(EncodeError::BadOperands {
                    what: "load exclusive pair into one register",
                });
            }
            let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64PairRegisters);
            let (rt, rt2) = if planted { (rt2, rt) } else { (rt, rt2) };
            Ok(0xc87f_0000
                | (u32::from(acquire) << 15)
                | (gz(rt2, "second register")? << 10)
                | (gs(rn, "base")? << 5)
                | gz(rt, "first register")?)
        }
        Inst::StoreExclusivePair { release, rs, rt, rt2, rn } => {
            if rs == rt || rs == rt2 || (rs == rn && !rn.is_sp()) {
                return Err(EncodeError::BadOperands {
                    what: "store exclusive pair status register overlaps",
                });
            }
            Ok(0xc820_0000
                | (gz(rs, "status register")? << 16)
                | (u32::from(release) << 15)
                | (gz(rt2, "second register")? << 10)
                | (gs(rn, "base")? << 5)
                | gz(rt, "first register")?)
        }
        Inst::LoadExclusive { acquire, size, rt, rn } => {
            Ok(0x085f_7c00 | (size.field() << 30) | (u32::from(acquire) << 15) | (gs(rn, "base")? << 5) | gz(rt, "transfer register")?)
        }
        Inst::StoreExclusive { release, size, rs, rt, rn } => {
            if rs == rt || (rs == rn && !rn.is_sp()) {
                return Err(EncodeError::BadOperands {
                    what: "store exclusive status register overlaps",
                });
            }
            Ok(0x0800_7c00
                | (size.field() << 30)
                | (gz(rs, "status register")? << 16)
                | (u32::from(release) << 15)
                | (gs(rn, "base")? << 5)
                | gz(rt, "transfer register")?)
        }
        Inst::LoadAcquire { size, rt, rn } => {
            Ok(0x08df_fc00 | (size.field() << 30) | (gs(rn, "base")? << 5) | gz(rt, "transfer register")?)
        }
        Inst::StoreRelease { size, rt, rn } => {
            Ok(0x089f_fc00 | (size.field() << 30) | (gs(rn, "base")? << 5) | gz(rt, "transfer register")?)
        }
        Inst::AtomicRmw {
            op,
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => {
            let (o3, opc) = match op {
                RmwOp::Swp => (1, 0),
                other => (0, other as u32),
            };
            Ok(0x3820_0000
                | (size.field() << 30)
                | (u32::from(acquire) << 23)
                | (u32::from(release) << 22)
                | (gz(rs, "source")? << 16)
                | (o3 << 15)
                | (opc << 12)
                | (gs(rn, "base")? << 5)
                | gz(rt, "destination")?)
        }
        Inst::Cas {
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => Ok(0x08a0_7c00
            | (size.field() << 30)
            | (u32::from(acquire) << 22)
            | (gz(rs, "compare register")? << 16)
            | (u32::from(release) << 15)
            | (gs(rn, "base")? << 5)
            | gz(rt, "new value register")?),
        Inst::Barrier { barrier } => Ok(match barrier {
            Barrier::Dmb(option) => 0xd503_30bf | (barrier_crm(option) << 8),
            Barrier::Dsb(option) => 0xd503_309f | (barrier_crm(option) << 8),
            Barrier::Isb => 0xd503_3fdf,
        }),
        Inst::Nop => Ok(0xd503_201f),
        Inst::Brk { imm } => Ok(0xd420_0000 | (u32::from(imm) << 5)),
        Inst::Udf { imm } => Ok(u32::from(imm)),
        Inst::Svc { imm } => Ok(0xd400_0001 | (u32::from(imm) << 5)),
        Inst::Mrs { rt, sysreg } => Ok(0xd530_0000 | (sysreg_bits(sysreg) << 5) | gz(rt, "destination")?),
        Inst::Msr { sysreg, rt } => Ok(0xd510_0000 | (sysreg_bits(sysreg) << 5) | gz(rt, "source")?),
        Inst::FpBinary { op, ty, rd, rn, rm } => Ok(0x1e20_0800
            | (ty.ftype() << 22)
            | (vr(rm, "source")? << 16)
            | ((op as u32) << 12)
            | (vr(rn, "source")? << 5)
            | vr(rd, "destination")?),
        Inst::FpUnary { op, ty, rd, rn } => {
            let opcode = match op {
                FpUnOp::Fmov => 0,
                FpUnOp::Fabs => 1,
                FpUnOp::Fneg => 2,
                FpUnOp::Fsqrt => 3,
                FpUnOp::Frintn => 8,
                FpUnOp::Frintp => 9,
                FpUnOp::Frintm => 10,
                FpUnOp::Frintz => 11,
                FpUnOp::Frinta => 12,
                FpUnOp::Frintx => 14,
                FpUnOp::Frinti => 15,
            };
            Ok(0x1e20_4000 | (ty.ftype() << 22) | (opcode << 15) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
        }
        Inst::FpConvert { from, to, rd, rn } => {
            if from == to {
                return Err(EncodeError::BadOperands {
                    what: "fcvt between equal types",
                });
            }
            let opcode = 4 + to.ftype();
            Ok(0x1e20_4000 | (from.ftype() << 22) | (opcode << 15) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
        }
        Inst::FpCompare { ty, rn, rm, signaling } => {
            let (m, zero) = match rm {
                Some(rm) => (vr(rm, "source")?, 0),
                None => (0, 1),
            };
            Ok(0x1e20_2000 | (ty.ftype() << 22) | (m << 16) | (u32::from(signaling) << 4) | (zero << 3) | (vr(rn, "source")? << 5))
        }
        Inst::FpCondSel { ty, rd, rn, rm, cond } => Ok(0x1e20_0c00
            | (ty.ftype() << 22)
            | (vr(rm, "source")? << 16)
            | (cond.bits() << 12)
            | (vr(rn, "source")? << 5)
            | vr(rd, "destination")?),
        Inst::FpMulAdd { op, ty, rd, rn, rm, ra } => {
            let (o1, o0) = match op {
                FpMulAddOp::Fmadd => (0, 0),
                FpMulAddOp::Fmsub => (0, 1),
                FpMulAddOp::Fnmadd => (1, 0),
                FpMulAddOp::Fnmsub => (1, 1),
            };
            Ok(0x1f00_0000
                | (ty.ftype() << 22)
                | (o1 << 21)
                | (vr(rm, "source")? << 16)
                | (o0 << 15)
                | (vr(ra, "accumulator")? << 10)
                | (vr(rn, "source")? << 5)
                | vr(rd, "destination")?)
        }
        Inst::FpToInt { op, ty, size, rd, rn } => {
            let (rmode, opcode) = match op {
                FpToIntOp::Fcvtns => (0, 0),
                FpToIntOp::Fcvtnu => (0, 1),
                FpToIntOp::Fcvtps => (1, 0),
                FpToIntOp::Fcvtpu => (1, 1),
                FpToIntOp::Fcvtms => (2, 0),
                FpToIntOp::Fcvtmu => (2, 1),
                FpToIntOp::Fcvtzs => (3, 0),
                FpToIntOp::Fcvtzu => (3, 1),
                FpToIntOp::Fcvtas => (0, 4),
                FpToIntOp::Fcvtau => (0, 5),
            };
            Ok(0x1e20_0000
                | (size.sf() << 31)
                | (ty.ftype() << 22)
                | (rmode << 19)
                | (opcode << 16)
                | (vr(rn, "source")? << 5)
                | gz(rd, "destination")?)
        }
        Inst::IntToFp { signed, size, ty, rd, rn } => {
            let opcode = if signed { 2 } else { 3 };
            Ok(0x1e20_0000 | (size.sf() << 31) | (ty.ftype() << 22) | (opcode << 16) | (gz(rn, "source")? << 5) | vr(rd, "destination")?)
        }
        Inst::FmovToGpr { ty, size, rd, rn } => {
            fmov_general_check(ty, size)?;
            Ok(0x1e26_0000 | (size.sf() << 31) | (ty.ftype() << 22) | (vr(rn, "source")? << 5) | gz(rd, "destination")?)
        }
        Inst::FmovFromGpr { ty, size, rd, rn } => {
            fmov_general_check(ty, size)?;
            Ok(0x1e27_0000 | (size.sf() << 31) | (ty.ftype() << 22) | (gz(rn, "source")? << 5) | vr(rd, "destination")?)
        }
        Inst::FmovImm { ty, rd, imm8 } => Ok(0x1e20_1000 | (ty.ftype() << 22) | (u32::from(imm8) << 13) | vr(rd, "destination")?),
        Inst::VecMov { rd, rn } => {
            let n = vr(rn, "source")?;
            Ok(0x4ea0_1c00 | (n << 16) | (n << 5) | vr(rd, "destination")?)
        }
        Inst::Cnt8 { rd, rn } => Ok(0x0e20_5800 | (vr(rn, "source")? << 5) | vr(rd, "destination")?),
        Inst::Uaddlv8 { rd, rn } => Ok(0x2e30_3800 | (vr(rn, "source")? << 5) | vr(rd, "destination")?),
        Inst::Neon(neon) => neon.encode(),
    }
}

fn fmov_general_check(ty: Fp, size: Size) -> Result<(), EncodeError> {
    match (ty, size) {
        (Fp::S, Size::W) | (Fp::D, Size::X) | (Fp::H, _) => Ok(()),
        _ => Err(EncodeError::BadOperands {
            what: "fmov between registers of different widths",
        }),
    }
}

pub fn with_offset(inst: &Inst, offset: i32) -> Option<Inst> {
    Some(match *inst {
        Inst::B { .. } => Inst::B { offset },
        Inst::Bl { .. } => Inst::Bl { offset },
        Inst::BCond { cond, .. } => Inst::BCond { cond, offset },
        Inst::Cbz { nonzero, size, rt, .. } => Inst::Cbz { nonzero, size, rt, offset },
        Inst::Tbz { nonzero, rt, bit, .. } => Inst::Tbz { nonzero, rt, bit, offset },
        Inst::Adr { rd, .. } => Inst::Adr { rd, offset },
        Inst::Mem {
            op,
            rt,
            addr: Addr::Literal { .. },
        } => Inst::Mem {
            op,
            rt,
            addr: Addr::Literal { offset },
        },
        _ => return None,
    })
}

struct Fixup {
    offset: u32,
    label: Label,
    base_word: u32,
    inst: Inst,
}

#[derive(Default)]
pub struct Encoder {
    pub bytes: Vec<u8>,
    pub relocs: Vec<CodeReloc>,
    labels: IndexVec<Label, Option<u32>>,
    fixups: Vec<Fixup>,
    relax_work: Vec<(usize, u32, Inst)>,
    relax_pos: Vec<u32>,
    relax_buf: Vec<u8>,
    loops: Vec<(Label, u32)>,
    loop_ranges: Vec<(u32, u32)>,
    pad_work: Vec<(u32, u32)>,
    loop_aligned: bool,
}

impl Encoder {
    pub fn reset(&mut self) {
        self.bytes.clear();
        self.relocs.clear();
        self.labels.clear();
        self.fixups.clear();
        self.loops.clear();
        self.loop_aligned = false;
    }

    pub fn reserve(&mut self, bytes: usize, labels: usize) {
        if self.bytes.capacity() < bytes {
            self.bytes.reserve(bytes - self.bytes.len());
        }
        if self.labels.capacity() < labels {
            self.labels.reserve(labels - self.labels.len());
        }
    }

    pub fn new() -> Encoder {
        Encoder::default()
    }

    #[inline(always)]
    pub fn offset(&self) -> u32 {
        self.bytes.len() as u32
    }

    #[inline(always)]
    pub fn label(&mut self) -> Label {
        assert!(self.labels.len() < LABEL_COUNT_MAX as usize);
        self.labels.push(None)
    }

    #[inline(always)]
    pub fn is_bound(&self, label: Label) -> bool {
        self.labels[label].is_some()
    }

    pub fn bind(&mut self, label: Label) {
        let slot = &mut self.labels[label];
        assert!(slot.is_none());
        *slot = Some(self.bytes.len() as u32);
    }

    #[inline(always)]
    pub fn label_offset(&self, label: Label) -> Option<u32> {
        self.labels[label]
    }

    #[inline(always)]
    pub fn word(&mut self, word: u32) {
        let len = self.bytes.len();
        if self.bytes.capacity() - len < 4 {
            self.bytes.reserve(4);
        }
        unsafe {
            std::ptr::copy_nonoverlapping(word.to_le_bytes().as_ptr(), self.bytes.as_mut_ptr().add(len), 4);
            self.bytes.set_len(len + 4);
        }
    }

    #[inline(always)]
    pub fn emit(&mut self, inst: &Inst) -> Result<(), EncodeError> {
        let word = encode(inst)?;
        self.word(word);
        Ok(())
    }

    pub fn emit_to_label(&mut self, inst: &Inst, label: Label) -> Result<(), EncodeError> {
        let Some(placeholder) = with_offset(inst, 0) else {
            return Err(EncodeError::BadOperands {
                what: "label target on an instruction without a pc-relative offset",
            });
        };
        let word = encode(&placeholder)?;
        self.fixups.push(Fixup {
            offset: self.offset(),
            label,
            base_word: word,
            inst: placeholder,
        });
        self.word(word);
        Ok(())
    }

    pub fn emit_reloc(&mut self, inst: &Inst, kind: RelocKind, symbol: Sym, addend: i64) -> Result<(), EncodeError> {
        self.relocs.push(CodeReloc {
            offset: self.offset(),
            kind,
            symbol,
            addend,
        });
        self.emit(inst)
    }

    pub fn mark_loop(&mut self, header: Label) {
        let Some(start) = self.labels[header] else {
            panic!("a loop header is bound before its latch");
        };
        assert!(start <= self.offset());
        if start < self.offset() {
            self.loops.push((header, self.offset()));
        }
    }

    pub fn loop_aligned(&self) -> bool {
        self.loop_aligned
    }

    pub fn finish(&mut self) -> Result<(), EncodeError> {
        self.finish_remap(&mut [], &mut [])
    }

    pub fn finish_remap(
        &mut self,
        cfi: &mut [(u32, nanorust_object::unwind::Cfi)],
        calls: &mut [(u32, u32, u32)],
    ) -> Result<(), EncodeError> {
        self.check_size()?;
        loop {
            self.relax(cfi, calls)?;
            if !self.pad_loops(cfi, calls) {
                break;
            }
            self.check_size()?;
        }
        for fixup in &self.fixups {
            let Some(target) = self.labels[fixup.label] else {
                return Err(EncodeError::UnboundLabel { label: fixup.label });
            };
            let distance = i64::from(target) - i64::from(fixup.offset);
            let word = match fixup.inst {
                Inst::B { .. } | Inst::Bl { .. } if (distance & 3) == 0 && (-0x0800_0000..=0x07ff_fffc).contains(&distance) => {
                    fixup.base_word | (((distance >> 2) as u32) & 0x03ff_ffff)
                }
                Inst::BCond { .. }
                | Inst::Cbz { .. }
                | Inst::Mem {
                    addr: Addr::Literal { .. },
                    ..
                } if (distance & 3) == 0 && (-0x0010_0000..=0x000f_fffc).contains(&distance) => {
                    fixup.base_word | ((((distance >> 2) as u32) & 0x0007_ffff) << 5)
                }
                Inst::Tbz { .. } if (distance & 3) == 0 && (-0x8000..=0x7ffc).contains(&distance) => {
                    fixup.base_word | ((((distance >> 2) as u32) & 0x0000_3fff) << 5)
                }
                _ => {
                    let patched =
                        with_offset(&fixup.inst, distance as i32).ok_or(EncodeError::BadOperands { what: "fixup instruction" })?;
                    encode(&patched)?
                }
            };
            let at = fixup.offset as usize;
            self.bytes[at..at + 4].copy_from_slice(&word.to_le_bytes());
        }
        self.fixups.clear();
        Ok(())
    }

    fn check_size(&self) -> Result<(), EncodeError> {
        if self.bytes.len() as u64 > u64::from(CODE_SIZE_MAX_BYTES) {
            return Err(EncodeError::CodeTooLarge {
                size_bytes: self.bytes.len() as u64,
            });
        }
        Ok(())
    }

    fn relax(&mut self, cfi: &mut [(u32, nanorust_object::unwind::Cfi)], calls: &mut [(u32, u32, u32)]) -> Result<(), EncodeError> {
        loop {
            self.relax_work.clear();
            for (idx, fixup) in self.fixups.iter().enumerate() {
                let Some(target) = self.labels[fixup.label] else {
                    return Err(EncodeError::UnboundLabel { label: fixup.label });
                };
                let distance = i64::from(target) - i64::from(fixup.offset);
                let inverted = match fixup.inst {
                    Inst::Tbz { nonzero, rt, bit, .. } if !(-32768..=32764).contains(&distance) => Some(Inst::Tbz {
                        nonzero: !nonzero,
                        rt,
                        bit,
                        offset: 8,
                    }),
                    Inst::Cbz { nonzero, size, rt, .. } if !(-(1 << 20)..=((1 << 20) - 4)).contains(&distance) => Some(Inst::Cbz {
                        nonzero: !nonzero,
                        size,
                        rt,
                        offset: 8,
                    }),
                    Inst::BCond { cond, .. } if !(-(1 << 20)..=((1 << 20) - 4)).contains(&distance) => Some(Inst::BCond {
                        cond: cond.invert(),
                        offset: 8,
                    }),
                    _ => None,
                };
                if let Some(inv) = inverted {
                    self.relax_work.push((idx, fixup.offset, inv));
                }
            }
            if self.relax_work.is_empty() {
                return Ok(());
            }
            self.relax_work.sort_unstable_by_key(|&(_, off, _)| off);
            self.relax_pos.clear();
            self.relax_pos.extend(self.relax_work.iter().map(|&(_, off, _)| off));
            let needed = self.bytes.len() + 4 * self.relax_work.len();
            self.relax_buf.clear();
            if self.relax_buf.capacity() < needed {
                self.relax_buf.reserve(needed - self.relax_buf.len());
            }
            let mut cursor = 0usize;
            let branch_placeholder = encode(&Inst::B { offset: 0 })?.to_le_bytes();
            for &(_, off, inv) in &self.relax_work {
                let at = off as usize;
                self.relax_buf.extend_from_slice(&self.bytes[cursor..at]);
                self.relax_buf.extend_from_slice(&encode(&inv)?.to_le_bytes());
                self.relax_buf.extend_from_slice(&branch_placeholder);
                cursor = at + 4;
            }
            self.relax_buf.extend_from_slice(&self.bytes[cursor..]);
            std::mem::swap(&mut self.bytes, &mut self.relax_buf);
            self.check_size()?;
            let positions = &self.relax_pos;
            let shift = |off: u32| -> u32 { off + 4 * positions.partition_point(|&pos| pos < off) as u32 };
            for off in self.labels.iter_mut().flatten() {
                *off = shift(*off);
            }
            for reloc in &mut self.relocs {
                reloc.offset = shift(reloc.offset);
            }
            for (off, _) in cfi.iter_mut() {
                *off = shift(*off);
            }
            for (start, end, _) in calls.iter_mut() {
                *start = shift(*start);
                *end = shift(*end);
            }
            for fixup in &mut self.fixups {
                fixup.offset = shift(fixup.offset);
            }
            for (_, end) in &mut self.loops {
                *end = shift(*end);
            }
            for &(idx, _, _) in &self.relax_work {
                self.fixups[idx].offset += 4;
                self.fixups[idx].base_word = 0x1400_0000;
                self.fixups[idx].inst = Inst::B { offset: 0 };
            }
        }
    }

    fn pad_loops(&mut self, cfi: &mut [(u32, nanorust_object::unwind::Cfi)], calls: &mut [(u32, u32, u32)]) -> bool {
        self.loop_ranges.clear();
        for &(header, end) in &self.loops {
            let Some(start) = self.labels[header] else {
                panic!("loop headers stay bound");
            };
            assert!(start < end);
            if end - start <= LOOP_ALIGN_BYTES {
                self.loop_ranges.push((start, end));
            }
        }
        if self.loop_ranges.is_empty() {
            return false;
        }
        self.loop_aligned = true;
        self.loop_ranges.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
        self.pad_work.clear();
        let mut covered = 0u32;
        let mut added = 0u32;
        for &(start, end) in &self.loop_ranges {
            if start < covered {
                continue;
            }
            covered = end;
            let column = (start + added) % LOOP_ALIGN_BYTES;
            if column + (end - start) > LOOP_ALIGN_BYTES {
                added += LOOP_ALIGN_BYTES - column;
                self.pad_work.push((start, added));
            }
        }
        if self.pad_work.is_empty() {
            return false;
        }
        let needed = self.bytes.len() + added as usize;
        self.relax_buf.clear();
        if self.relax_buf.capacity() < needed {
            self.relax_buf.reserve(needed - self.relax_buf.len());
        }
        let mut cursor = 0usize;
        let mut before = 0u32;
        for &(at, total) in &self.pad_work {
            let at = at as usize;
            assert!(at % 4 == 0 && at >= cursor);
            self.relax_buf.extend_from_slice(&self.bytes[cursor..at]);
            for _ in 0..(total - before) / 4 {
                self.relax_buf.extend_from_slice(&NOP_WORD.to_le_bytes());
            }
            before = total;
            cursor = at;
        }
        self.relax_buf.extend_from_slice(&self.bytes[cursor..]);
        std::mem::swap(&mut self.bytes, &mut self.relax_buf);
        assert!(self.bytes.len() == needed);
        let work = &self.pad_work;
        let added_before = |count: usize| if count == 0 { 0 } else { work[count - 1].1 };
        let from = |off: u32| off + added_before(work.partition_point(|&(pos, _)| pos <= off));
        let after = |off: u32| off + added_before(work.partition_point(|&(pos, _)| pos < off));
        for off in self.labels.iter_mut().flatten() {
            *off = from(*off);
        }
        for reloc in &mut self.relocs {
            reloc.offset = from(reloc.offset);
        }
        if !nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64LoopPadKeepsFixups) {
            for fixup in &mut self.fixups {
                fixup.offset = from(fixup.offset);
            }
        }
        for (off, _) in cfi.iter_mut() {
            *off = after(*off);
        }
        for (start, end, _) in calls.iter_mut() {
            *start = from(*start);
            *end = after(*end);
        }
        for (_, end) in &mut self.loops {
            *end = after(*end);
        }
        true
    }
}
