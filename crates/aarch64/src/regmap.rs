use crate::inst::{Addr, CcmpOperand, Inst};
use crate::regs::Reg;

#[inline(always)]
fn g<F: FnMut(Reg) -> Reg>(f: &mut F, reg: Reg) -> Reg {
    if reg.is_zr() || reg.is_sp() { reg } else { f(reg) }
}

#[inline(always)]
fn addr<F: FnMut(Reg) -> Reg>(f: &mut F, addr: Addr) -> Addr {
    match addr {
        Addr::Scaled { base, offset } => Addr::Scaled { base: g(f, base), offset },
        Addr::Unscaled { base, offset } => Addr::Unscaled { base: g(f, base), offset },
        Addr::PreIndex { base, offset } => Addr::PreIndex { base: g(f, base), offset },
        Addr::PostIndex { base, offset } => Addr::PostIndex { base: g(f, base), offset },
        Addr::Register {
            base,
            index,
            extend,
            shift,
        } => Addr::Register {
            base: g(f, base),
            index: g(f, index),
            extend,
            shift,
        },
        Addr::Literal { offset } => Addr::Literal { offset },
    }
}

#[inline(always)]
pub fn map_regs<F: FnMut(Reg) -> Reg>(inst: &Inst, f: &mut F) -> Inst {
    match *inst {
        Inst::AddImm {
            op,
            flags,
            size,
            rd,
            rn,
            imm12,
            shift12,
        } => Inst::AddImm {
            op,
            flags,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            imm12,
            shift12,
        },
        Inst::AddShifted {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => Inst::AddShifted {
            op,
            flags,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            shift,
            amount,
        },
        Inst::AddExtended {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
            extend,
            amount,
        } => Inst::AddExtended {
            op,
            flags,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            extend,
            amount,
        },
        Inst::AddCarry {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
        } => Inst::AddCarry {
            op,
            flags,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
        },
        Inst::Logical {
            op,
            size,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => Inst::Logical {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            shift,
            amount,
        },
        Inst::LogicalImm { op, size, rd, rn, imm } => Inst::LogicalImm {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            imm,
        },
        Inst::MovWide {
            op,
            size,
            rd,
            imm16,
            shift,
        } => Inst::MovWide {
            op,
            size,
            rd: g(f, rd),
            imm16,
            shift,
        },
        Inst::Bitfield {
            op,
            size,
            rd,
            rn,
            immr,
            imms,
        } => Inst::Bitfield {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            immr,
            imms,
        },
        Inst::Extr { size, rd, rn, rm, lsb } => Inst::Extr {
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            lsb,
        },
        Inst::DataProc2 { op, size, rd, rn, rm } => Inst::DataProc2 {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
        },
        Inst::DataProc1 { op, size, rd, rn } => Inst::DataProc1 {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::MulAdd { op, size, rd, rn, rm, ra } => Inst::MulAdd {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            ra: g(f, ra),
        },
        Inst::CondSel {
            op,
            size,
            rd,
            rn,
            rm,
            cond,
        } => Inst::CondSel {
            op,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            cond,
        },
        Inst::CondCmp {
            negate,
            size,
            rn,
            operand,
            nzcv,
            cond,
        } => {
            let rn = g(f, rn);
            let operand = match operand {
                CcmpOperand::Reg(rm) => CcmpOperand::Reg(g(f, rm)),
                other => other,
            };
            Inst::CondCmp {
                negate,
                size,
                rn,
                operand,
                nzcv,
                cond,
            }
        }
        Inst::Adr { rd, offset } => Inst::Adr { rd: g(f, rd), offset },
        Inst::Adrp { rd, pages } => Inst::Adrp { rd: g(f, rd), pages },
        Inst::Cbz { nonzero, size, rt, offset } => Inst::Cbz {
            nonzero,
            size,
            rt: g(f, rt),
            offset,
        },
        Inst::Tbz { nonzero, rt, bit, offset } => Inst::Tbz {
            nonzero,
            rt: g(f, rt),
            bit,
            offset,
        },
        Inst::Br { rn } => Inst::Br { rn: g(f, rn) },
        Inst::Blr { rn } => Inst::Blr { rn: g(f, rn) },
        Inst::Ret { rn } => Inst::Ret { rn: g(f, rn) },
        Inst::Mem { op, rt, addr: a } => {
            let rt = g(f, rt);
            Inst::Mem { op, rt, addr: addr(f, a) }
        }
        Inst::Pair {
            op,
            class,
            rt,
            rt2,
            base,
            offset,
            mode,
        } => Inst::Pair {
            op,
            class,
            rt: g(f, rt),
            rt2: g(f, rt2),
            base: g(f, base),
            offset,
            mode,
        },
        Inst::LoadExclusivePair { acquire, rt, rt2, rn } => Inst::LoadExclusivePair {
            acquire,
            rt: g(f, rt),
            rt2: g(f, rt2),
            rn: g(f, rn),
        },
        Inst::StoreExclusivePair { release, rs, rt, rt2, rn } => Inst::StoreExclusivePair {
            release,
            rs: g(f, rs),
            rt: g(f, rt),
            rt2: g(f, rt2),
            rn: g(f, rn),
        },
        Inst::LoadExclusive { acquire, size, rt, rn } => Inst::LoadExclusive {
            acquire,
            size,
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::StoreExclusive { release, size, rs, rt, rn } => Inst::StoreExclusive {
            release,
            size,
            rs: g(f, rs),
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::LoadAcquire { size, rt, rn } => Inst::LoadAcquire {
            size,
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::StoreRelease { size, rt, rn } => Inst::StoreRelease {
            size,
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::AtomicRmw {
            op,
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => Inst::AtomicRmw {
            op,
            size,
            acquire,
            release,
            rs: g(f, rs),
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::Cas {
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => Inst::Cas {
            size,
            acquire,
            release,
            rs: g(f, rs),
            rt: g(f, rt),
            rn: g(f, rn),
        },
        Inst::Mrs { rt, sysreg } => Inst::Mrs { rt: g(f, rt), sysreg },
        Inst::Msr { sysreg, rt } => Inst::Msr { sysreg, rt: g(f, rt) },
        Inst::FpBinary { op, ty, rd, rn, rm } => Inst::FpBinary {
            op,
            ty,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
        },
        Inst::FpUnary { op, ty, rd, rn } => Inst::FpUnary {
            op,
            ty,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::FpConvert { from, to, rd, rn } => Inst::FpConvert {
            from,
            to,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::FpCompare { ty, rn, rm, signaling } => {
            let rn = g(f, rn);
            Inst::FpCompare {
                ty,
                rn,
                rm: rm.map(|rm| g(f, rm)),
                signaling,
            }
        }
        Inst::FpCondSel { ty, rd, rn, rm, cond } => Inst::FpCondSel {
            ty,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            cond,
        },
        Inst::FpMulAdd { op, ty, rd, rn, rm, ra } => Inst::FpMulAdd {
            op,
            ty,
            rd: g(f, rd),
            rn: g(f, rn),
            rm: g(f, rm),
            ra: g(f, ra),
        },
        Inst::FpToInt { op, ty, size, rd, rn } => Inst::FpToInt {
            op,
            ty,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::IntToFp { signed, size, ty, rd, rn } => Inst::IntToFp {
            signed,
            size,
            ty,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::FmovToGpr { ty, size, rd, rn } => Inst::FmovToGpr {
            ty,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::FmovFromGpr { ty, size, rd, rn } => Inst::FmovFromGpr {
            ty,
            size,
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::FmovImm { ty, rd, imm8 } => Inst::FmovImm { ty, rd: g(f, rd), imm8 },
        Inst::VecMov { rd, rn } => Inst::VecMov {
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::Cnt8 { rd, rn } => Inst::Cnt8 {
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::Uaddlv8 { rd, rn } => Inst::Uaddlv8 {
            rd: g(f, rd),
            rn: g(f, rn),
        },
        Inst::Neon(neon) => Inst::Neon(neon.map_regs(f)),
        Inst::B { .. }
        | Inst::Bl { .. }
        | Inst::BCond { .. }
        | Inst::Barrier { .. }
        | Inst::Nop
        | Inst::Brk { .. }
        | Inst::Udf { .. }
        | Inst::Svc { .. } => *inst,
    }
}
