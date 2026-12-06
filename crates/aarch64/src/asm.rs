use crate::inst::{
    AddOp, Addr, Barrier, BarrierOption, BitfieldOp, CcmpOperand, CselOp, Extend, FpBinOp, FpMulAddOp, FpToIntOp, FpUnOp, IndexExtend,
    Inst, LogicImmOp, LogicOp, MemOp, MovOp, MulOp, Op1, Op2, PairClass, PairMode, PairOp, RmwOp, Shift, SysReg,
};
use crate::regs::{Fp, Reg, Size};

fn x(reg: Reg) -> String {
    reg.gpr_name(Size::X)
}

fn r(reg: Reg, size: Size) -> String {
    reg.gpr_name(size)
}

fn f(reg: Reg, ty: Fp) -> String {
    reg.vector_name(ty.prefix())
}

fn shift_name(shift: Shift) -> &'static str {
    match shift {
        Shift::Lsl => "lsl",
        Shift::Lsr => "lsr",
        Shift::Asr => "asr",
        Shift::Ror => "ror",
    }
}

fn extend_name(extend: Extend) -> &'static str {
    match extend {
        Extend::Uxtb => "uxtb",
        Extend::Uxth => "uxth",
        Extend::Uxtw => "uxtw",
        Extend::Uxtx => "uxtx",
        Extend::Sxtb => "sxtb",
        Extend::Sxth => "sxth",
        Extend::Sxtw => "sxtw",
        Extend::Sxtx => "sxtx",
    }
}

fn add_name(op: AddOp, flags: bool, carry: bool) -> String {
    let base = match (op, carry) {
        (AddOp::Add, false) => "add",
        (AddOp::Sub, false) => "sub",
        (AddOp::Add, true) => "adc",
        (AddOp::Sub, true) => "sbc",
    };
    if flags { format!("{base}s") } else { base.to_string() }
}

pub fn mem_name(op: MemOp) -> &'static str {
    match op {
        MemOp::Strb => "strb",
        MemOp::Strh => "strh",
        MemOp::Ldrb => "ldrb",
        MemOp::Ldrh => "ldrh",
        MemOp::LdrsbW | MemOp::LdrsbX => "ldrsb",
        MemOp::LdrshW | MemOp::LdrshX => "ldrsh",
        MemOp::Ldrsw => "ldrsw",
        MemOp::StrW | MemOp::StrX | MemOp::StrB | MemOp::StrH | MemOp::StrS | MemOp::StrD | MemOp::StrQ => "str",
        MemOp::LdrW | MemOp::LdrX | MemOp::LdrB | MemOp::LdrH | MemOp::LdrS | MemOp::LdrD | MemOp::LdrQ => "ldr",
    }
}

pub fn mem_rt_name(op: MemOp, rt: Reg) -> String {
    match op {
        MemOp::Strb | MemOp::Strh | MemOp::StrW | MemOp::Ldrb | MemOp::Ldrh | MemOp::LdrW | MemOp::LdrsbW | MemOp::LdrshW => r(rt, Size::W),
        MemOp::StrX | MemOp::LdrX | MemOp::LdrsbX | MemOp::LdrshX | MemOp::Ldrsw => r(rt, Size::X),
        MemOp::StrB | MemOp::LdrB => rt.vector_name('b'),
        MemOp::StrH | MemOp::LdrH => rt.vector_name('h'),
        MemOp::StrS | MemOp::LdrS => rt.vector_name('s'),
        MemOp::StrD | MemOp::LdrD => rt.vector_name('d'),
        MemOp::StrQ | MemOp::LdrQ => rt.vector_name('q'),
    }
}

fn sysreg_name(sysreg: SysReg) -> &'static str {
    match sysreg {
        SysReg::TpidrEl0 => "tpidr_el0",
        SysReg::Nzcv => "nzcv",
        SysReg::Fpcr => "fpcr",
        SysReg::Fpsr => "fpsr",
    }
}

fn barrier_name(option: BarrierOption) -> &'static str {
    match option {
        BarrierOption::Sy => "sy",
        BarrierOption::Ish => "ish",
        BarrierOption::Ishld => "ishld",
        BarrierOption::Ishst => "ishst",
    }
}

pub fn fmov_imm_value(imm8: u8) -> f64 {
    let sign = if imm8 & 0x80 != 0 { -1.0 } else { 1.0 };
    let b = (imm8 >> 6) & 1;
    let cd = i32::from((imm8 >> 4) & 3);
    let fraction = f64::from(imm8 & 0xf);
    let exponent = if b == 0 { 1 + cd } else { cd - 3 };
    sign * (1.0 + fraction / 16.0) * 2f64.powi(exponent)
}

fn pair_reg(class: PairClass, reg: Reg) -> String {
    match class {
        PairClass::W => r(reg, Size::W),
        PairClass::X => r(reg, Size::X),
        PairClass::S => reg.vector_name('s'),
        PairClass::D => reg.vector_name('d'),
        PairClass::Q => reg.vector_name('q'),
    }
}

fn ordering_suffix(acquire: bool, release: bool) -> &'static str {
    match (acquire, release) {
        (false, false) => "",
        (true, false) => "a",
        (false, true) => "l",
        (true, true) => "al",
    }
}

pub fn text(inst: &Inst) -> String {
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
            let shift = if shift12 { ", lsl #12" } else { "" };
            format!("{} {}, {}, #{imm12}{shift}", add_name(op, flags, false), r(rd, size), r(rn, size))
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
            format!(
                "{} {}, {}, {}, {} #{amount}",
                add_name(op, flags, false),
                r(rd, size),
                r(rn, size),
                r(rm, size),
                shift_name(shift)
            )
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
            let rm_size = if size == Size::X && matches!(extend, Extend::Uxtx | Extend::Sxtx) {
                Size::X
            } else {
                Size::W
            };
            format!(
                "{} {}, {}, {}, {} #{amount}",
                add_name(op, flags, false),
                r(rd, size),
                r(rn, size),
                r(rm, rm_size),
                extend_name(extend)
            )
        }
        Inst::AddCarry {
            op,
            flags,
            size,
            rd,
            rn,
            rm,
        } => {
            format!("{} {}, {}, {}", add_name(op, flags, true), r(rd, size), r(rn, size), r(rm, size))
        }
        Inst::Logical {
            op,
            size,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => {
            let name = match op {
                LogicOp::And => "and",
                LogicOp::Bic => "bic",
                LogicOp::Orr => "orr",
                LogicOp::Orn => "orn",
                LogicOp::Eor => "eor",
                LogicOp::Eon => "eon",
                LogicOp::Ands => "ands",
                LogicOp::Bics => "bics",
            };
            format!(
                "{name} {}, {}, {}, {} #{amount}",
                r(rd, size),
                r(rn, size),
                r(rm, size),
                shift_name(shift)
            )
        }
        Inst::LogicalImm { op, size, rd, rn, imm } => {
            let name = match op {
                LogicImmOp::And => "and",
                LogicImmOp::Orr => "orr",
                LogicImmOp::Eor => "eor",
                LogicImmOp::Ands => "ands",
            };
            format!("{name} {}, {}, #{imm:#x}", r(rd, size), r(rn, size))
        }
        Inst::MovWide {
            op,
            size,
            rd,
            imm16,
            shift,
        } => {
            let name = match op {
                MovOp::Movn => "movn",
                MovOp::Movz => "movz",
                MovOp::Movk => "movk",
            };
            format!("{name} {}, #{imm16}, lsl #{shift}", r(rd, size))
        }
        Inst::Bitfield {
            op,
            size,
            rd,
            rn,
            immr,
            imms,
        } => {
            let name = match op {
                BitfieldOp::Sbfm => "sbfm",
                BitfieldOp::Bfm => "bfm",
                BitfieldOp::Ubfm => "ubfm",
            };
            format!("{name} {}, {}, #{immr}, #{imms}", r(rd, size), r(rn, size))
        }
        Inst::Extr { size, rd, rn, rm, lsb } => format!("extr {}, {}, {}, #{lsb}", r(rd, size), r(rn, size), r(rm, size)),
        Inst::DataProc2 { op, size, rd, rn, rm } => {
            let name = match op {
                Op2::Udiv => "udiv",
                Op2::Sdiv => "sdiv",
                Op2::Lslv => "lslv",
                Op2::Lsrv => "lsrv",
                Op2::Asrv => "asrv",
                Op2::Rorv => "rorv",
            };
            format!("{name} {}, {}, {}", r(rd, size), r(rn, size), r(rm, size))
        }
        Inst::DataProc1 { op, size, rd, rn } => {
            let name = match op {
                Op1::Rbit => "rbit",
                Op1::Rev16 => "rev16",
                Op1::Rev32 => "rev32",
                Op1::Rev => "rev",
                Op1::Clz => "clz",
                Op1::Cls => "cls",
            };
            format!("{name} {}, {}", r(rd, size), r(rn, size))
        }
        Inst::MulAdd { op, size, rd, rn, rm, ra } => match op {
            MulOp::Madd | MulOp::Msub => {
                let name = if op == MulOp::Madd { "madd" } else { "msub" };
                format!("{name} {}, {}, {}, {}", r(rd, size), r(rn, size), r(rm, size), r(ra, size))
            }
            MulOp::Smulh | MulOp::Umulh => {
                let name = if op == MulOp::Smulh { "smulh" } else { "umulh" };
                format!("{name} {}, {}, {}", x(rd), x(rn), x(rm))
            }
            _ => {
                let name = match op {
                    MulOp::Smaddl => "smaddl",
                    MulOp::Smsubl => "smsubl",
                    MulOp::Umaddl => "umaddl",
                    _ => "umsubl",
                };
                format!("{name} {}, {}, {}, {}", x(rd), r(rn, Size::W), r(rm, Size::W), x(ra))
            }
        },
        Inst::CondSel {
            op,
            size,
            rd,
            rn,
            rm,
            cond,
        } => {
            let name = match op {
                CselOp::Csel => "csel",
                CselOp::Csinc => "csinc",
                CselOp::Csinv => "csinv",
                CselOp::Csneg => "csneg",
            };
            format!("{name} {}, {}, {}, {}", r(rd, size), r(rn, size), r(rm, size), cond.name())
        }
        Inst::CondCmp {
            negate,
            size,
            rn,
            operand,
            nzcv,
            cond,
        } => {
            let name = if negate { "ccmn" } else { "ccmp" };
            let operand = match operand {
                CcmpOperand::Reg(rm) => r(rm, size),
                CcmpOperand::Imm(imm) => format!("#{imm}"),
            };
            format!("{name} {}, {operand}, #{nzcv}, {}", r(rn, size), cond.name())
        }
        Inst::Adr { rd, offset } => format!("adr {}, #{offset}", x(rd)),
        Inst::Adrp { rd, pages } => format!("adrp {}, #{}", x(rd), i64::from(pages) * 4096),
        Inst::B { offset } => format!("b #{offset}"),
        Inst::Bl { offset } => format!("bl #{offset}"),
        Inst::BCond { cond, offset } => format!("b.{} #{offset}", cond.name()),
        Inst::Cbz { nonzero, size, rt, offset } => format!("{} {}, #{offset}", if nonzero { "cbnz" } else { "cbz" }, r(rt, size)),
        Inst::Tbz { nonzero, rt, bit, offset } => {
            let size = if bit < 32 { Size::W } else { Size::X };
            format!("{} {}, #{bit}, #{offset}", if nonzero { "tbnz" } else { "tbz" }, r(rt, size))
        }
        Inst::Br { rn } => format!("br {}", x(rn)),
        Inst::Blr { rn } => format!("blr {}", x(rn)),
        Inst::Ret { rn } => format!("ret {}", x(rn)),
        Inst::Mem { op, rt, addr } => {
            let name = mem_name(op);
            let rt = mem_rt_name(op, rt);
            match addr {
                Addr::Scaled { base, offset } => format!("{name} {rt}, [{}, #{offset}]", x(base)),
                Addr::Unscaled { base, offset } => format!("{} {rt}, [{}, #{offset}]", name.replacen('r', "ur", 1), x(base)),
                Addr::PreIndex { base, offset } => format!("{name} {rt}, [{}, #{offset}]!", x(base)),
                Addr::PostIndex { base, offset } => format!("{name} {rt}, [{}], #{offset}", x(base)),
                Addr::Register {
                    base,
                    index,
                    extend,
                    shift,
                } => {
                    let amount = op.info().access_bytes.trailing_zeros();
                    let (index_size, extend_text) = match extend {
                        IndexExtend::Lsl => (Size::X, "lsl"),
                        IndexExtend::Uxtw => (Size::W, "uxtw"),
                        IndexExtend::Sxtw => (Size::W, "sxtw"),
                        IndexExtend::Sxtx => (Size::X, "sxtx"),
                    };
                    let suffix = match (extend, shift) {
                        (_, true) => format!(", {extend_text} #{amount}"),
                        (IndexExtend::Lsl, false) => String::new(),
                        (_, false) => format!(", {extend_text}"),
                    };
                    format!("{name} {rt}, [{}, {}{suffix}]", x(base), r(index, index_size))
                }
                Addr::Literal { offset } => format!("{name} {rt}, #{offset}"),
            }
        }
        Inst::Pair {
            op,
            class,
            rt,
            rt2,
            base,
            offset,
            mode,
        } => {
            let name = match op {
                PairOp::Stp => "stp",
                PairOp::Ldp => "ldp",
                PairOp::Ldpsw => "ldpsw",
            };
            let (a, b) = (pair_reg(class, rt), pair_reg(class, rt2));
            match mode {
                PairMode::Offset => format!("{name} {a}, {b}, [{}, #{offset}]", x(base)),
                PairMode::PreIndex => format!("{name} {a}, {b}, [{}, #{offset}]!", x(base)),
                PairMode::PostIndex => format!("{name} {a}, {b}, [{}], #{offset}", x(base)),
            }
        }
        Inst::LoadExclusivePair { acquire, rt, rt2, rn } => {
            format!("ld{}xp {}, {}, [{}]", if acquire { "a" } else { "" }, x(rt), x(rt2), x(rn))
        }
        Inst::StoreExclusivePair { release, rs, rt, rt2, rn } => format!(
            "st{}xp {}, {}, {}, [{}]",
            if release { "l" } else { "" },
            r(rs, Size::W),
            x(rt),
            x(rt2),
            x(rn)
        ),
        Inst::LoadExclusive { acquire, size, rt, rn } => {
            format!(
                "ld{}xr{} {}, [{}]",
                if acquire { "a" } else { "" },
                size.suffix(),
                r(rt, size.reg_size()),
                x(rn)
            )
        }
        Inst::StoreExclusive { release, size, rs, rt, rn } => format!(
            "st{}xr{} {}, {}, [{}]",
            if release { "l" } else { "" },
            size.suffix(),
            r(rs, Size::W),
            r(rt, size.reg_size()),
            x(rn)
        ),
        Inst::LoadAcquire { size, rt, rn } => format!("ldar{} {}, [{}]", size.suffix(), r(rt, size.reg_size()), x(rn)),
        Inst::StoreRelease { size, rt, rn } => format!("stlr{} {}, [{}]", size.suffix(), r(rt, size.reg_size()), x(rn)),
        Inst::AtomicRmw {
            op,
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => {
            let base = match op {
                RmwOp::Add => "ldadd",
                RmwOp::Clr => "ldclr",
                RmwOp::Eor => "ldeor",
                RmwOp::Set => "ldset",
                RmwOp::Smax => "ldsmax",
                RmwOp::Smin => "ldsmin",
                RmwOp::Umax => "ldumax",
                RmwOp::Umin => "ldumin",
                RmwOp::Swp => "swp",
            };
            let width = size.reg_size();
            format!(
                "{base}{}{} {}, {}, [{}]",
                ordering_suffix(acquire, release),
                size.suffix(),
                r(rs, width),
                r(rt, width),
                x(rn)
            )
        }
        Inst::Cas {
            size,
            acquire,
            release,
            rs,
            rt,
            rn,
        } => {
            let width = size.reg_size();
            format!(
                "cas{}{} {}, {}, [{}]",
                ordering_suffix(acquire, release),
                size.suffix(),
                r(rs, width),
                r(rt, width),
                x(rn)
            )
        }
        Inst::Barrier { barrier } => match barrier {
            Barrier::Dmb(option) => format!("dmb {}", barrier_name(option)),
            Barrier::Dsb(option) => format!("dsb {}", barrier_name(option)),
            Barrier::Isb => "isb".to_string(),
        },
        Inst::Nop => "nop".to_string(),
        Inst::Brk { imm } => format!("brk #{imm}"),
        Inst::Udf { imm } => format!("udf #{imm}"),
        Inst::Svc { imm } => format!("svc #{imm}"),
        Inst::Mrs { rt, sysreg } => format!("mrs {}, {}", x(rt), sysreg_name(sysreg)),
        Inst::Msr { sysreg, rt } => format!("msr {}, {}", sysreg_name(sysreg), x(rt)),
        Inst::FpBinary { op, ty, rd, rn, rm } => {
            let name = match op {
                FpBinOp::Fmul => "fmul",
                FpBinOp::Fdiv => "fdiv",
                FpBinOp::Fadd => "fadd",
                FpBinOp::Fsub => "fsub",
                FpBinOp::Fmax => "fmax",
                FpBinOp::Fmin => "fmin",
                FpBinOp::Fmaxnm => "fmaxnm",
                FpBinOp::Fminnm => "fminnm",
                FpBinOp::Fnmul => "fnmul",
            };
            format!("{name} {}, {}, {}", f(rd, ty), f(rn, ty), f(rm, ty))
        }
        Inst::FpUnary { op, ty, rd, rn } => {
            let name = match op {
                FpUnOp::Fmov => "fmov",
                FpUnOp::Fabs => "fabs",
                FpUnOp::Fneg => "fneg",
                FpUnOp::Fsqrt => "fsqrt",
                FpUnOp::Frintn => "frintn",
                FpUnOp::Frintp => "frintp",
                FpUnOp::Frintm => "frintm",
                FpUnOp::Frintz => "frintz",
                FpUnOp::Frinta => "frinta",
                FpUnOp::Frintx => "frintx",
                FpUnOp::Frinti => "frinti",
            };
            format!("{name} {}, {}", f(rd, ty), f(rn, ty))
        }
        Inst::FpConvert { from, to, rd, rn } => format!("fcvt {}, {}", f(rd, to), f(rn, from)),
        Inst::FpCompare { ty, rn, rm, signaling } => {
            let name = if signaling { "fcmpe" } else { "fcmp" };
            match rm {
                Some(rm) => format!("{name} {}, {}", f(rn, ty), f(rm, ty)),
                None => format!("{name} {}, #0.0", f(rn, ty)),
            }
        }
        Inst::FpCondSel { ty, rd, rn, rm, cond } => format!("fcsel {}, {}, {}, {}", f(rd, ty), f(rn, ty), f(rm, ty), cond.name()),
        Inst::FpMulAdd { op, ty, rd, rn, rm, ra } => {
            let name = match op {
                FpMulAddOp::Fmadd => "fmadd",
                FpMulAddOp::Fmsub => "fmsub",
                FpMulAddOp::Fnmadd => "fnmadd",
                FpMulAddOp::Fnmsub => "fnmsub",
            };
            format!("{name} {}, {}, {}, {}", f(rd, ty), f(rn, ty), f(rm, ty), f(ra, ty))
        }
        Inst::FpToInt { op, ty, size, rd, rn } => {
            let name = match op {
                FpToIntOp::Fcvtns => "fcvtns",
                FpToIntOp::Fcvtnu => "fcvtnu",
                FpToIntOp::Fcvtps => "fcvtps",
                FpToIntOp::Fcvtpu => "fcvtpu",
                FpToIntOp::Fcvtms => "fcvtms",
                FpToIntOp::Fcvtmu => "fcvtmu",
                FpToIntOp::Fcvtzs => "fcvtzs",
                FpToIntOp::Fcvtzu => "fcvtzu",
                FpToIntOp::Fcvtas => "fcvtas",
                FpToIntOp::Fcvtau => "fcvtau",
            };
            format!("{name} {}, {}", r(rd, size), f(rn, ty))
        }
        Inst::IntToFp { signed, size, ty, rd, rn } => format!("{} {}, {}", if signed { "scvtf" } else { "ucvtf" }, f(rd, ty), r(rn, size)),
        Inst::FmovToGpr { ty, size, rd, rn } => format!("fmov {}, {}", r(rd, size), f(rn, ty)),
        Inst::FmovFromGpr { ty, size, rd, rn } => format!("fmov {}, {}", f(rd, ty), r(rn, size)),
        Inst::FmovImm { ty, rd, imm8 } => format!("fmov {}, #{:?}", f(rd, ty), fmov_imm_value(imm8)),
        Inst::VecMov { rd, rn } => format!(
            "orr {}.16b, {}.16b, {}.16b",
            rd.vector_name('v'),
            rn.vector_name('v'),
            rn.vector_name('v')
        ),
        Inst::Cnt8 { rd, rn } => format!("cnt {}.8b, {}.8b", rd.vector_name('v'), rn.vector_name('v')),
        Inst::Uaddlv8 { rd, rn } => format!("uaddlv {}, {}.8b", rd.vector_name('h'), rn.vector_name('v')),
        Inst::Neon(neon) => neon.text(),
    }
}
