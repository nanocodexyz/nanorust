use crate::inst::{AluOp, BitCountOp, BitImmOp, DoubleShiftOp, ExtendFrom, Inst, LogicOp, Mem, ShiftOp, SseOp, UnaryOp};
use crate::regs::{Gpr, Precision, Width};
use std::fmt::{self, Write};

pub struct MemText<'a> {
    pub mem: &'a Mem,
    pub size: Option<&'static str>,
}

impl fmt::Display for MemText<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(size) = self.size {
            write!(f, "{size} ")?;
        }
        match *self.mem {
            Mem::Base { base, index, disp } => {
                write!(f, "[{}", base.name(Width::W64))?;
                if let Some((index, scale)) = index {
                    if scale.factor() == 1 {
                        write!(f, " + {}", index.name(Width::W64))?;
                    } else {
                        write!(f, " + {}*{}", scale.factor(), index.name(Width::W64))?;
                    }
                }
                write_disp(f, disp as i64)?;
                write!(f, "]")
            }
            Mem::Symbol { .. } => write!(f, "[rip]"),
            Mem::Label { .. } => write!(f, "[rip + label]"),
        }
    }
}

fn write_disp(f: &mut fmt::Formatter<'_>, disp: i64) -> fmt::Result {
    if disp > 0 {
        write!(f, " + {disp}")
    } else if disp < 0 {
        write!(f, " - {}", -disp)
    } else {
        Ok(())
    }
}

fn mem(mem: &Mem, width: Width) -> MemText<'_> {
    MemText {
        mem,
        size: Some(width.pointer_name()),
    }
}

fn vector(mem: &Mem) -> MemText<'_> {
    MemText {
        mem,
        size: Some("xmmword ptr"),
    }
}

pub fn imm_text(width: Width, imm: i64) -> i64 {
    match width {
        Width::W8 => imm as i8 as i64,
        Width::W16 => imm as u16 as i64,
        Width::W32 => imm as u32 as i64,
        Width::W64 => imm,
    }
}

fn imm_or_short(width: Width, imm: i32) -> i64 {
    if (-128..=127).contains(&imm) {
        imm as i64
    } else {
        imm_text(width, imm as i64)
    }
}

pub fn alu_name(op: AluOp) -> &'static str {
    const NAMES: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
    NAMES[op as usize]
}

pub fn shift_name(op: ShiftOp) -> &'static str {
    match op {
        ShiftOp::Rol => "rol",
        ShiftOp::Ror => "ror",
        ShiftOp::Shl => "shl",
        ShiftOp::Shr => "shr",
        ShiftOp::Sar => "sar",
    }
}

pub fn unary_name(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Not => "not",
        UnaryOp::Neg => "neg",
        UnaryOp::Mul => "mul",
        UnaryOp::Imul => "imul",
        UnaryOp::Div => "div",
        UnaryOp::Idiv => "idiv",
    }
}

fn sse_name(op: SseOp, precision: Precision) -> String {
    let stem = match op {
        SseOp::Add => "add",
        SseOp::Sub => "sub",
        SseOp::Mul => "mul",
        SseOp::Div => "div",
        SseOp::Min => "min",
        SseOp::Max => "max",
        SseOp::Sqrt => "sqrt",
    };
    format!("{stem}{}", scalar_suffix(precision))
}

fn scalar_suffix(precision: Precision) -> &'static str {
    match precision {
        Precision::F32 => "ss",
        Precision::F64 => "sd",
    }
}

fn packed_suffix(precision: Precision) -> &'static str {
    match precision {
        Precision::F32 => "ps",
        Precision::F64 => "pd",
    }
}

fn extend_name(from: ExtendFrom, signed: bool) -> &'static str {
    match (from, signed) {
        (ExtendFrom::W32, true) => "movsxd",
        (_, true) => "movsx",
        (_, false) => "movzx",
    }
}

fn movd_name(width: Width) -> &'static str {
    if width == Width::W64 { "movq" } else { "movd" }
}

fn gpr(register: Gpr, width: Width) -> &'static str {
    register.name(width)
}

impl fmt::Display for Inst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Inst::AluRR { op, width, dst, src } => write!(f, "{} {}, {}", alu_name(op), gpr(dst, width), gpr(src, width)),
            Inst::AluRI { op, width, dst, imm } => {
                write!(f, "{} {}, {}", alu_name(op), gpr(dst, width), imm_or_short(width, imm))
            }
            Inst::AluRM { op, width, dst, src } => write!(f, "{} {}, {}", alu_name(op), gpr(dst, width), mem(&src, width)),
            Inst::AluMR { op, width, dst, src } => write!(f, "{} {}, {}", alu_name(op), mem(&dst, width), gpr(src, width)),
            Inst::LockAluMR { op, width, dst, src } => write!(f, "lock {} {}, {}", alu_name(op), mem(&dst, width), gpr(src, width)),
            Inst::AluMI { op, width, dst, imm } => {
                write!(f, "{} {}, {}", alu_name(op), mem(&dst, width), imm_or_short(width, imm))
            }
            Inst::TestRR { width, dst, src } => write!(f, "test {}, {}", gpr(dst, width), gpr(src, width)),
            Inst::TestRI { width, dst, imm } => write!(f, "test {}, {}", gpr(dst, width), imm_text(width, imm as i64)),
            Inst::TestMI { width, dst, imm } => write!(f, "test {}, {}", mem(&dst, width), imm_text(width, imm as i64)),
            Inst::TestMR { width, dst, src } => write!(f, "test {}, {}", mem(&dst, width), gpr(src, width)),
            Inst::BtRI { width, dst, bit } => write!(f, "bt {}, {}", gpr(dst, width), bit),
            Inst::BtRR { width, dst, bit } => write!(f, "bt {}, {}", gpr(dst, width), gpr(bit, width)),
            Inst::BitRI { op, width, dst, bit } => {
                let name = match op {
                    BitImmOp::Bts => "bts",
                    BitImmOp::Btr => "btr",
                    BitImmOp::Btc => "btc",
                };
                write!(f, "{} {}, {}", name, gpr(dst, width), bit)
            }
            Inst::MovRR { width, dst, src } => write!(f, "mov {}, {}", gpr(dst, width), gpr(src, width)),
            Inst::MovRI { width, dst, imm } => match width {
                Width::W64 if (0..=u32::MAX as i64).contains(&imm) => write!(f, "mov {}, {}", gpr(dst, Width::W32), imm),
                Width::W64 if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) => write!(f, "mov {}, {}", gpr(dst, width), imm),
                Width::W64 => write!(f, "movabs {}, {}", gpr(dst, width), imm),
                Width::W32 => write!(f, "mov {}, {}", gpr(dst, width), imm as u32),
                _ => write!(f, "mov {}, {}", gpr(dst, width), imm_text(width, imm)),
            },

            Inst::Load { width, dst, src } => write!(f, "mov {}, {}", gpr(dst, width), mem(&src, width)),
            Inst::Store { width, dst, src } => write!(f, "mov {}, {}", mem(&dst, width), gpr(src, width)),
            Inst::StoreI { width, dst, imm } => write!(f, "mov {}, {}", mem(&dst, width), imm_text(width, imm as i64)),
            Inst::MovzxRR { from, to, dst, src } => write!(f, "{} {}, {}", extend_name(from, false), gpr(dst, to), gpr(src, from.width())),
            Inst::MovzxRM { from, to, dst, src } => write!(f, "{} {}, {}", extend_name(from, false), gpr(dst, to), mem(&src, from.width())),
            Inst::MovsxRR { from, to, dst, src } => write!(f, "{} {}, {}", extend_name(from, true), gpr(dst, to), gpr(src, from.width())),
            Inst::MovsxRM { from, to, dst, src } => write!(f, "{} {}, {}", extend_name(from, true), gpr(dst, to), mem(&src, from.width())),
            Inst::Lea { width, dst, src } => write!(f, "lea {}, {}", gpr(dst, width), MemText { mem: &src, size: None }),
            Inst::ShiftRI { op, width, dst, amount } => {
                if amount == 1 {
                    write!(f, "{} {}", shift_name(op), gpr(dst, width))
                } else {
                    write!(f, "{} {}, {}", shift_name(op), gpr(dst, width), amount)
                }
            }
            Inst::ShiftRCl { op, width, dst } => write!(f, "{} {}, cl", shift_name(op), gpr(dst, width)),
            Inst::DoubleShiftRI {
                op,
                width,
                dst,
                src,
                amount,
            } => write!(f, "{} {}, {}, {}", double_name(op), gpr(dst, width), gpr(src, width), amount),
            Inst::DoubleShiftRCl { op, width, dst, src } => write!(f, "{} {}, {}, cl", double_name(op), gpr(dst, width), gpr(src, width)),
            Inst::Unary { op, width, dst } => write!(f, "{} {}", unary_name(op), gpr(dst, width)),
            Inst::Inc { width, dst } => write!(f, "inc {}", gpr(dst, width)),
            Inst::Dec { width, dst } => write!(f, "dec {}", gpr(dst, width)),
            Inst::IncM { width, dst } => write!(f, "inc {}", mem(&dst, width)),
            Inst::DecM { width, dst } => write!(f, "dec {}", mem(&dst, width)),
            Inst::PrefetchT0 { src } => write!(f, "prefetcht0 {}", mem(&src, Width::W8)),
            Inst::ImulRR { width, dst, src } => write!(f, "imul {}, {}", gpr(dst, width), gpr(src, width)),
            Inst::ImulRM { width, dst, src } => write!(f, "imul {}, {}", gpr(dst, width), mem(&src, width)),
            Inst::ImulRRI { width, dst, src, imm } => {
                write!(f, "imul {}, {}, {}", gpr(dst, width), gpr(src, width), imm_or_short(width, imm))
            }
            Inst::ImulRMI { width, dst, src, imm } => {
                write!(f, "imul {}, {}, {}", gpr(dst, width), mem(&src, width), imm_or_short(width, imm))
            }
            _ => fmt_rest(self, f),
        }
    }
}

fn double_name(op: DoubleShiftOp) -> &'static str {
    match op {
        DoubleShiftOp::Shld => "shld",
        DoubleShiftOp::Shrd => "shrd",
    }
}

fn bit_count_name(op: BitCountOp) -> &'static str {
    match op {
        BitCountOp::Bsf => "bsf",
        BitCountOp::Bsr => "bsr",
        BitCountOp::Tzcnt => "tzcnt",
        BitCountOp::Lzcnt => "lzcnt",
        BitCountOp::Popcnt => "popcnt",
    }
}

fn logic_name(op: LogicOp) -> &'static str {
    match op {
        LogicOp::And => "and",
        LogicOp::Andn => "andn",
        LogicOp::Or => "or",
        LogicOp::Xor => "xor",
    }
}

fn fmt_rest(inst: &Inst, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *inst {
        Inst::SignExtendAccumulator { width } => f.write_str(match width {
            Width::W8 => "cbw",
            Width::W16 => "cwd",
            Width::W32 => "cdq",
            Width::W64 => "cqo",
        }),
        Inst::Setcc { cond, dst } => write!(f, "set{} {}", cond.suffix(), gpr(dst, Width::W8)),
        Inst::CmovRR { cond, width, dst, src } => write!(f, "cmov{} {}, {}", cond.suffix(), gpr(dst, width), gpr(src, width)),
        Inst::CmovRM { cond, width, dst, src } => write!(f, "cmov{} {}, {}", cond.suffix(), gpr(dst, width), mem(&src, width)),
        Inst::BitCount { op, width, dst, src } => write!(f, "{} {}, {}", bit_count_name(op), gpr(dst, width), gpr(src, width)),
        Inst::AndnRR { width, dst, src1, src2 } => write!(f, "andn {}, {}, {}", gpr(dst, width), gpr(src1, width), gpr(src2, width)),
        Inst::AndnRM { width, dst, src1, src2 } => write!(f, "andn {}, {}, {}", gpr(dst, width), gpr(src1, width), mem(&src2, width)),
        Inst::RorxRI { width, dst, src, amount } => write!(f, "rorx {}, {}, {amount}", gpr(dst, width), gpr(src, width)),
        Inst::RorxMI { width, dst, src, amount } => write!(f, "rorx {}, {}, {amount}", gpr(dst, width), mem(&src, width)),
        Inst::MulxRR {
            width,
            dst_hi,
            dst_lo,
            src,
        } => write!(f, "mulx {}, {}, {}", gpr(dst_hi, width), gpr(dst_lo, width), gpr(src, width)),
        Inst::MulxRM {
            width,
            dst_hi,
            dst_lo,
            src,
        } => write!(f, "mulx {}, {}, {}", gpr(dst_hi, width), gpr(dst_lo, width), mem(&src, width)),
        Inst::AdcxRR { width, dst, src } => write!(f, "adcx {}, {}", gpr(dst, width), gpr(src, width)),
        Inst::AdcxRM { width, dst, src } => write!(f, "adcx {}, {}", gpr(dst, width), mem(&src, width)),
        Inst::AdoxRR { width, dst, src } => write!(f, "adox {}, {}", gpr(dst, width), gpr(src, width)),
        Inst::AdoxRM { width, dst, src } => write!(f, "adox {}, {}", gpr(dst, width), mem(&src, width)),
        Inst::Bswap { width, dst } => write!(f, "bswap {}", gpr(dst, width)),
        Inst::Push { src } => write!(f, "push {}", gpr(src, Width::W64)),
        Inst::Pop { dst } => write!(f, "pop {}", gpr(dst, Width::W64)),
        Inst::PushM { src } => write!(f, "push {}", mem(&src, Width::W64)),
        Inst::PopM { dst } => write!(f, "pop {}", mem(&dst, Width::W64)),
        Inst::XchgRR { width, dst, src } => write!(f, "xchg {}, {}", gpr(dst, width), gpr(src, width)),
        Inst::XchgMR { width, dst, src } => write!(f, "xchg {}, {}", mem(&dst, width), gpr(src, width)),
        Inst::LockXadd { width, dst, src } => write!(f, "lock xadd {}, {}", mem(&dst, width), gpr(src, width)),
        Inst::LockCmpxchg { width, dst, src } => write!(f, "lock cmpxchg {}, {}", mem(&dst, width), gpr(src, width)),
        Inst::Mfence => f.write_str("mfence"),
        Inst::Jmp { target } => write!(f, "jmp L{}", target.0),
        Inst::JmpSym { .. } => f.write_str("jmp 0"),
        Inst::Jcc { cond, target } => write!(f, "j{} L{}", cond.suffix(), target.0),
        Inst::JmpR { target } => write!(f, "jmp {}", gpr(target, Width::W64)),
        Inst::JmpM { target } => write!(f, "jmp {}", mem(&target, Width::W64)),
        Inst::Call { .. } => f.write_str("call 0"),
        Inst::CallR { target } => write!(f, "call {}", gpr(target, Width::W64)),
        Inst::CallM { target } => write!(f, "call {}", mem(&target, Width::W64)),
        Inst::Ret => f.write_str("ret"),
        Inst::Ud2 => f.write_str("ud2"),
        Inst::Int3 => f.write_str("int3"),
        Inst::Nop => f.write_str("nop"),
        Inst::RepMovsb => f.write_str("rep movsb byte ptr es:[rdi], byte ptr [rsi]"),
        Inst::RepStosb => f.write_str("rep stosb byte ptr es:[rdi], al"),
        Inst::Std => f.write_str("std"),
        Inst::Packed { op, dst, src } => {
            if op.implicit_xmm0() {
                write!(f, "{} {dst}, {src}, xmm0", op.name())
            } else {
                write!(f, "{} {dst}, {src}", op.name())
            }
        }
        Inst::PackedRM { op, dst, src } => {
            if op.implicit_xmm0() {
                write!(f, "{} {dst}, {}, xmm0", op.name(), vector(&src))
            } else {
                write!(f, "{} {dst}, {}", op.name(), vector(&src))
            }
        }
        Inst::PackedImm { op, dst, src, imm } => match op {
            crate::packed::PackedImmOp::Cmpps | crate::packed::PackedImmOp::Cmppd if imm < 8 => {
                const NAMES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];
                let suffix = if op == crate::packed::PackedImmOp::Cmpps { "ps" } else { "pd" };
                write!(f, "cmp{}{suffix} {dst}, {src}", NAMES[imm as usize])
            }
            _ => write!(f, "{} {dst}, {src}, {imm}", op.name()),
        },
        Inst::PackedImmRM { op, dst, src, imm } => match op {
            crate::packed::PackedImmOp::Cmpps | crate::packed::PackedImmOp::Cmppd if imm < 8 => {
                const NAMES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];
                let suffix = if op == crate::packed::PackedImmOp::Cmpps { "ps" } else { "pd" };
                write!(f, "cmp{}{suffix} {dst}, {}", NAMES[imm as usize], vector(&src))
            }
            _ => write!(f, "{} {dst}, {}, {imm}", op.name(), vector(&src)),
        },
        Inst::PackedShiftImm { op, dst, imm } => write!(f, "{} {dst}, {imm}", op.name()),
        Inst::Pextrw { dst, src, imm } => write!(f, "pextrw {}, {src}, {imm}", gpr(dst, Width::W32)),
        Inst::Pinsrw { dst, src, imm } => write!(f, "pinsrw {dst}, {}, {imm}", gpr(src, Width::W32)),
        Inst::Pextr { width, dst, src, imm } => {
            let (name, rw) = match width {
                Width::W8 => ("pextrb", Width::W32),
                Width::W16 => ("pextrw", Width::W32),
                Width::W32 => ("pextrd", Width::W32),
                Width::W64 => ("pextrq", Width::W64),
            };
            write!(f, "{name} {}, {src}, {imm}", gpr(dst, rw))
        }
        Inst::Pinsr { width, dst, src, imm } => {
            let (name, rw) = match width {
                Width::W8 => ("pinsrb", Width::W32),
                Width::W16 => ("pinsrw", Width::W32),
                Width::W32 => ("pinsrd", Width::W32),
                Width::W64 => ("pinsrq", Width::W64),
            };
            write!(f, "{name} {dst}, {}, {imm}", gpr(src, rw))
        }
        Inst::Movmsk { op, dst, src } => write!(f, "{} {}, {src}", op.name(), gpr(dst, Width::W32)),
        Inst::Crc32 { width, dst, src } => {
            let dst_width = if width == Width::W64 { Width::W64 } else { Width::W32 };
            write!(f, "crc32 {}, {}", gpr(dst, dst_width), gpr(src, width))
        }
        Inst::LockCmpxchg16b { dst } => write!(f, "lock cmpxchg16b {}", vector(&dst)),
        Inst::TlsGd { .. } => f.write_str("data16 lea rdi, [rip]; data16 data16 rex64 call 0"),
        Inst::Cld => f.write_str("cld"),
        _ => fmt_sse(inst, f),
    }
}

fn fmt_sse(inst: &Inst, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *inst {
        Inst::SseRR { op, precision, dst, src } => write!(f, "{} {dst}, {src}", sse_name(op, precision)),
        Inst::RoundFloat { precision, dst, src, mode } => write!(f, "round{} {dst}, {src}, {mode}", scalar_suffix(precision)),
        Inst::RoundPacked { precision, dst, src, mode } => write!(f, "round{} {dst}, {src}, {mode}", packed_suffix(precision)),
        Inst::CvtFloatToIntRound {
            width,
            precision,
            dst,
            src,
        } => write!(f, "cvt{}2si {}, {src}", scalar_suffix(precision), gpr(dst, width)),
        Inst::CvtPackedFloatToInt {
            precision,
            truncate,
            dst,
            src,
        } => {
            let prefix = if truncate { "cvtt" } else { "cvt" };
            write!(f, "{prefix}{}2dq {dst}, {src}", packed_suffix(precision))
        }
        Inst::VexVarShift { op, wide, dst, src, count } => {
            let name = match op {
                crate::inst::VexVarShiftOp::SllD => "vpsllvd",
                crate::inst::VexVarShiftOp::SrlD => "vpsrlvd",
                crate::inst::VexVarShiftOp::SraD => "vpsravd",
                crate::inst::VexVarShiftOp::SllQ => "vpsllvq",
                crate::inst::VexVarShiftOp::SrlQ => "vpsrlvq",
            };
            if wide {
                write!(f, "{name} ymm{}, ymm{}, ymm{}", dst.number(), src.number(), count.number())
            } else {
                write!(f, "{name} {dst}, {src}, {count}")
            }
        }
        Inst::VexFma {
            kind,
            wide,
            precision,
            scalar,
            dst,
            src1,
            src2,
        } => {
            let base = match kind {
                crate::inst::VexFmaKind::Fmadd213 => "vfmadd213",
                crate::inst::VexFmaKind::Fmsub213 => "vfmsub213",
                crate::inst::VexFmaKind::Fnmadd213 => "vfnmadd213",
                crate::inst::VexFmaKind::Fnmsub213 => "vfnmsub213",
                crate::inst::VexFmaKind::Fmadd231 => "vfmadd231",
                crate::inst::VexFmaKind::Fmsub231 => "vfmsub231",
                crate::inst::VexFmaKind::Fnmadd231 => "vfnmadd231",
                crate::inst::VexFmaKind::Fnmsub231 => "vfnmsub231",
            };
            let suffix = match (scalar, precision) {
                (true, Precision::F32) => "ss",
                (true, Precision::F64) => "sd",
                (false, Precision::F32) => "ps",
                (false, Precision::F64) => "pd",
            };
            if wide && !scalar {
                write!(f, "{base}{suffix} ymm{}, ymm{}, ymm{}", dst.number(), src1.number(), src2.number())
            } else {
                write!(f, "{base}{suffix} {dst}, {src1}, {src2}")
            }
        }
        Inst::VexFmaMem {
            kind,
            wide,
            precision,
            scalar,
            dst,
            src1,
            src2,
        } => {
            let base = match kind {
                crate::inst::VexFmaKind::Fmadd213 => "vfmadd213",
                crate::inst::VexFmaKind::Fmsub213 => "vfmsub213",
                crate::inst::VexFmaKind::Fnmadd213 => "vfnmadd213",
                crate::inst::VexFmaKind::Fnmsub213 => "vfnmsub213",
                crate::inst::VexFmaKind::Fmadd231 => "vfmadd231",
                crate::inst::VexFmaKind::Fmsub231 => "vfmsub231",
                crate::inst::VexFmaKind::Fnmadd231 => "vfnmadd231",
                crate::inst::VexFmaKind::Fnmsub231 => "vfnmsub231",
            };
            let suffix = match (scalar, precision) {
                (true, Precision::F32) => "ss",
                (true, Precision::F64) => "sd",
                (false, Precision::F32) => "ps",
                (false, Precision::F64) => "pd",
            };
            let size = match (scalar, wide, precision) {
                (true, _, Precision::F32) => "dword ptr",
                (true, _, Precision::F64) => "qword ptr",
                (false, true, _) => "ymmword ptr",
                (false, false, _) => "xmmword ptr",
            };
            let m = MemText {
                mem: &src2,
                size: Some(size),
            };
            if wide && !scalar {
                write!(f, "{base}{suffix} ymm{}, ymm{}, {m}", dst.number(), src1.number())
            } else {
                write!(f, "{base}{suffix} {dst}, {src1}, {m}")
            }
        }
        Inst::VexLoadYmm { dst, src } => {
            let m = MemText {
                mem: &src,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovups ymm{}, {m}", dst.number())
        }
        Inst::VexStoreYmm { dst, src } => {
            let m = MemText {
                mem: &dst,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovups {m}, ymm{}", src.number())
        }
        Inst::VexLoadDquYmm { dst, src } => {
            let m = MemText {
                mem: &src,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovdqu ymm{}, {m}", dst.number())
        }
        Inst::VexStoreDquYmm { dst, src } => {
            let m = MemText {
                mem: &dst,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovdqu {m}, ymm{}", src.number())
        }
        Inst::VexLoadDqaYmm { dst, src } => {
            let m = MemText {
                mem: &src,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovdqa ymm{}, {m}", dst.number())
        }
        Inst::VexStoreDqaYmm { dst, src } => {
            let m = MemText {
                mem: &dst,
                size: Some("ymmword ptr"),
            };
            write!(f, "vmovdqa {m}, ymm{}", src.number())
        }
        Inst::VexLoadXmm { dst, src } => write!(f, "vmovups {dst}, {}", vector(&src)),
        Inst::VexStoreXmm { dst, src } => write!(f, "vmovups {}, {src}", vector(&dst)),
        Inst::VexMovYmm { dst, src } => write!(f, "vmovdqa ymm{}, ymm{}", dst.number(), src.number()),
        Inst::VexMovToXmm { width, dst, src } => write!(f, "v{} {dst}, {}", movd_name(width), gpr(src, width)),
        Inst::VexMovFromXmm { width, dst, src } => write!(f, "v{} {}, {src}", movd_name(width), gpr(dst, width)),
        Inst::VexBroadcast { op, wide, dst, src } => {
            let name = match op {
                crate::inst::VexBroadcastOp::B => "vpbroadcastb",
                crate::inst::VexBroadcastOp::W => "vpbroadcastw",
                crate::inst::VexBroadcastOp::D => "vpbroadcastd",
                crate::inst::VexBroadcastOp::Q => "vpbroadcastq",
            };
            if wide {
                write!(f, "{name} ymm{}, {src}", dst.number())
            } else {
                write!(f, "{name} {dst}, {src}")
            }
        }
        Inst::VexBroadcastI128 { dst, src } => write!(f, "vbroadcasti128 ymm{}, {}", dst.number(), vector(&src)),
        Inst::VexInsertI128 { dst, src1, src2, imm } => {
            write!(f, "vinserti128 ymm{}, ymm{}, {src2}, {imm}", dst.number(), src1.number())
        }
        Inst::VexExtractI128 { dst, src, imm } => {
            write!(f, "vextracti128 {dst}, ymm{}, {imm}", src.number())
        }
        Inst::VexPackedRR { op, wide, dst, src1, src2 } => {
            let name = op.name();
            if wide && op.is_xmm_count() {
                write!(f, "{name} ymm{}, ymm{}, {src2}", dst.number(), src1.number())
            } else if wide {
                write!(f, "{name} ymm{}, ymm{}, ymm{}", dst.number(), src1.number(), src2.number())
            } else {
                write!(f, "{name} {dst}, {src1}, {src2}")
            }
        }
        Inst::VexPackedRM { op, wide, dst, src1, src2 } => {
            let name = op.name();
            let size = if wide && !op.is_xmm_count() { "ymmword ptr" } else { "xmmword ptr" };
            let m = MemText {
                mem: &src2,
                size: Some(size),
            };
            if wide {
                write!(f, "{name} ymm{}, ymm{}, {m}", dst.number(), src1.number())
            } else {
                write!(f, "{name} {dst}, {src1}, {m}")
            }
        }
        Inst::VexPackedImmRR {
            op,
            wide,
            dst,
            src1,
            src2,
            imm,
        } => {
            let (name, is_wide) = match op {
                crate::inst::VexPackedImmOp::Vpalignr => ("vpalignr", wide),
                crate::inst::VexPackedImmOp::Vperm2i128 => ("vperm2i128", true),
                crate::inst::VexPackedImmOp::Vpblendw => ("vpblendw", wide),
                crate::inst::VexPackedImmOp::Vpblendd => ("vpblendd", wide),
            };
            if is_wide {
                write!(f, "{name} ymm{}, ymm{}, ymm{}, {imm}", dst.number(), src1.number(), src2.number())
            } else {
                write!(f, "{name} {dst}, {src1}, {src2}, {imm}")
            }
        }
        Inst::VexPackedImmRM {
            op,
            wide,
            dst,
            src1,
            src2,
            imm,
        } => {
            let (name, is_wide) = match op {
                crate::inst::VexPackedImmOp::Vpalignr => ("vpalignr", wide),
                crate::inst::VexPackedImmOp::Vperm2i128 => ("vperm2i128", true),
                crate::inst::VexPackedImmOp::Vpblendw => ("vpblendw", wide),
                crate::inst::VexPackedImmOp::Vpblendd => ("vpblendd", wide),
            };
            let size = if is_wide { "ymmword ptr" } else { "xmmword ptr" };
            let m = MemText {
                mem: &src2,
                size: Some(size),
            };
            if is_wide {
                write!(f, "{name} ymm{}, ymm{}, {m}, {imm}", dst.number(), src1.number())
            } else {
                write!(f, "{name} {dst}, {src1}, {m}, {imm}")
            }
        }
        Inst::VexShuffleImm { op, wide, dst, src, imm } => {
            let (name, is_wide) = match op {
                crate::inst::VexShuffleImmOp::Vpshufd => ("vpshufd", wide),
                crate::inst::VexShuffleImmOp::Vpshuflw => ("vpshuflw", wide),
                crate::inst::VexShuffleImmOp::Vpshufhw => ("vpshufhw", wide),
                crate::inst::VexShuffleImmOp::Vpermq => ("vpermq", true),
            };
            if is_wide {
                write!(f, "{name} ymm{}, ymm{}, {imm}", dst.number(), src.number())
            } else {
                write!(f, "{name} {dst}, {src}, {imm}")
            }
        }
        Inst::VexShuffleImmRM { op, wide, dst, src, imm } => {
            let (name, is_wide) = match op {
                crate::inst::VexShuffleImmOp::Vpshufd => ("vpshufd", wide),
                crate::inst::VexShuffleImmOp::Vpshuflw => ("vpshuflw", wide),
                crate::inst::VexShuffleImmOp::Vpshufhw => ("vpshufhw", wide),
                crate::inst::VexShuffleImmOp::Vpermq => ("vpermq", true),
            };
            let size = if is_wide { "ymmword ptr" } else { "xmmword ptr" };
            let m = MemText {
                mem: &src,
                size: Some(size),
            };
            if is_wide {
                write!(f, "{name} ymm{}, {m}, {imm}", dst.number())
            } else {
                write!(f, "{name} {dst}, {m}, {imm}")
            }
        }
        Inst::VexShiftImm { op, wide, dst, src, imm } => {
            let name = match op {
                crate::inst::VexShiftImmOp::Vpsllw => "vpsllw",
                crate::inst::VexShiftImmOp::Vpslld => "vpslld",
                crate::inst::VexShiftImmOp::Vpsllq => "vpsllq",
                crate::inst::VexShiftImmOp::Vpsrlw => "vpsrlw",
                crate::inst::VexShiftImmOp::Vpsrld => "vpsrld",
                crate::inst::VexShiftImmOp::Vpsrlq => "vpsrlq",
                crate::inst::VexShiftImmOp::Vpsraw => "vpsraw",
                crate::inst::VexShiftImmOp::Vpsrad => "vpsrad",
                crate::inst::VexShiftImmOp::Vpslldq => "vpslldq",
                crate::inst::VexShiftImmOp::Vpsrldq => "vpsrldq",
            };
            if wide {
                write!(f, "{name} ymm{}, ymm{}, {imm}", dst.number(), src.number())
            } else {
                write!(f, "{name} {dst}, {src}, {imm}")
            }
        }
        Inst::VexPblendvb {
            wide,
            dst,
            src1,
            src2,
            mask,
        } => {
            if wide {
                write!(
                    f,
                    "vpblendvb ymm{}, ymm{}, ymm{}, ymm{}",
                    dst.number(),
                    src1.number(),
                    src2.number(),
                    mask.number()
                )
            } else {
                write!(f, "vpblendvb {dst}, {src1}, {src2}, {mask}")
            }
        }
        Inst::VexMovmsk { op, wide, dst, src } => {
            let name = match op {
                crate::packed::MovmskOp::Pmovmskb => "vpmovmskb",
                crate::packed::MovmskOp::Movmskps => "vmovmskps",
                crate::packed::MovmskOp::Movmskpd => "vmovmskpd",
            };
            if wide {
                write!(f, "{name} {}, ymm{}", gpr(dst, Width::W32), src.number())
            } else {
                write!(f, "{name} {}, {src}", gpr(dst, Width::W32))
            }
        }
        Inst::VexPtest { wide, a, b } => {
            if wide {
                write!(f, "vptest ymm{}, ymm{}", a.number(), b.number())
            } else {
                write!(f, "vptest {a}, {b}")
            }
        }
        Inst::EvexLoadZmm { dst, src, fp } => {
            let name = if fp { "vmovups" } else { "vmovdqu32" };
            let m = MemText {
                mem: &src,
                size: Some("zmmword ptr"),
            };
            write!(f, "{name} zmm{}, {m}", dst.number())
        }
        Inst::EvexStoreZmm { dst, src, fp } => {
            let name = if fp { "vmovups" } else { "vmovdqu32" };
            let m = MemText {
                mem: &dst,
                size: Some("zmmword ptr"),
            };
            write!(f, "{name} {m}, zmm{}", src.number())
        }
        Inst::EvexMovZmm { dst, src } => write!(f, "vmovdqa32 zmm{}, zmm{}", dst.number(), src.number()),
        Inst::EvexMovXmm { dst, src } => write!(f, "vmovdqa64 xmm{}, xmm{}", dst.number(), src.number()),
        Inst::EvexLoadXmm { dst, src } => {
            let m = MemText {
                mem: &src,
                size: Some("xmmword ptr"),
            };
            write!(f, "vmovdqu64 xmm{}, {m}", dst.number())
        }
        Inst::EvexStoreXmm { dst, src } => {
            let m = MemText {
                mem: &dst,
                size: Some("xmmword ptr"),
            };
            write!(f, "vmovdqu64 {m}, xmm{}", src.number())
        }
        Inst::EvexMovqLoad { dst, src } => {
            let m = MemText {
                mem: &src,
                size: Some("qword ptr"),
            };
            write!(f, "vmovq xmm{}, {m}", dst.number())
        }
        Inst::EvexMovqStore { dst, src } => {
            let m = MemText {
                mem: &dst,
                size: Some("qword ptr"),
            };
            write!(f, "vmovq {m}, xmm{}", src.number())
        }
        Inst::EvexMovqToXmm { dst, src } => write!(f, "vmovq xmm{}, {}", dst.number(), gpr(src, Width::W64)),
        Inst::EvexMovqFromXmm { dst, src } => write!(f, "vmovq {}, xmm{}", gpr(dst, Width::W64), src.number()),
        Inst::EvexBroadcastI32x4 { dst, src } => {
            write!(f, "vbroadcasti32x4 zmm{}, {}", dst.number(), vector(&src))
        }
        Inst::EvexBroadcastQFromGpr { dst, src } => {
            write!(f, "vpbroadcastq zmm{}, {}", dst.number(), gpr(src, Width::W64))
        }
        Inst::EvexExtractI64x4 { dst, src, imm } => {
            write!(f, "vextracti64x4 ymm{}, zmm{}, {}", dst.number(), src.number(), imm & 1)
        }
        Inst::EvexInsertI64x4 { dst, src1, src2, imm } => {
            write!(
                f,
                "vinserti64x4 zmm{}, zmm{}, ymm{}, {}",
                dst.number(),
                src1.number(),
                src2.number(),
                imm & 1
            )
        }
        Inst::EvexPackedRR {
            op,
            width,
            dst,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            write!(f, "{} {p}{}, {p}{}, {p}{}", op.name(), dst.number(), src1.number(), src2.number())
        }
        Inst::EvexPackedRM {
            op,
            width,
            dst,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            write!(f, "{} {p}{}, {p}{}, {m}", op.name(), dst.number(), src1.number())
        }
        Inst::EvexRotateImm {
            right,
            qword,
            width,
            dst,
            src,
            imm,
        } => {
            let name = match (right, qword) {
                (false, false) => "vprold",
                (true, false) => "vprord",
                (false, true) => "vprolq",
                (true, true) => "vprorq",
            };
            let p = width.reg_prefix();
            write!(f, "{name} {p}{}, {p}{}, {imm}", dst.number(), src.number())
        }
        Inst::EvexShiftImm { op, width, dst, src, imm } => {
            let name = match op {
                crate::inst::VexShiftImmOp::Vpsllw => "vpsllw",
                crate::inst::VexShiftImmOp::Vpslld => "vpslld",
                crate::inst::VexShiftImmOp::Vpsllq => "vpsllq",
                crate::inst::VexShiftImmOp::Vpsrlw => "vpsrlw",
                crate::inst::VexShiftImmOp::Vpsrld => "vpsrld",
                crate::inst::VexShiftImmOp::Vpsrlq => "vpsrlq",
                crate::inst::VexShiftImmOp::Vpsraw => "vpsraw",
                crate::inst::VexShiftImmOp::Vpsrad => "vpsrad",
                crate::inst::VexShiftImmOp::Vpslldq => "vpslldq",
                crate::inst::VexShiftImmOp::Vpsrldq => "vpsrldq",
            };
            let p = width.reg_prefix();
            write!(f, "{name} {p}{}, {p}{}, {imm}", dst.number(), src.number())
        }
        Inst::EvexShuffleImm { op, width, dst, src, imm } => {
            let (name, eff_w) = match op {
                crate::inst::VexShuffleImmOp::Vpshufd => ("vpshufd", width),
                crate::inst::VexShuffleImmOp::Vpshuflw => ("vpshuflw", width),
                crate::inst::VexShuffleImmOp::Vpshufhw => ("vpshufhw", width),
                crate::inst::VexShuffleImmOp::Vpermq => (
                    "vpermq",
                    if width == crate::inst::EvexWidth::W128 {
                        crate::inst::EvexWidth::W256
                    } else {
                        width
                    },
                ),
            };
            let p = eff_w.reg_prefix();
            write!(f, "{name} {p}{}, {p}{}, {imm}", dst.number(), src.number())
        }
        Inst::EvexAlignD {
            width,
            dst,
            src1,
            src2,
            imm,
        } => {
            let p = width.reg_prefix();
            write!(f, "valignd {p}{}, {p}{}, {p}{}, {imm}", dst.number(), src1.number(), src2.number())
        }
        Inst::EvexShufpd {
            width,
            dst,
            src1,
            src2,
            imm,
        } => {
            let p = width.reg_prefix();
            write!(f, "vshufpd {p}{}, {p}{}, {p}{}, {imm}", dst.number(), src1.number(), src2.number())
        }
        Inst::EvexFma {
            kind,
            width,
            precision,
            dst,
            src1,
            src2,
        } => {
            let stem = match kind {
                crate::inst::VexFmaKind::Fmadd213 => "vfmadd213",
                crate::inst::VexFmaKind::Fmsub213 => "vfmsub213",
                crate::inst::VexFmaKind::Fnmadd213 => "vfnmadd213",
                crate::inst::VexFmaKind::Fnmsub213 => "vfnmsub213",
                crate::inst::VexFmaKind::Fmadd231 => "vfmadd231",
                crate::inst::VexFmaKind::Fmsub231 => "vfmsub231",
                crate::inst::VexFmaKind::Fnmadd231 => "vfnmadd231",
                crate::inst::VexFmaKind::Fnmsub231 => "vfnmsub231",
            };
            let suf = packed_suffix(precision);
            let p = width.reg_prefix();
            write!(f, "{stem}{suf} {p}{}, {p}{}, {p}{}", dst.number(), src1.number(), src2.number())
        }
        Inst::EvexFmaMem {
            kind,
            width,
            precision,
            dst,
            src1,
            src2,
        } => {
            let stem = match kind {
                crate::inst::VexFmaKind::Fmadd213 => "vfmadd213",
                crate::inst::VexFmaKind::Fmsub213 => "vfmsub213",
                crate::inst::VexFmaKind::Fnmadd213 => "vfnmadd213",
                crate::inst::VexFmaKind::Fnmsub213 => "vfnmsub213",
                crate::inst::VexFmaKind::Fmadd231 => "vfmadd231",
                crate::inst::VexFmaKind::Fmsub231 => "vfmsub231",
                crate::inst::VexFmaKind::Fnmadd231 => "vfnmadd231",
                crate::inst::VexFmaKind::Fnmsub231 => "vfnmsub231",
            };
            let suf = packed_suffix(precision);
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            write!(f, "{stem}{suf} {p}{}, {p}{}, {m}", dst.number(), src1.number())
        }
        Inst::EvexTernlogRR {
            qword,
            width,
            dst,
            src1,
            src2,
            imm,
        } => {
            let name = if qword { "vpternlogq" } else { "vpternlogd" };
            let p = width.reg_prefix();
            write!(f, "{name} {p}{}, {p}{}, {p}{}, {imm}", dst.number(), src1.number(), src2.number())
        }
        Inst::EvexTernlogRM {
            qword,
            width,
            dst,
            src1,
            src2,
            imm,
        } => {
            let name = if qword { "vpternlogq" } else { "vpternlogd" };
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            write!(f, "{name} {p}{}, {p}{}, {m}, {imm}", dst.number(), src1.number())
        }
        Inst::EvexCmpMaskRR {
            op,
            width,
            dst_k,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            write!(f, "{} k{}, {p}{}, {p}{}", op.name(), dst_k & 7, src1.number(), src2.number())
        }
        Inst::EvexCmpMaskRM {
            op,
            width,
            dst_k,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            write!(f, "{} k{}, {p}{}, {m}", op.name(), dst_k & 7, src1.number())
        }
        Inst::EvexCmpImmRR {
            unsigned,
            width,
            dst_k,
            src1,
            src2,
            imm,
        } => {
            let cc = imm & 7;
            let p = width.reg_prefix();
            let alias = match (unsigned, cc) {
                (false, 0) => Some("vpcmpeqb"),
                (false, 1) => Some("vpcmpltb"),
                (false, 2) => Some("vpcmpleb"),
                (false, 4) => Some("vpcmpneqb"),
                (false, 5) => Some("vpcmpnltb"),
                (false, 6) => Some("vpcmpnleb"),
                (true, 0) => Some("vpcmpequb"),
                (true, 1) => Some("vpcmpltub"),
                (true, 2) => Some("vpcmpleub"),
                (true, 4) => Some("vpcmpnequb"),
                (true, 5) => Some("vpcmpnltub"),
                (true, 6) => Some("vpcmpnleub"),
                _ => None,
            };
            if let Some(name) = alias {
                write!(f, "{name} k{}, {p}{}, {p}{}", dst_k & 7, src1.number(), src2.number())
            } else {
                let name = if unsigned { "vpcmpub" } else { "vpcmpb" };
                write!(f, "{name} k{}, {p}{}, {p}{}, {cc}", dst_k & 7, src1.number(), src2.number())
            }
        }
        Inst::EvexCmpImmRM {
            unsigned,
            width,
            dst_k,
            src1,
            src2,
            imm,
        } => {
            let cc = imm & 7;
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            let alias = match (unsigned, cc) {
                (false, 0) => Some("vpcmpeqb"),
                (false, 1) => Some("vpcmpltb"),
                (false, 2) => Some("vpcmpleb"),
                (false, 4) => Some("vpcmpneqb"),
                (false, 5) => Some("vpcmpnltb"),
                (false, 6) => Some("vpcmpnleb"),
                (true, 0) => Some("vpcmpequb"),
                (true, 1) => Some("vpcmpltub"),
                (true, 2) => Some("vpcmpleub"),
                (true, 4) => Some("vpcmpnequb"),
                (true, 5) => Some("vpcmpnltub"),
                (true, 6) => Some("vpcmpnleub"),
                _ => None,
            };
            if let Some(name) = alias {
                write!(f, "{name} k{}, {p}{}, {m}", dst_k & 7, src1.number())
            } else {
                let name = if unsigned { "vpcmpub" } else { "vpcmpb" };
                write!(f, "{name} k{}, {p}{}, {m}, {cc}", dst_k & 7, src1.number())
            }
        }
        Inst::EvexIfmaRR {
            op,
            width,
            dst,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            write!(f, "{} {p}{}, {p}{}, {p}{}", op.name(), dst.number(), src1.number(), src2.number())
        }
        Inst::EvexIfmaRM {
            op,
            width,
            dst,
            src1,
            src2,
        } => {
            let p = width.reg_prefix();
            let m = MemText {
                mem: &src2,
                size: Some(width.mem_size()),
            };
            write!(f, "{} {p}{}, {p}{}, {m}", op.name(), dst.number(), src1.number())
        }
        Inst::KmovQFromK { dst, src_k } => write!(f, "kmovq {}, k{}", gpr(dst, Width::W64), src_k & 7),
        Inst::KortestQ { a_k, b_k } => write!(f, "kortestq k{}, k{}", a_k & 7, b_k & 7),
        Inst::Vzeroupper => write!(f, "vzeroupper"),
        Inst::SseRM { op, precision, dst, src } => write!(f, "{} {dst}, {}", sse_name(op, precision), mem(&src, precision.width())),
        Inst::MovapsRR { dst, src } => write!(f, "movaps {dst}, {src}"),
        Inst::LoadScalar { precision, dst, src } => write!(f, "mov{} {dst}, {}", scalar_suffix(precision), mem(&src, precision.width())),
        Inst::StoreScalar { precision, dst, src } => write!(f, "mov{} {}, {src}", scalar_suffix(precision), mem(&dst, precision.width())),
        Inst::LoadVector { dst, src } => write!(f, "movups {dst}, {}", vector(&src)),
        Inst::StoreVector { dst, src } => write!(f, "movups {}, {src}", vector(&dst)),
        Inst::MovToXmm { width, dst, src } => write!(f, "{} {dst}, {}", movd_name(width), gpr(src, width)),
        Inst::MovFromXmm { width, dst, src } => write!(f, "{} {}, {src}", movd_name(width), gpr(dst, width)),
        Inst::Ucomi { precision, left, right } => write!(f, "ucomi{} {left}, {right}", scalar_suffix(precision)),
        Inst::UcomiRM { precision, left, right } => {
            write!(f, "ucomi{} {left}, {}", scalar_suffix(precision), mem(&right, precision.width()))
        }
        Inst::CvtIntToFloat {
            width,
            precision,
            dst,
            src,
        } => write!(f, "cvtsi2{} {dst}, {}", scalar_suffix(precision), gpr(src, width)),
        Inst::CvtFloatToInt {
            width,
            precision,
            dst,
            src,
        } => write!(f, "cvtt{}2si {}, {src}", scalar_suffix(precision), gpr(dst, width)),
        Inst::CvtFloatToFloat { from, dst, src } => match from {
            Precision::F32 => write!(f, "cvtss2sd {dst}, {src}"),
            Precision::F64 => write!(f, "cvtsd2ss {dst}, {src}"),
        },
        Inst::Logic { op, precision, dst, src } => write!(f, "{}{} {dst}, {src}", logic_name(op), packed_suffix(precision)),
        Inst::Pxor { dst, src } => write!(f, "pxor {dst}, {src}"),
        Inst::Punpcklqdq { dst, src } => write!(f, "punpcklqdq {dst}, {src}"),
        Inst::Movhlps { dst, src } => write!(f, "movhlps {dst}, {src}"),
        Inst::CmpScalar {
            predicate,
            precision,
            dst,
            src,
        } => write!(f, "cmp{}{} {dst}, {src}", predicate.name(), scalar_suffix(precision)),
        _ => unreachable!("instruction kind handled by an earlier group"),
    }
}

pub fn normalize_disassembly(text: &str) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    let mut pending_prefix: Option<String> = None;
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("");
        let mut words = String::new();
        for word in line.split_whitespace() {
            if !words.is_empty() {
                words.push(' ');
            }
            words.push_str(word);
        }
        if words.is_empty() || words.starts_with('.') {
            continue;
        }
        if words == "lock" {
            pending_prefix = Some(words);
            continue;
        }
        match pending_prefix.take() {
            Some(prefix) => {
                let mut joined = prefix;
                let _ = write!(joined, " {words}");
                lines.push(joined);
            }
            None => lines.push(words),
        }
    }
    lines
}
