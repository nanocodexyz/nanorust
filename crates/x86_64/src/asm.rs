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
