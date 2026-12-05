use std::collections::BTreeMap;
use std::fmt;

pub const OPERANDS_MAX: usize = 32;
pub const CODE_BYTES_MAX: usize = 1 << 16;
pub const LABELS_MAX: usize = 256;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AsmError {
    Unsupported(String),
    Syntax(String),
    Registers(String),
}

impl fmt::Display for AsmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AsmError::Unsupported(what) => write!(f, "inline assembly: {what}"),
            AsmError::Syntax(what) => write!(f, "inline assembly syntax: {what}"),
            AsmError::Registers(what) => write!(f, "inline assembly registers: {what}"),
        }
    }
}

impl std::error::Error for AsmError {}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Class {
    Reg,
    RegAbcd,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Constraint {
    Explicit(String),
    Class(Class),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Operand {
    pub constraint: Constraint,
    pub input: bool,
    pub output: bool,
    pub late: bool,
    pub clobber_only: bool,
    pub constant: Option<i128>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Piece {
    Text(String),
    Placeholder { operand: usize, modifier: Option<char> },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    pub pieces: Vec<Piece>,
    pub operands: Vec<Operand>,
    pub att_syntax: bool,
    pub noreturn: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Helper {
    pub code: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Gpr(pub u8);

const RAX: Gpr = Gpr(0);
const RCX: Gpr = Gpr(1);
const RDX: Gpr = Gpr(2);
const RBX: Gpr = Gpr(3);
const RSP: Gpr = Gpr(4);
const RBP: Gpr = Gpr(5);
const RSI: Gpr = Gpr(6);
const RDI: Gpr = Gpr(7);

const CALLEE_SAVED: [Gpr; 6] = [RBX, RBP, Gpr(12), Gpr(13), Gpr(14), Gpr(15)];
const CLASS_ORDER: [Gpr; 14] = [
    RAX,
    RCX,
    RDX,
    RSI,
    RDI,
    Gpr(8),
    Gpr(9),
    Gpr(10),
    Gpr(11),
    RBX,
    Gpr(12),
    Gpr(13),
    Gpr(14),
    Gpr(15),
];

fn gpr_by_name(name: &str) -> Option<(Gpr, u8)> {
    let names64 = [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
    ];
    let names32 = [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
    ];
    let names16 = [
        "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
    ];
    let names8 = [
        "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
    ];
    for (bytes, table) in [(8u8, &names64), (4, &names32), (2, &names16), (1, &names8)] {
        if let Some(index) = table.iter().position(|candidate| *candidate == name) {
            return Some((Gpr(index as u8), bytes));
        }
    }
    None
}

fn gpr_name(gpr: Gpr, bytes: u8) -> &'static str {
    let names64 = [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
    ];
    let names32 = [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
    ];
    let names16 = [
        "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
    ];
    let names8 = [
        "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
    ];
    let index = gpr.0 as usize;
    match bytes {
        8 => names64[index],
        4 => names32[index],
        2 => names16[index],
        _ => names8[index],
    }
}

fn explicit_gpr(name: &str) -> Option<Gpr> {
    let short = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
    if let Some(index) = short.iter().position(|candidate| *candidate == name) {
        return Some(Gpr(index as u8));
    }
    gpr_by_name(name).map(|(gpr, _)| gpr)
}

pub fn assign(block: &Block) -> Result<Vec<Option<Gpr>>, AsmError> {
    if block.operands.len() > OPERANDS_MAX {
        return Err(AsmError::Unsupported(format!("{} operands", block.operands.len())));
    }
    let mut taken: Vec<Gpr> = Vec::new();
    let mut assigned: Vec<Option<Gpr>> = vec![None; block.operands.len()];
    for (index, operand) in block.operands.iter().enumerate() {
        if let Constraint::Explicit(name) = &operand.constraint {
            let Some(gpr) = explicit_gpr(name) else {
                if operand.clobber_only && !operand.input {
                    continue;
                }
                return Err(AsmError::Unsupported(format!("register {name}")));
            };
            if gpr == RSP || gpr == RBP {
                return Err(AsmError::Registers(format!("operand in {name}")));
            }
            taken.push(gpr);
            assigned[index] = Some(gpr);
        }
    }
    for (index, operand) in block.operands.iter().enumerate() {
        let Constraint::Class(class) = operand.constraint else {
            continue;
        };
        if operand.constant.is_some() {
            continue;
        }
        let pick = CLASS_ORDER
            .iter()
            .find(|gpr| !taken.contains(gpr) && (class == Class::Reg || [RAX, RBX, RCX, RDX].contains(gpr)))
            .copied();
        let Some(gpr) = pick else {
            return Err(AsmError::Registers("out of registers".to_string()));
        };
        taken.push(gpr);
        assigned[index] = Some(gpr);
    }
    Ok(assigned)
}

pub fn render(block: &Block, assigned: &[Option<Gpr>]) -> Result<String, AsmError> {
    let mut text = String::new();
    for piece in &block.pieces {
        match piece {
            Piece::Text(s) => text.push_str(s),
            Piece::Placeholder { operand, modifier } => {
                let Some(spec) = block.operands.get(*operand) else {
                    return Err(AsmError::Syntax(format!("operand {operand}")));
                };
                if let Some(value) = spec.constant {
                    text.push_str(&value.to_string());
                    continue;
                }
                let Some(gpr) = assigned[*operand] else {
                    return Err(AsmError::Syntax(format!("operand {operand} has no register")));
                };
                let bytes = match modifier {
                    None | Some('r') => 8,
                    Some('e') => 4,
                    Some('x') => 2,
                    Some('l') => 1,
                    Some(other) => return Err(AsmError::Unsupported(format!("modifier {other}"))),
                };
                if block.att_syntax {
                    text.push('%');
                }
                text.push_str(gpr_name(gpr, bytes));
            }
        }
    }
    Ok(text)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Mem {
    base: Option<Gpr>,
    index: Option<(Gpr, u8)>,
    disp: i32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arg {
    Reg(Gpr, u8),
    Imm(i64),
    Mem(Mem, Option<u8>),
}

struct Asm {
    out: Vec<u8>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<(usize, String)>,
}

fn rex(w: bool, r: u8, x: u8, b: u8, force: bool) -> Option<u8> {
    let value = 0x40 | (u8::from(w) << 3) | ((r >> 3) << 2) | ((x >> 3) << 1) | (b >> 3);
    if value != 0x40 || force { Some(value) } else { None }
}

impl Asm {
    fn byte_reg_needs_rex(reg: Gpr, bytes: u8) -> bool {
        bytes == 1 && (4..8).contains(&reg.0)
    }

    fn modrm_rr(&mut self, opcode: &[u8], reg: u8, rm: Gpr, bytes: u8, reg_gpr: Option<Gpr>) {
        if bytes == 2 {
            self.out.push(0x66);
        }
        let force = Self::byte_reg_needs_rex(rm, bytes) || reg_gpr.is_some_and(|gpr| Self::byte_reg_needs_rex(gpr, bytes));
        if let Some(prefix) = rex(bytes == 8, reg, 0, rm.0, force) {
            self.out.push(prefix);
        }
        self.out.extend_from_slice(opcode);
        self.out.push(0xc0 | ((reg & 7) << 3) | (rm.0 & 7));
    }

    fn modrm_mem(&mut self, opcode: &[u8], reg: u8, mem: Mem, bytes: u8, reg_gpr: Option<Gpr>) -> Result<(), AsmError> {
        if bytes == 2 {
            self.out.push(0x66);
        }
        let base = mem
            .base
            .ok_or_else(|| AsmError::Unsupported("absolute memory operand".to_string()))?;
        let index = mem.index.map_or(0, |(gpr, _)| gpr.0);
        let force = reg_gpr.is_some_and(|gpr| Self::byte_reg_needs_rex(gpr, bytes));
        if let Some(prefix) = rex(bytes == 8, reg, index, base.0, force) {
            self.out.push(prefix);
        }
        self.out.extend_from_slice(opcode);
        let needs_sib = mem.index.is_some() || base.0 & 7 == 4;
        let mode = if mem.disp == 0 && base.0 & 7 != 5 {
            0
        } else if (-128..128).contains(&mem.disp) {
            1
        } else {
            2
        };
        let rm = if needs_sib { 4 } else { base.0 & 7 };
        self.out.push((mode << 6) | ((reg & 7) << 3) | rm);
        if needs_sib {
            let (index_bits, scale_bits) = match mem.index {
                Some((gpr, scale)) => {
                    if gpr == RSP {
                        return Err(AsmError::Unsupported("rsp as index".to_string()));
                    }
                    let scale_bits = match scale {
                        1 => 0,
                        2 => 1,
                        4 => 2,
                        8 => 3,
                        _ => return Err(AsmError::Syntax(format!("scale {scale}"))),
                    };
                    (gpr.0 & 7, scale_bits)
                }
                None => (4, 0),
            };
            self.out.push((scale_bits << 6) | (index_bits << 3) | (base.0 & 7));
        }
        match mode {
            1 => self.out.push(mem.disp as i8 as u8),
            2 => self.out.extend_from_slice(&mem.disp.to_le_bytes()),
            _ => {}
        }
        Ok(())
    }

    fn mov_load(&mut self, dst: Gpr, base: Gpr, disp: i32) -> Result<(), AsmError> {
        self.modrm_mem(
            &[0x8b],
            dst.0,
            Mem {
                base: Some(base),
                index: None,
                disp,
            },
            8,
            Some(dst),
        )
    }

    fn mov_store(&mut self, base: Gpr, disp: i32, src: Gpr) -> Result<(), AsmError> {
        self.modrm_mem(
            &[0x89],
            src.0,
            Mem {
                base: Some(base),
                index: None,
                disp,
            },
            8,
            Some(src),
        )
    }

    fn push(&mut self, gpr: Gpr) {
        if gpr.0 >= 8 {
            self.out.push(0x41);
        }
        self.out.push(0x50 + (gpr.0 & 7));
    }

    fn pop(&mut self, gpr: Gpr) {
        if gpr.0 >= 8 {
            self.out.push(0x41);
        }
        self.out.push(0x58 + (gpr.0 & 7));
    }
}

fn parse_mem(text: &str, size: Option<u8>) -> Result<Arg, AsmError> {
    let inner = text.trim().trim_start_matches('[').trim_end_matches(']');
    let mut mem = Mem {
        base: None,
        index: None,
        disp: 0,
    };
    let normalized = inner.replace('-', "+-");
    for term in normalized.split('+').map(str::trim).filter(|term| !term.is_empty()) {
        if let Some((left, right)) = term.split_once('*') {
            let (reg, scale) = match (gpr_by_name(left.trim()), right.trim().parse::<u8>()) {
                (Some((gpr, 8)), Ok(scale)) => (gpr, scale),
                _ => match (gpr_by_name(right.trim()), left.trim().parse::<u8>()) {
                    (Some((gpr, 8)), Ok(scale)) => (gpr, scale),
                    _ => return Err(AsmError::Syntax(format!("memory term {term}"))),
                },
            };
            mem.index = Some((reg, scale));
        } else if let Some((gpr, 8)) = gpr_by_name(term) {
            if mem.base.is_none() {
                mem.base = Some(gpr);
            } else {
                mem.index = Some((gpr, 1));
            }
        } else {
            let value = parse_int(term)?;
            mem.disp = mem
                .disp
                .wrapping_add(i32::try_from(value).map_err(|_| AsmError::Syntax(format!("displacement {term}")))?);
        }
    }
    Ok(Arg::Mem(mem, size))
}

fn parse_int(text: &str) -> Result<i64, AsmError> {
    let text = text.trim();
    let (negative, body) = match text.strip_prefix('-') {
        Some(rest) => (true, rest.trim()),
        None => (false, text),
    };
    let value = if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16)
    } else if let Some(hex) = body.strip_suffix('h') {
        i64::from_str_radix(hex, 16)
    } else {
        body.parse::<i64>()
    }
    .map_err(|_| AsmError::Syntax(format!("number {text}")))?;
    Ok(if negative { value.wrapping_neg() } else { value })
}

fn parse_arg(text: &str) -> Result<Arg, AsmError> {
    let lower = text.trim().to_ascii_lowercase();
    let (size, rest) = [("byte ptr", 1u8), ("word ptr", 2), ("dword ptr", 4), ("qword ptr", 8)]
        .iter()
        .find_map(|(prefix, size)| lower.strip_prefix(prefix).map(|rest| (Some(*size), rest.trim().to_string())))
        .unwrap_or((None, lower.clone()));
    if rest.starts_with('[') {
        return parse_mem(&rest, size);
    }
    if let Some((gpr, bytes)) = gpr_by_name(&rest) {
        return Ok(Arg::Reg(gpr, bytes));
    }
    Ok(Arg::Imm(parse_int(&rest)?))
}

fn split_args(text: &str) -> Vec<String> {
    let mut args = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '[' => depth += 1,
            ']' => depth -= 1,
            ',' if depth == 0 => {
                args.push(current.trim().to_string());
                current.clear();
                continue;
            }
            _ => {}
        }
        current.push(c);
    }
    if !current.trim().is_empty() {
        args.push(current.trim().to_string());
    }
    args
}

fn alu_code(mnemonic: &str) -> Option<u8> {
    Some(match mnemonic {
        "add" => 0,
        "or" => 1,
        "adc" => 2,
        "sbb" => 3,
        "and" => 4,
        "sub" => 5,
        "xor" => 6,
        "cmp" => 7,
        _ => return None,
    })
}

fn shift_code(mnemonic: &str) -> Option<u8> {
    Some(match mnemonic {
        "rol" => 0,
        "ror" => 1,
        "shl" | "sal" => 4,
        "shr" => 5,
        "sar" => 7,
        _ => return None,
    })
}

fn instruction(asm: &mut Asm, line: &str) -> Result<(), AsmError> {
    let line = line.trim();
    if line.is_empty() {
        return Ok(());
    }
    if let Some(label) = line.strip_suffix(':') {
        if asm.labels.len() >= LABELS_MAX {
            return Err(AsmError::Unsupported("too many labels".to_string()));
        }
        asm.labels.insert(label.trim().to_string(), asm.out.len());
        return Ok(());
    }
    let (mnemonic, rest) = match line.split_once(char::is_whitespace) {
        Some((mnemonic, rest)) => (mnemonic.to_ascii_lowercase(), rest.trim()),
        None => (line.to_ascii_lowercase(), ""),
    };
    let fixed: Option<&[u8]> = match mnemonic.as_str() {
        "syscall" => Some(&[0x0f, 0x05]),
        "cpuid" => Some(&[0x0f, 0xa2]),
        "rdtsc" => Some(&[0x0f, 0x31]),
        "rdtscp" => Some(&[0x0f, 0x01, 0xf9]),
        "xgetbv" => Some(&[0x0f, 0x01, 0xd0]),
        "pause" => Some(&[0xf3, 0x90]),
        "nop" => Some(&[0x90]),
        "ud2" => Some(&[0x0f, 0x0b]),
        "int3" => Some(&[0xcc]),
        "hlt" => Some(&[0xf4]),
        "lfence" => Some(&[0x0f, 0xae, 0xe8]),
        "mfence" => Some(&[0x0f, 0xae, 0xf0]),
        "sfence" => Some(&[0x0f, 0xae, 0xf8]),
        "cld" => Some(&[0xfc]),
        "std" => Some(&[0xfd]),
        "clc" => Some(&[0xf8]),
        "stc" => Some(&[0xf9]),
        _ => None,
    };
    if let Some(bytes) = fixed {
        if !rest.is_empty() {
            return Err(AsmError::Syntax(format!("{mnemonic} takes no operands")));
        }
        asm.out.extend_from_slice(bytes);
        return Ok(());
    }
    if matches!(
        mnemonic.as_str(),
        "jmp" | "je" | "jz" | "jne" | "jnz" | "jb" | "jc" | "jae" | "jnc" | "jl" | "jge" | "jle" | "jg" | "ja" | "jbe" | "js" | "jns"
    ) {
        let condition: Option<u8> = match mnemonic.as_str() {
            "jmp" => None,
            "jb" | "jc" => Some(0x2),
            "jae" | "jnc" => Some(0x3),
            "je" | "jz" => Some(0x4),
            "jne" | "jnz" => Some(0x5),
            "jbe" => Some(0x6),
            "ja" => Some(0x7),
            "js" => Some(0x8),
            "jns" => Some(0x9),
            "jl" => Some(0xc),
            "jge" => Some(0xd),
            "jle" => Some(0xe),
            _ => Some(0xf),
        };
        match condition {
            None => asm.out.push(0xe9),
            Some(code) => asm.out.extend_from_slice(&[0x0f, 0x80 | code]),
        }
        let at = asm.out.len();
        asm.out.extend_from_slice(&[0; 4]);
        asm.fixups.push((at, rest.trim().to_string()));
        return Ok(());
    }
    let args: Vec<Arg> = split_args(rest).iter().map(|arg| parse_arg(arg)).collect::<Result<_, _>>()?;
    match (mnemonic.as_str(), args.as_slice()) {
        ("mov", [Arg::Reg(dst, a), Arg::Reg(src, b)]) if a == b => {
            asm.modrm_rr(&[if *a == 1 { 0x88 } else { 0x89 }], src.0, *dst, *a, Some(*src))
        }
        ("mov", [Arg::Reg(dst, bytes), Arg::Imm(value)]) => {
            if *bytes == 8 && i32::try_from(*value).is_err() {
                asm.out.push(0x48 | (dst.0 >> 3));
                asm.out.push(0xb8 + (dst.0 & 7));
                asm.out.extend_from_slice(&value.to_le_bytes());
            } else if *bytes == 8 {
                asm.modrm_rr(&[0xc7], 0, *dst, 8, None);
                asm.out.extend_from_slice(&(*value as i32).to_le_bytes());
            } else if *bytes == 4 {
                if dst.0 >= 8 {
                    asm.out.push(0x41);
                }
                asm.out.push(0xb8 + (dst.0 & 7));
                asm.out.extend_from_slice(&(*value as i32).to_le_bytes());
            } else {
                return Err(AsmError::Unsupported("narrow immediate move".to_string()));
            }
        }
        ("mov", [Arg::Reg(dst, bytes), Arg::Mem(mem, _)]) => {
            asm.modrm_mem(&[if *bytes == 1 { 0x8a } else { 0x8b }], dst.0, *mem, *bytes, Some(*dst))?
        }
        ("mov", [Arg::Mem(mem, _), Arg::Reg(src, bytes)]) => {
            asm.modrm_mem(&[if *bytes == 1 { 0x88 } else { 0x89 }], src.0, *mem, *bytes, Some(*src))?
        }
        ("lea", [Arg::Reg(dst, bytes), Arg::Mem(mem, _)]) => asm.modrm_mem(&[0x8d], dst.0, *mem, *bytes, Some(*dst))?,
        ("xchg", [Arg::Reg(a, x), Arg::Reg(b, y)]) if x == y => asm.modrm_rr(&[if *x == 1 { 0x86 } else { 0x87 }], b.0, *a, *x, Some(*b)),
        ("test", [Arg::Reg(a, x), Arg::Reg(b, y)]) if x == y => asm.modrm_rr(&[if *x == 1 { 0x84 } else { 0x85 }], b.0, *a, *x, Some(*b)),
        ("push", [Arg::Reg(gpr, 8)]) => asm.push(*gpr),
        ("pop", [Arg::Reg(gpr, 8)]) => asm.pop(*gpr),
        ("bswap", [Arg::Reg(gpr, bytes)]) if *bytes >= 4 => {
            if let Some(prefix) = rex(*bytes == 8, 0, 0, gpr.0, false) {
                asm.out.push(prefix);
            }
            asm.out.extend_from_slice(&[0x0f, 0xc8 + (gpr.0 & 7)]);
        }
        ("not" | "neg" | "mul" | "imul" | "div" | "idiv", [Arg::Reg(gpr, bytes)]) => {
            let code = match mnemonic.as_str() {
                "not" => 2,
                "neg" => 3,
                "mul" => 4,
                "imul" => 5,
                "div" => 6,
                _ => 7,
            };
            asm.modrm_rr(&[if *bytes == 1 { 0xf6 } else { 0xf7 }], code, *gpr, *bytes, None);
        }
        ("inc" | "dec", [Arg::Reg(gpr, bytes)]) => asm.modrm_rr(
            &[if *bytes == 1 { 0xfe } else { 0xff }],
            u8::from(mnemonic == "dec"),
            *gpr,
            *bytes,
            None,
        ),
        (op, [Arg::Reg(dst, a), Arg::Reg(src, b)]) if alu_code(op).is_some() && a == b => {
            let code = alu_code(op).expect("checked");
            asm.modrm_rr(&[(code << 3) | if *a == 1 { 0x00 } else { 0x01 }], src.0, *dst, *a, Some(*src));
        }
        (op, [Arg::Reg(dst, bytes), Arg::Imm(value)]) if alu_code(op).is_some() => {
            let code = alu_code(op).expect("checked");
            let small = i8::try_from(*value).is_ok();
            let opcode = if *bytes == 1 {
                0x80
            } else if small {
                0x83
            } else {
                0x81
            };
            asm.modrm_rr(&[opcode], code, *dst, *bytes, None);
            if *bytes == 1 || small {
                asm.out.push(*value as i8 as u8);
            } else {
                asm.out.extend_from_slice(&(*value as i32).to_le_bytes());
            }
        }
        (op, [Arg::Reg(dst, bytes), Arg::Imm(amount)]) if shift_code(op).is_some() => {
            let code = shift_code(op).expect("checked");
            asm.modrm_rr(&[if *bytes == 1 { 0xc0 } else { 0xc1 }], code, *dst, *bytes, None);
            asm.out.push(*amount as u8);
        }
        _ => return Err(AsmError::Unsupported(format!("instruction '{line}'"))),
    }
    Ok(())
}

fn att_to_intel(line: &str) -> Result<String, AsmError> {
    let line = line.trim();
    if line.is_empty() || line.ends_with(':') {
        return Ok(line.to_string());
    }
    let (mnemonic, rest) = match line.split_once(char::is_whitespace) {
        Some((mnemonic, rest)) => (mnemonic, rest.trim()),
        None => return Ok(line.to_string()),
    };
    let mnemonic = mnemonic.trim_end_matches(['q', 'l']).to_string();
    let mut args: Vec<String> = Vec::new();
    for arg in split_args(rest) {
        let arg = arg.trim();
        if let Some(imm) = arg.strip_prefix('$') {
            args.push(imm.to_string());
        } else if let Some(reg) = arg.strip_prefix('%') {
            args.push(reg.to_string());
        } else if arg.contains('(') {
            return Err(AsmError::Unsupported(format!("AT&T memory operand {arg}")));
        } else {
            args.push(arg.to_string());
        }
    }
    args.reverse();
    Ok(format!("{mnemonic} {}", args.join(", ")))
}

pub fn assemble_text(text: &str, att_syntax: bool) -> Result<Vec<u8>, AsmError> {
    let mut asm = Asm {
        out: Vec::new(),
        labels: BTreeMap::new(),
        fixups: Vec::new(),
    };
    for raw in text.split(['\n', ';']) {
        let line = if att_syntax { att_to_intel(raw)? } else { raw.trim().to_string() };
        let line = line.trim();
        if line.starts_with('.') {
            return Err(AsmError::Unsupported(format!("directive {line}")));
        }
        instruction(&mut asm, line)?;
        if asm.out.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("block too large".to_string()));
        }
    }
    for (at, label) in asm.fixups.clone() {
        let target = if let Some(name) = label.strip_suffix('b').filter(|name| name.chars().all(|c| c.is_ascii_digit())) {
            asm.labels.get(name).copied()
        } else if let Some(name) = label.strip_suffix('f').filter(|name| name.chars().all(|c| c.is_ascii_digit())) {
            asm.labels.get(name).copied()
        } else {
            asm.labels.get(&label).copied()
        };
        let Some(target) = target else {
            return Err(AsmError::Unsupported(format!("jump to {label}")));
        };
        let relative = target as i64 - (at as i64 + 4);
        asm.out[at..at + 4].copy_from_slice(&(relative as i32).to_le_bytes());
    }
    Ok(asm.out)
}

pub fn assemble_helper(block: &Block) -> Result<Helper, AsmError> {
    let assigned = assign(block)?;
    let text = render(block, &assigned)?;
    let body = assemble_text(&text, block.att_syntax)?;
    let mut asm = Asm {
        out: Vec::new(),
        labels: BTreeMap::new(),
        fixups: Vec::new(),
    };
    for gpr in CALLEE_SAVED {
        asm.push(gpr);
    }
    asm.push(RSI);
    asm.push(RDI);
    for (index, operand) in block.operands.iter().enumerate() {
        if !operand.input || operand.constant.is_some() {
            continue;
        }
        let gpr = assigned[index].ok_or_else(|| AsmError::Registers(format!("input {index}")))?;
        asm.mov_load(gpr, RSP, 0)?;
        asm.mov_load(gpr, gpr, (index * 8) as i32)?;
    }
    asm.out.extend_from_slice(&body);
    if block.noreturn {
        asm.out.extend_from_slice(&[0x0f, 0x0b]);
        return Ok(Helper { code: asm.out });
    }
    let outputs: Vec<(usize, Gpr)> = block
        .operands
        .iter()
        .enumerate()
        .filter(|(_, operand)| operand.output && !operand.clobber_only)
        .map(|(index, _)| {
            assigned[index]
                .map(|gpr| (index, gpr))
                .ok_or_else(|| AsmError::Registers(format!("output {index}")))
        })
        .collect::<Result<_, _>>()?;
    for (_, gpr) in &outputs {
        asm.push(*gpr);
    }
    let count = outputs.len();
    asm.mov_load(RAX, RSP, (count * 8 + 8) as i32)?;
    for (position, (index, _)) in outputs.iter().enumerate() {
        let slot = ((count - 1 - position) * 8) as i32;
        asm.mov_load(RCX, RSP, slot)?;
        asm.mov_store(RAX, (index * 8) as i32, RCX)?;
    }
    let drop = (count * 8 + 16) as i32;
    asm.modrm_rr(&[0x81], 0, RSP, 8, None);
    asm.out.extend_from_slice(&drop.to_le_bytes());
    for gpr in CALLEE_SAVED.iter().rev() {
        asm.pop(*gpr);
    }
    asm.out.push(0xc3);
    Ok(Helper { code: asm.out })
}
