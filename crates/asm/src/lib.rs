use std::fmt;

mod expand;
pub mod sample;
mod section;
mod x86;

use x86::Asm;
pub use x86::{assemble, assemble_global, assemble_text};

pub mod aarch64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RelocKind {
    X86Pc32,
    X86Plt32,
    A64Call26,
    A64Jump26,
    A64AdrPage21,
    A64AddLo12,
    A64Ldst8Lo12,
    A64Ldst16Lo12,
    A64Ldst32Lo12,
    A64Ldst64Lo12,
    A64Ldst128Lo12,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Reloc {
    pub offset: usize,
    pub symbol: String,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobalSymbol {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub global: bool,
    pub weak: bool,
    pub hidden: bool,
    pub protected: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobalAsm {
    pub code: Vec<u8>,
    pub relocs: Vec<Reloc>,
    pub symbols: Vec<GlobalSymbol>,
    pub datas: Vec<GlobalData>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DataReloc {
    pub offset: usize,
    pub symbol: String,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobalData {
    pub section: String,
    pub writable: bool,
    pub zero_fill: bool,
    pub align: usize,
    pub bytes: Vec<u8>,
    pub relocs: Vec<DataReloc>,
    pub label: Option<GlobalSymbol>,
}

pub const OPERANDS_MAX: usize = 128;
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
    RegByte,
    Xmm,
    Ymm,
    VReg,
    VRegLow16,
}

pub const SLOT_BYTES: usize = 32;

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
    pub symbol: Option<String>,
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
    pub relocs: Vec<Reloc>,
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

const XMM_BASE: u8 = 32;

fn is_xmm(reg: Gpr) -> bool {
    reg.0 >= XMM_BASE
}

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

fn wide(operand: &Operand) -> bool {
    match &operand.constraint {
        Constraint::Class(class) => *class == Class::Ymm,
        Constraint::Explicit(name) => name.starts_with("ymm"),
    }
}

fn vec_reg_by_name(name: &str) -> Option<(u8, u16)> {
    let (digits, bits) = if let Some(digits) = name.strip_prefix("xmm") {
        (digits, 128)
    } else if let Some(digits) = name.strip_prefix("ymm") {
        (digits, 256)
    } else if let Some(digits) = name.strip_prefix("zmm") {
        (digits, 512)
    } else {
        return None;
    };
    let number = digits.parse::<u8>().ok()?;
    (number < 32).then_some((number, bits))
}

pub fn assign(block: &Block) -> Result<Vec<Option<Gpr>>, AsmError> {
    if block.operands.len() > OPERANDS_MAX {
        return Err(AsmError::Unsupported(format!("{} operands", block.operands.len())));
    }
    let mut taken: Vec<Gpr> = Vec::new();
    let mut assigned: Vec<Option<Gpr>> = vec![None; block.operands.len()];
    for (index, operand) in block.operands.iter().enumerate() {
        if let Constraint::Explicit(name) = &operand.constraint {
            if let Some((number, bits)) = vec_reg_by_name(name) {
                if bits == 512 && (operand.input || !operand.clobber_only) {
                    return Err(AsmError::Unsupported(format!("register {name}")));
                }
                taken.push(Gpr(XMM_BASE + number));
                assigned[index] = Some(Gpr(XMM_BASE + number));
                continue;
            }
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
        if operand.constant.is_some() || operand.symbol.is_some() {
            continue;
        }
        let pick = if matches!(class, Class::Xmm | Class::Ymm) {
            (0..16).map(|number| Gpr(XMM_BASE + number)).find(|reg| !taken.contains(reg))
        } else {
            CLASS_ORDER
                .iter()
                .find(|gpr| !taken.contains(gpr) && (class != Class::RegAbcd || [RAX, RBX, RCX, RDX].contains(gpr)))
                .copied()
        };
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
                if let Some(symbol) = &spec.symbol {
                    text.push_str(symbol);
                    continue;
                }
                let Some(gpr) = assigned[*operand] else {
                    return Err(AsmError::Syntax(format!("operand {operand} has no register")));
                };
                if is_xmm(gpr) {
                    let prefix = match modifier {
                        None => {
                            if wide(spec) {
                                'y'
                            } else {
                                'x'
                            }
                        }
                        Some('x') => 'x',
                        Some('y') => 'y',
                        Some('z') => 'z',
                        Some(other) => return Err(AsmError::Unsupported(format!("vector modifier {other}"))),
                    };
                    if block.att_syntax {
                        text.push('%');
                    }
                    text.push_str(&format!("{prefix}mm{}", gpr.0 - XMM_BASE));
                    continue;
                }
                let byte_class = spec.constraint == Constraint::Class(Class::RegByte);
                let bytes = match modifier {
                    None if byte_class => 1,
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

pub fn assemble_naked(block: &Block) -> Result<Helper, AsmError> {
    if let Some(operand) = block
        .operands
        .iter()
        .find(|operand| operand.constant.is_none() && operand.symbol.is_none())
    {
        return Err(AsmError::Unsupported(format!("naked operand {operand:?}")));
    }
    let assigned = vec![None; block.operands.len()];
    let text = render(block, &assigned)?;
    let symbols: Vec<String> = block.operands.iter().filter_map(|operand| operand.symbol.clone()).collect();
    let (code, relocs) = assemble(&text, block.att_syntax, &symbols)?;
    Ok(Helper { code, relocs })
}

pub fn assemble_global_block(block: &Block, macho: bool) -> Result<GlobalAsm, AsmError> {
    if let Some(operand) = block
        .operands
        .iter()
        .find(|operand| operand.constant.is_none() && operand.symbol.is_none())
    {
        return Err(AsmError::Unsupported(format!("global_asm operand {operand:?}")));
    }
    let assigned = vec![None; block.operands.len()];
    let text = render(block, &assigned)?;
    let symbols: Vec<String> = block.operands.iter().filter_map(|operand| operand.symbol.clone()).collect();
    assemble_global(&text, block.att_syntax, &symbols, macho)
}

pub fn assemble_helper(block: &Block) -> Result<Helper, AsmError> {
    let assigned = assign(block)?;
    let text = render(block, &assigned)?;
    let symbols: Vec<String> = block.operands.iter().filter_map(|operand| operand.symbol.clone()).collect();
    let (body, body_relocs) = assemble(&text, block.att_syntax, &symbols)?;
    let mut asm = Asm::new();
    for gpr in CALLEE_SAVED {
        asm.push(gpr.0);
    }
    asm.push(RSI.0);
    asm.push(RDI.0);
    let slot = |index: usize| (index * SLOT_BYTES) as i32;
    asm.mov_load(RAX.0, RSP.0, 0)?;
    for (index, operand) in block.operands.iter().enumerate() {
        if !operand.input || operand.constant.is_some() {
            continue;
        }
        let reg = assigned[index].ok_or_else(|| AsmError::Registers(format!("input {index}")))?;
        if is_xmm(reg) {
            let num = reg.0 - XMM_BASE;
            if num >= 16 {
                asm.evex_vec_move(false, wide(operand), num, RAX.0, slot(index))?;
            } else if wide(operand) {
                asm.ymm_move(false, num, RAX.0, slot(index))?;
            } else {
                asm.vec_move(0x6f, num, RAX.0, slot(index))?;
            }
        }
    }
    for (index, operand) in block.operands.iter().enumerate() {
        if !operand.input || operand.constant.is_some() {
            continue;
        }
        let gpr = assigned[index].ok_or_else(|| AsmError::Registers(format!("input {index}")))?;
        if is_xmm(gpr) {
            continue;
        }
        asm.mov_load(gpr.0, RSP.0, 0)?;
        asm.mov_load(gpr.0, gpr.0, slot(index))?;
    }
    let body_start = asm.out.len();
    asm.out.extend_from_slice(&body);
    let relocs: Vec<Reloc> = body_relocs
        .into_iter()
        .map(|reloc| Reloc {
            offset: reloc.offset + body_start,
            ..reloc
        })
        .collect();
    if block.noreturn {
        asm.out.extend_from_slice(&[0x0f, 0x0b]);
        return Ok(Helper { code: asm.out, relocs });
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
    let gpr_outputs: Vec<(usize, Gpr)> = outputs.iter().copied().filter(|(_, reg)| !is_xmm(*reg)).collect();
    let xmm_outputs: Vec<(usize, Gpr)> = outputs.iter().copied().filter(|(_, reg)| is_xmm(*reg)).collect();
    for (_, gpr) in &gpr_outputs {
        asm.push(gpr.0);
    }
    let count = gpr_outputs.len();
    asm.mov_load(RAX.0, RSP.0, (count * 8 + 8) as i32)?;
    for (position, (index, _)) in gpr_outputs.iter().enumerate() {
        let stack = ((count - 1 - position) * 8) as i32;
        asm.mov_load(RCX.0, RSP.0, stack)?;
        asm.mov_store(RAX.0, slot(*index), RCX.0)?;
    }
    for (index, reg) in &xmm_outputs {
        let num = reg.0 - XMM_BASE;
        if num >= 16 {
            asm.evex_vec_move(true, wide(&block.operands[*index]), num, RAX.0, slot(*index))?;
        } else if wide(&block.operands[*index]) {
            asm.ymm_move(true, num, RAX.0, slot(*index))?;
        } else {
            asm.vec_move(0x7f, num, RAX.0, slot(*index))?;
        }
    }
    asm.add_rsp((count * 8 + 16) as i32)?;
    for gpr in CALLEE_SAVED.iter().rev() {
        asm.pop(gpr.0);
    }
    asm.out.push(0xc3);
    Ok(Helper { code: asm.out, relocs })
}
