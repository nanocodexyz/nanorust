use crate::x86::const_expr;
use crate::{AsmError, CODE_BYTES_MAX, LABELS_MAX, Reloc, RelocKind};

pub const ZR: u8 = 31;
pub const VEC_BASE: u8 = 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arr {
    pub lanes: u8,
    pub bits: u8,
}

impl Arr {
    fn q(self) -> u32 {
        u32::from(u32::from(self.lanes) * u32::from(self.bits) == 128)
    }

    fn size(self) -> u32 {
        match self.bits {
            8 => 0,
            16 => 1,
            32 => 2,
            64 => 3,
            _ => 4,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ShiftKind {
    Lsl,
    Lsr,
    Asr,
    Ror,
    Msl,
    Uxtw,
    Sxtw,
    Uxtx,
    Sxtx,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Arg {
    Gpr {
        num: u8,
        wide: bool,
    },
    Sp {
        wide: bool,
    },
    Fp {
        num: u8,
        bytes: u8,
    },
    Vec {
        num: u8,
        arr: Arr,
    },
    Elem {
        num: u8,
        bits: u8,
        index: u8,
    },
    List {
        first: u8,
        count: u8,
        arr: Arr,
    },
    Imm(i64),
    Mem {
        base: u8,
        offset: i64,
        pre: bool,
        index: Option<(u8, bool, ShiftKind, u8)>,
        lo12: Option<String>,
    },
    Shift(ShiftKind, u8),
    Lo12(String),
    Word(String),
}

struct Fixup {
    at: usize,
    kind: Branch,
    label: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Branch {
    Imm26,
    Imm19,
    Imm14,
    Adr,
}

pub struct Asm {
    pub out: Vec<u8>,
    labels: Vec<(String, usize)>,
    fixups: Vec<Fixup>,
    symbols: Vec<String>,
    relocs: Vec<Reloc>,
}

fn unsupported(line: &str) -> AsmError {
    AsmError::Unsupported(format!("instruction '{line}'"))
}

fn condition(name: &str) -> Option<u32> {
    Some(match name {
        "eq" => 0,
        "ne" => 1,
        "cs" | "hs" => 2,
        "cc" | "lo" => 3,
        "mi" => 4,
        "pl" => 5,
        "vs" => 6,
        "vc" => 7,
        "hi" => 8,
        "ls" => 9,
        "ge" => 10,
        "lt" => 11,
        "gt" => 12,
        "le" => 13,
        "al" => 14,
        "nv" => 15,
        _ => return None,
    })
}

fn shift_kind(name: &str) -> Option<ShiftKind> {
    Some(match name {
        "lsl" => ShiftKind::Lsl,
        "lsr" => ShiftKind::Lsr,
        "asr" => ShiftKind::Asr,
        "ror" => ShiftKind::Ror,
        "msl" => ShiftKind::Msl,
        "uxtw" => ShiftKind::Uxtw,
        "sxtw" => ShiftKind::Sxtw,
        "uxtx" => ShiftKind::Uxtx,
        "sxtx" => ShiftKind::Sxtx,
        _ => return None,
    })
}

fn number_suffix(text: &str, prefix: &str, max: u8) -> Option<u8> {
    let digits = text.strip_prefix(prefix)?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let value = digits.parse::<u8>().ok()?;
    (value <= max).then_some(value)
}

fn arrangement(text: &str) -> Option<Arr> {
    let (lanes, bits) = match text {
        "8b" => (8, 8),
        "16b" => (16, 8),
        "4h" => (4, 16),
        "8h" => (8, 16),
        "2s" => (2, 32),
        "4s" => (4, 32),
        "1d" => (1, 64),
        "2d" => (2, 64),
        "1q" => (1, 128),
        _ => return None,
    };
    Some(Arr { lanes, bits })
}

fn register(text: &str) -> Option<Arg> {
    register_with_arr(text, None)
}

fn register_with_arr(text: &str, default_arr: Option<Arr>) -> Option<Arg> {
    let text = text.trim();
    match text {
        "xzr" => return Some(Arg::Gpr { num: ZR, wide: true }),
        "wzr" => return Some(Arg::Gpr { num: ZR, wide: false }),
        "sp" => return Some(Arg::Sp { wide: true }),
        "wsp" => return Some(Arg::Sp { wide: false }),
        "lr" => return Some(Arg::Gpr { num: 30, wide: true }),
        "fp" => return Some(Arg::Gpr { num: 29, wide: true }),
        _ => {}
    }
    if let Some(num) = number_suffix(text, "x", 30) {
        return Some(Arg::Gpr { num, wide: true });
    }
    if let Some(num) = number_suffix(text, "w", 30) {
        return Some(Arg::Gpr { num, wide: false });
    }
    for (prefix, bytes) in [("b", 1u8), ("h", 2), ("s", 4), ("d", 8), ("q", 16)] {
        if let Some(num) = number_suffix(text, prefix, 31) {
            return Some(Arg::Fp { num, bytes });
        }
    }
    let rest = text.strip_prefix('v')?;
    let Some((num_text, tail)) = rest.split_once('.') else {
        let arr = default_arr?;
        let num = number_suffix(text, "v", 31)?;
        return Some(Arg::Vec { num, arr });
    };
    let num = number_suffix(&format!("v{}", num_text.trim()), "v", 31)?;
    let tail = tail.trim();
    if let Some(arr) = arrangement(tail) {
        return Some(Arg::Vec { num, arr });
    }
    let (kind, index) = tail.split_once('[')?;
    let index = index.strip_suffix(']')?.trim().parse::<u8>().ok()?;
    let bits = match kind.trim() {
        "b" => 8,
        "h" => 16,
        "s" => 32,
        "d" => 64,
        _ => return None,
    };
    Some(Arg::Elem { num, bits, index })
}

fn split_args(text: &str) -> Vec<String> {
    let mut args = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => depth -= 1,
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

fn immediate(text: &str) -> Result<i64, AsmError> {
    let text = text.trim();
    let text = text.strip_prefix('#').unwrap_or(text).trim();
    const_expr(text)
}

fn parse_mem(inner: &str, pre: bool) -> Result<Arg, AsmError> {
    let parts = split_args(inner);
    let base = match parts.first().and_then(|part| register(part)) {
        Some(Arg::Gpr { num, wide: true }) if num != ZR => num,
        Some(Arg::Sp { wide: true }) => ZR,
        _ => return Err(AsmError::Syntax(format!("address [{inner}]"))),
    };
    let mut offset = 0;
    let mut index = None;
    let mut lo12 = None;
    match parts.get(1).map(String::as_str) {
        None => {}
        Some(part) if part.starts_with(":lo12:") || part.starts_with("#:lo12:") => {
            lo12 = Some(part.trim_start_matches('#').trim_start_matches(":lo12:").trim().to_string());
        }
        Some(part) => match register(part) {
            Some(Arg::Gpr { num, wide }) => {
                let (kind, amount) = match parts.get(2) {
                    Some(extend) => {
                        let (name, amount) = extend.split_once(char::is_whitespace).unwrap_or((extend.as_str(), "#0"));
                        let kind = shift_kind(name).ok_or_else(|| AsmError::Syntax(format!("extend {extend}")))?;
                        (kind, immediate(amount)? as u8)
                    }
                    None => (if wide { ShiftKind::Lsl } else { ShiftKind::Uxtw }, 0),
                };
                index = Some((num, wide, kind, amount));
            }
            Some(_) => return Err(AsmError::Syntax(format!("address [{inner}]"))),
            None => offset = immediate(part)?,
        },
    }
    Ok(Arg::Mem {
        base,
        offset,
        pre,
        index,
        lo12,
    })
}

fn split_mnemonic_arr(mnemonic: &str) -> (String, Option<Arr>) {
    if let Some((base, suffix)) = mnemonic.rsplit_once('.')
        && let Some(arr) = arrangement(suffix)
    {
        return (base.to_string(), Some(arr));
    }
    (mnemonic.to_string(), None)
}

fn parse_arg(raw: &str, default_arr: Option<Arr>) -> Result<Arg, AsmError> {
    let lower = raw.trim().to_ascii_lowercase();
    let text = lower.as_str();
    if let Some(rest) = text.strip_prefix('[') {
        let (inner, pre) = match rest.strip_suffix('!') {
            Some(rest) => (rest.trim_end().strip_suffix(']'), true),
            None => (rest.strip_suffix(']'), false),
        };
        let inner = inner.ok_or_else(|| AsmError::Syntax(format!("operand {raw}")))?;
        let original = &raw.trim()[1..1 + inner.len()];
        let _ = original;
        return parse_mem(inner, pre).map(|arg| match arg {
            Arg::Mem {
                base,
                offset,
                pre,
                index,
                lo12,
            } => Arg::Mem {
                base,
                offset,
                pre,
                index,
                lo12: lo12.map(|_| {
                    let raw_inner = &raw.trim()[1..];
                    raw_inner
                        .split(":lo12:")
                        .nth(1)
                        .unwrap_or("")
                        .trim_end_matches(['!', ']', ' '])
                        .trim()
                        .to_string()
                }),
            },
            other => other,
        });
    }
    if let Some(after_open) = text.strip_prefix('{') {
        let Some((inner, trailing)) = after_open.split_once('}') else {
            return Err(AsmError::Syntax(format!("operand {raw}")));
        };
        let list_arr = match trailing.trim() {
            "" => default_arr,
            rest => match rest.strip_prefix('.').and_then(arrangement) {
                Some(arr) => Some(arr),
                None => return Err(AsmError::Syntax(format!("register list {raw}"))),
            },
        };
        let inner = inner.trim();
        let mut regs = Vec::new();
        for part in inner.split(',') {
            let part = part.trim();
            if let Some((low, high)) = part.split_once('-') {
                let (Some(Arg::Vec { num: a, arr }), Some(Arg::Vec { num: b, arr: arr2 })) =
                    (register_with_arr(low.trim(), list_arr), register_with_arr(high.trim(), list_arr))
                else {
                    return Err(AsmError::Syntax(format!("register list {raw}")));
                };
                if arr != arr2 {
                    return Err(AsmError::Syntax(format!("register list {raw}")));
                }
                let mut n = a;
                loop {
                    regs.push((n, arr));
                    if n == b {
                        break;
                    }
                    n = (n + 1) % 32;
                }
                continue;
            }
            match register_with_arr(part, list_arr) {
                Some(Arg::Vec { num, arr }) => regs.push((num, arr)),
                _ => return Err(AsmError::Syntax(format!("register list {raw}"))),
            }
        }
        let Some(&(first, arr)) = regs.first() else {
            return Err(AsmError::Syntax(format!("register list {raw}")));
        };
        for (position, (num, other)) in regs.iter().enumerate() {
            if *other != arr || *num != (first + position as u8) % 32 {
                return Err(AsmError::Syntax(format!("register list {raw}")));
            }
        }
        if regs.len() > 4 {
            return Err(AsmError::Syntax(format!("register list {raw}")));
        }
        return Ok(Arg::List {
            first,
            count: regs.len() as u8,
            arr,
        });
    }
    if let Some(symbol) = text.strip_prefix(":lo12:").or_else(|| text.strip_prefix("#:lo12:")) {
        let _ = symbol;
        let original = raw.trim().trim_start_matches('#');
        return Ok(Arg::Lo12(original[":lo12:".len()..].trim().to_string()));
    }
    if text.strip_prefix('#').unwrap_or(text).trim() == "0.0" {
        return Ok(Arg::Imm(0));
    }
    if text.starts_with('#') {
        return Ok(Arg::Imm(immediate(text)?));
    }
    if let Some(arg) = register_with_arr(text, default_arr) {
        return Ok(arg);
    }
    if let Some((name, amount)) = text.split_once(char::is_whitespace)
        && let Some(kind) = shift_kind(name)
    {
        return Ok(Arg::Shift(kind, immediate(amount)? as u8));
    }
    if let Some(kind) = shift_kind(text) {
        return Ok(Arg::Shift(kind, 0));
    }
    if text.starts_with(|c: char| c.is_ascii_digit() || c == '-' || c == '(')
        && let Ok(value) = const_expr(text)
    {
        return Ok(Arg::Imm(value));
    }
    Ok(Arg::Word(raw.trim().to_string()))
}

fn bitmask(imm: u64, wide: bool) -> Option<(u32, u32, u32)> {
    let value = if wide {
        imm
    } else {
        if imm >> 32 != 0 {
            return None;
        }
        imm | (imm << 32)
    };
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut element = 64u32;
    while element > 2 {
        let half = element / 2;
        let mask = (1u64 << half) - 1;
        if value & mask != (value >> half) & mask {
            break;
        }
        element = half;
    }
    let mask = if element == 64 { u64::MAX } else { (1u64 << element) - 1 };
    let pattern = value & mask;
    let ones = pattern.count_ones();
    let low = (1u64 << ones) - 1;
    for rotation in 0..element {
        let rotated = if rotation == 0 {
            low
        } else {
            ((low >> rotation) | (low << (element - rotation))) & mask
        };
        if rotated == pattern {
            let n = u32::from(element == 64);
            let imms = (!((element << 1) - 1) & 0x3f) | (ones - 1);
            return Some((n, rotation, imms));
        }
    }
    None
}

impl Default for Asm {
    fn default() -> Asm {
        Asm::new()
    }
}

impl Asm {
    pub fn new() -> Asm {
        Asm {
            out: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            symbols: Vec::new(),
            relocs: Vec::new(),
        }
    }

    pub fn word(&mut self, word: u32) {
        self.out.extend_from_slice(&word.to_le_bytes());
    }

    fn reloc(&mut self, kind: RelocKind, symbol: &str, line: &str) -> Result<(), AsmError> {
        if !self.symbols.iter().any(|known| known == symbol) {
            return Err(AsmError::Unsupported(format!("symbol {symbol} in '{line}'")));
        }
        self.relocs.push(Reloc {
            offset: self.out.len(),
            symbol: symbol.to_string(),
            addend: 0,
            kind,
        });
        Ok(())
    }

    fn branch(&mut self, word: u32, kind: Branch, label: &str, line: &str) -> Result<(), AsmError> {
        let label: String = label.chars().filter(|c| !c.is_whitespace()).collect();
        if label.is_empty() {
            return Err(unsupported(line));
        }
        self.fixups.push(Fixup {
            at: self.out.len(),
            kind,
            label,
        });
        self.word(word);
        Ok(())
    }

    pub fn ldst_unsigned(&mut self, load: bool, bytes: u8, vector: bool, rt: u8, base: u8, offset: i64) -> Result<(), AsmError> {
        let (size, opc) = ldst_size_opc(load, bytes, vector, false);
        let scale = i64::from(bytes);
        if offset < 0 || offset % scale != 0 || offset / scale > 4095 {
            return Err(AsmError::Unsupported(format!("offset {offset}")));
        }
        self.word(
            0x3900_0000
                | size << 30
                | u32::from(vector) << 26
                | opc << 22
                | ((offset / scale) as u32) << 10
                | u32::from(base) << 5
                | u32::from(rt),
        );
        Ok(())
    }

    fn pair(&mut self, pair: Pair) -> Result<(), AsmError> {
        let Pair {
            load,
            bytes,
            vector,
            mode,
            rt,
            rt2,
            base,
            offset,
        } = pair;
        let opc = match (vector, bytes) {
            (false, 4) | (true, 4) => 0,
            (false, 8) => 2,
            (true, 8) => 1,
            (true, 16) => 2,
            _ => return Err(AsmError::Unsupported(format!("pair of {bytes}-byte registers"))),
        };
        let scale = if nanorust_sim_core::armed(nanorust_sim_core::Canary::AsmA64PairScale) && bytes == 16 {
            8
        } else {
            i64::from(bytes)
        };
        if offset % scale != 0 || !(-64..64).contains(&(offset / scale)) {
            return Err(AsmError::Unsupported(format!("pair offset {offset}")));
        }
        if load && rt == rt2 {
            return Err(AsmError::Unsupported("load pair into one register".to_string()));
        }
        if mode != 2 && base != 31 && (base == rt || base == rt2) && !vector {
            return Err(AsmError::Unsupported("pair writeback base is also a register".to_string()));
        }
        let imm7 = ((offset / scale) as u32) & 0x7f;
        self.word(
            0x2800_0000
                | opc << 30
                | u32::from(vector) << 26
                | mode << 23
                | u32::from(load) << 22
                | imm7 << 15
                | u32::from(rt2) << 10
                | u32::from(base) << 5
                | u32::from(rt),
        );
        Ok(())
    }
}

struct Pair {
    load: bool,
    bytes: u8,
    vector: bool,
    mode: u32,
    rt: u8,
    rt2: u8,
    base: u8,
    offset: i64,
}

fn ldst_size_opc(load: bool, bytes: u8, vector: bool, signed: bool) -> (u32, u32) {
    let size = match bytes {
        1 | 16 => 0,
        2 => 1,
        4 => 2,
        _ => 3,
    };
    let opc = match (vector, bytes, load, signed) {
        (true, 16, true, _) => 3,
        (true, 16, false, _) => 2,
        (_, _, false, _) => 0,
        (_, _, true, false) => 1,
        (_, _, true, true) => 2,
    };
    (size, opc)
}

fn gpr(arg: &Arg) -> Option<(u32, bool)> {
    match arg {
        Arg::Gpr { num, wide } => Some((u32::from(*num), *wide)),
        _ => None,
    }
}

fn gpr_or_sp(arg: &Arg) -> Option<(u32, bool, bool)> {
    match arg {
        Arg::Gpr { num, wide } => Some((u32::from(*num), *wide, false)),
        Arg::Sp { wide } => Some((31, *wide, true)),
        _ => None,
    }
}

fn shift_bits(kind: ShiftKind) -> Option<u32> {
    Some(match kind {
        ShiftKind::Lsl => 0,
        ShiftKind::Lsr => 1,
        ShiftKind::Asr => 2,
        ShiftKind::Ror => 3,
        _ => return None,
    })
}

fn add_sub(asm: &mut Asm, sub: bool, set: bool, rd: &Arg, rn: &Arg, rest: &[Arg], line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (d, wide, d_sp) = gpr_or_sp(rd).ok_or_else(err)?;
    let (n, wide_n, n_sp) = gpr_or_sp(rn).ok_or_else(err)?;
    if wide != wide_n || (set && d_sp) {
        return Err(err());
    }
    let sf = u32::from(wide);
    let sp_slots_hold_zr = (n == 31 && !n_sp) || (!set && d == 31 && !d_sp);
    match rest {
        [Arg::Imm(_)] | [Arg::Imm(_), _] | [Arg::Lo12(_)] if sp_slots_hold_zr => return Err(err()),
        [Arg::Imm(value)] | [Arg::Imm(value), Arg::Shift(ShiftKind::Lsl, 0 | 12)] => {
            let shifted = matches!(rest, [_, Arg::Shift(_, 12)]);
            let (mut op, mut value) = (u32::from(sub), *value);
            if value < 0 && !shifted && !(value == i64::MIN) {
                op ^= 1;
                value = -value;
            }
            let (imm, sh) = if shifted {
                (value, 1)
            } else if value < 4096 {
                (value, 0)
            } else if value % 4096 == 0 && value >> 12 < 4096 {
                (value >> 12, 1)
            } else {
                return Err(err());
            };
            if !(0..4096).contains(&imm) {
                return Err(err());
            }
            asm.word(sf << 31 | op << 30 | u32::from(set) << 29 | 0x1100_0000 | sh << 22 | (imm as u32) << 10 | n << 5 | d);
        }
        [Arg::Lo12(symbol)] => {
            asm.reloc(RelocKind::A64AddLo12, symbol, line)?;
            asm.word(sf << 31 | u32::from(sub) << 30 | u32::from(set) << 29 | 0x1100_0000 | n << 5 | d);
        }
        [rm, tail @ ..] => {
            let (m, wide_m) = gpr(rm).ok_or_else(err)?;
            let (kind, amount) = match tail {
                [] => (ShiftKind::Lsl, 0),
                [Arg::Shift(kind, amount)] => (*kind, *amount),
                _ => return Err(err()),
            };
            if d_sp || n_sp || !matches!(kind, ShiftKind::Lsl | ShiftKind::Lsr | ShiftKind::Asr) {
                if sp_slots_hold_zr {
                    return Err(err());
                }
                let option = match (kind, wide_m) {
                    (ShiftKind::Lsl, true) | (ShiftKind::Uxtx, true) => 3,
                    (ShiftKind::Lsl, false) | (ShiftKind::Uxtw, false) => 2,
                    (ShiftKind::Sxtw, false) => 6,
                    (ShiftKind::Sxtx, true) => 7,
                    _ => return Err(err()),
                };
                if amount > 4 {
                    return Err(err());
                }
                asm.word(
                    sf << 31
                        | u32::from(sub) << 30
                        | u32::from(set) << 29
                        | 0x0b20_0000
                        | m << 16
                        | option << 13
                        | u32::from(amount) << 10
                        | n << 5
                        | d,
                );
            } else {
                if wide_m != wide {
                    return Err(err());
                }
                let shift = shift_bits(kind).ok_or_else(err)?;
                asm.word(
                    sf << 31
                        | u32::from(sub) << 30
                        | u32::from(set) << 29
                        | 0x0b00_0000
                        | shift << 22
                        | m << 16
                        | u32::from(amount) << 10
                        | n << 5
                        | d,
                );
            }
        }
        _ => return Err(err()),
    }
    Ok(())
}

fn logical(asm: &mut Asm, opc: u32, invert: bool, rd: &Arg, rn: &Arg, rest: &[Arg], line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (n, wide) = gpr(rn).ok_or_else(err)?;
    let sf = u32::from(wide);
    match rest {
        [Arg::Imm(value)] => {
            let (d, wide_d, _) = gpr_or_sp(rd).ok_or_else(err)?;
            if wide_d != wide || (opc == 3 && matches!(rd, Arg::Sp { .. })) || (opc != 3 && matches!(rd, Arg::Gpr { num: ZR, .. })) {
                return Err(err());
            }
            let mut value = *value as u64;
            if !wide {
                value &= 0xffff_ffff;
            }
            if invert {
                value = !value;
                if !wide {
                    value &= 0xffff_ffff;
                }
            }
            let (nbit, immr, imms) = bitmask(value, wide).ok_or_else(err)?;
            asm.word(sf << 31 | opc << 29 | 0x1200_0000 | nbit << 22 | immr << 16 | imms << 10 | n << 5 | d);
        }
        [rm, tail @ ..] => {
            let (d, wide_d) = gpr(rd).ok_or_else(err)?;
            let (m, wide_m) = gpr(rm).ok_or_else(err)?;
            if wide_d != wide || wide_m != wide {
                return Err(err());
            }
            let (shift, amount) = match tail {
                [] => (0, 0),
                [Arg::Shift(kind, amount)] => (shift_bits(*kind).ok_or_else(err)?, u32::from(*amount)),
                _ => return Err(err()),
            };
            asm.word(sf << 31 | opc << 29 | 0x0a00_0000 | shift << 22 | u32::from(invert) << 21 | m << 16 | amount << 10 | n << 5 | d);
        }
        _ => return Err(err()),
    }
    Ok(())
}

fn move_wide(asm: &mut Asm, opc: u32, rd: &Arg, rest: &[Arg], line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (d, wide) = gpr(rd).ok_or_else(err)?;
    let (value, shift) = match rest {
        [Arg::Imm(value)] => (*value, 0),
        [Arg::Imm(value), Arg::Shift(ShiftKind::Lsl, amount)] => (*value, *amount),
        _ => return Err(err()),
    };
    if !(0..=0xffff).contains(&value) || shift % 16 != 0 || (!wide && shift > 16) || shift > 48 {
        return Err(err());
    }
    asm.word(u32::from(wide) << 31 | opc << 29 | 0x1280_0000 | u32::from(shift / 16) << 21 | (value as u32) << 5 | d);
    Ok(())
}

fn mov_immediate(asm: &mut Asm, rd: &Arg, value: i64, line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (d, wide, sp) = gpr_or_sp(rd).ok_or_else(err)?;
    let width = if wide { 64 } else { 32 };
    let mask = if wide { u64::MAX } else { 0xffff_ffff };
    if !wide && !(-(1i64 << 31)..=0xffff_ffff).contains(&value) {
        return Err(err());
    }
    let bits = value as u64 & mask;
    if !sp {
        for hw in 0..width / 16 {
            if bits & !(0xffffu64 << (16 * hw)) == 0 {
                asm.word(u32::from(wide) << 31 | 2 << 29 | 0x1280_0000 | hw << 21 | ((bits >> (16 * hw)) as u32 & 0xffff) << 5 | d);
                return Ok(());
            }
        }
        let inverted = !bits & mask;
        for hw in 0..width / 16 {
            if inverted & !(0xffffu64 << (16 * hw)) == 0 {
                if !wide && inverted >> (16 * hw) & 0xffff == 0xffff {
                    continue;
                }
                asm.word(u32::from(wide) << 31 | 0x1280_0000 | hw << 21 | ((inverted >> (16 * hw)) as u32 & 0xffff) << 5 | d);
                return Ok(());
            }
        }
    }
    if d == 31 && !sp {
        return Err(err());
    }
    let (n, immr, imms) = bitmask(bits, wide).ok_or_else(err)?;
    asm.word(u32::from(wide) << 31 | 1 << 29 | 0x1200_0000 | n << 22 | immr << 16 | imms << 10 | 31 << 5 | d);
    Ok(())
}

fn bitfield(asm: &mut Asm, opc: u32, rd: &Arg, rn: &Arg, immr: u32, imms: u32, line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (d, wide) = gpr(rd).ok_or_else(err)?;
    let (n, wide_n) = gpr(rn).ok_or_else(err)?;
    let width = if wide { 64 } else { 32 };
    if wide != wide_n || immr >= width || imms >= width {
        return Err(err());
    }
    let sf = u32::from(wide);
    asm.word(sf << 31 | opc << 29 | 0x1300_0000 | sf << 22 | immr << 16 | imms << 10 | n << 5 | d);
    Ok(())
}

fn three_gpr(args: &[Arg], line: &str) -> Result<(u32, u32, u32, bool), AsmError> {
    let err = || unsupported(line);
    let [rd, rn, rm] = args else {
        return Err(err());
    };
    let (d, wide) = gpr(rd).ok_or_else(err)?;
    let (n, wide_n) = gpr(rn).ok_or_else(err)?;
    let (m, wide_m) = gpr(rm).ok_or_else(err)?;
    if wide != wide_n || wide != wide_m {
        return Err(err());
    }
    Ok((d, n, m, wide))
}

fn invert_condition(cond: u32) -> u32 {
    cond ^ 1
}

fn cond_arg(arg: &Arg, line: &str) -> Result<u32, AsmError> {
    match arg {
        Arg::Word(word) => condition(&word.to_ascii_lowercase()).ok_or_else(|| unsupported(line)),
        _ => Err(unsupported(line)),
    }
}

fn load_store(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let err = || unsupported(line);
    let (load, bytes_override, signed, unscaled) = match mnemonic {
        "ldr" => (true, None, false, false),
        "str" => (false, None, false, false),
        "ldur" => (true, None, false, true),
        "stur" => (false, None, false, true),
        "ldrb" => (true, Some(1), false, false),
        "strb" => (false, Some(1), false, false),
        "ldurb" => (true, Some(1), false, true),
        "sturb" => (false, Some(1), false, true),
        "ldrh" => (true, Some(2), false, false),
        "strh" => (false, Some(2), false, false),
        "ldurh" => (true, Some(2), false, true),
        "sturh" => (false, Some(2), false, true),
        "ldrsw" => (true, Some(4), true, false),
        "ldrsb" => (true, Some(1), true, false),
        "ldrsh" => (true, Some(2), true, false),
        _ => return Ok(false),
    };
    let (rt, bytes, vector, wide) = match &args[..1.min(args.len())] {
        [Arg::Gpr { num, wide }] => (*num, bytes_override.unwrap_or(if *wide { 8 } else { 4 }), false, *wide),
        [Arg::Fp { num, bytes }] if bytes_override.is_none() => (*num, *bytes, true, false),
        _ => return Err(err()),
    };
    let (mut size, mut opc) = ldst_size_opc(load, bytes, vector, signed);
    if signed {
        opc = if wide { 2 } else { 3 };
        size = match bytes {
            1 => 0,
            2 => 1,
            _ => 2,
        };
    }
    let v = u32::from(vector);
    let (base, offset, pre, index, lo12, post) = match &args[1..] {
        [
            Arg::Mem {
                base,
                offset,
                pre,
                index,
                lo12,
            },
        ] => (*base, *offset, *pre, *index, lo12.clone(), None),
        [
            Arg::Mem {
                base,
                offset: 0,
                pre: false,
                index: None,
                lo12: None,
            },
            Arg::Imm(post),
        ] => (*base, 0, false, None, None, Some(*post)),
        _ => return Err(err()),
    };
    let head = size << 30 | v << 26 | opc << 22 | u32::from(base) << 5 | u32::from(rt);
    let scale = i64::from(bytes);
    if let Some(symbol) = lo12 {
        let kind = match bytes {
            1 => RelocKind::A64Ldst8Lo12,
            2 => RelocKind::A64Ldst16Lo12,
            4 => RelocKind::A64Ldst32Lo12,
            8 => RelocKind::A64Ldst64Lo12,
            _ => RelocKind::A64Ldst128Lo12,
        };
        asm.reloc(kind, &symbol, line)?;
        asm.word(0x3900_0000 | head);
        return Ok(true);
    }
    if let Some((m, wide_m, kind, amount)) = index {
        let option = match (kind, wide_m) {
            (ShiftKind::Lsl, true) | (ShiftKind::Uxtx, true) => 3,
            (ShiftKind::Uxtw, false) => 2,
            (ShiftKind::Sxtw, false) => 6,
            (ShiftKind::Sxtx, true) => 7,
            _ => return Err(err()),
        };
        let shift = u32::from(amount != 0);
        if amount != 0 && i64::from(1u32 << amount) != scale {
            return Err(err());
        }
        asm.word(0x3820_0800 | head | u32::from(m) << 16 | option << 13 | shift << 12);
        return Ok(true);
    }
    let imm9 = |value: i64| -> Result<u32, AsmError> {
        if (-256..256).contains(&value) {
            Ok((value as u32) & 0x1ff)
        } else {
            Err(err())
        }
    };
    if (post.is_some() || pre) && !vector && base == rt && base != 31 {
        return Err(AsmError::Unsupported(format!("writeback base is also the register in '{line}'")));
    }
    if let Some(post) = post {
        asm.word(0x3800_0400 | head | imm9(post)? << 12);
    } else if pre {
        asm.word(0x3800_0c00 | head | imm9(offset)? << 12);
    } else if !unscaled && offset >= 0 && offset % scale == 0 && offset / scale < 4096 {
        asm.word(0x3900_0000 | head | ((offset / scale) as u32) << 10);
    } else {
        asm.word(0x3800_0000 | head | imm9(offset)? << 12);
    }
    Ok(true)
}

fn load_store_pair(asm: &mut Asm, load: bool, args: &[Arg], line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let (rt, rt2, bytes, vector) = match &args[..2.min(args.len())] {
        [Arg::Gpr { num, wide }, Arg::Gpr { num: num2, wide: wide2 }] if wide == wide2 => (*num, *num2, if *wide { 8 } else { 4 }, false),
        [Arg::Fp { num, bytes }, Arg::Fp { num: num2, bytes: bytes2 }] if bytes == bytes2 => (*num, *num2, *bytes, true),
        _ => return Err(err()),
    };
    match &args[2..] {
        [
            Arg::Mem {
                base,
                offset,
                pre,
                index: None,
                lo12: None,
            },
        ] => {
            let mode = if *pre { 3 } else { 2 };
            asm.pair(Pair {
                load,
                bytes,
                vector,
                mode,
                rt,
                rt2,
                base: *base,
                offset: *offset,
            })
        }
        [
            Arg::Mem {
                base,
                offset: 0,
                pre: false,
                index: None,
                lo12: None,
            },
            Arg::Imm(post),
        ] => asm.pair(Pair {
            load,
            bytes,
            vector,
            mode: 1,
            rt,
            rt2,
            base: *base,
            offset: *post,
        }),
        _ => Err(err()),
    }
}

struct Same {
    u: u32,
    opcode: u32,
    size: Option<u32>,
}

fn three_same(mnemonic: &str) -> Option<Same> {
    let (u, opcode, size) = match mnemonic {
        "add" => (0, 0b10000, None),
        "sub" => (1, 0b10000, None),
        "mul" => (0, 0b10011, None),
        "pmul" => (1, 0b10011, Some(0)),
        "mla" => (0, 0b10010, None),
        "mls" => (1, 0b10010, None),
        "and" => (0, 0b00011, Some(0)),
        "bic" => (0, 0b00011, Some(1)),
        "orr" => (0, 0b00011, Some(2)),
        "orn" => (0, 0b00011, Some(3)),
        "eor" => (1, 0b00011, Some(0)),
        "bsl" => (1, 0b00011, Some(1)),
        "bit" => (1, 0b00011, Some(2)),
        "bif" => (1, 0b00011, Some(3)),
        "cmeq" => (1, 0b10001, None),
        "cmtst" => (0, 0b10001, None),
        "cmgt" => (0, 0b00110, None),
        "cmge" => (0, 0b00111, None),
        "cmhi" => (1, 0b00110, None),
        "cmhs" => (1, 0b00111, None),
        "sqdmulh" => (0, 0b10110, None),
        "sqrdmulh" => (1, 0b10110, None),
        "smax" => (0, 0b01100, None),
        "smin" => (0, 0b01101, None),
        "umax" => (1, 0b01100, None),
        "umin" => (1, 0b01101, None),
        "addp" => (0, 0b10111, None),
        "shadd" => (0, 0b00000, None),
        "uhadd" => (1, 0b00000, None),
        "srhadd" => (0, 0b00010, None),
        "urhadd" => (1, 0b00010, None),
        "sqadd" => (0, 0b00001, None),
        "uqadd" => (1, 0b00001, None),
        "sqsub" => (0, 0b00101, None),
        "uqsub" => (1, 0b00101, None),
        "sshl" => (0, 0b01000, None),
        "ushl" => (1, 0b01000, None),
        "sabd" => (0, 0b01110, None),
        "uabd" => (1, 0b01110, None),
        _ => return None,
    };
    Some(Same { u, opcode, size })
}

fn three_different(mnemonic: &str) -> Option<(u32, u32, u32)> {
    let (base, q) = match mnemonic.strip_suffix('2') {
        Some(base) => (base, 1),
        None => (mnemonic, 0),
    };
    let (u, opcode) = match base {
        "saddl" => (0, 0b0000),
        "uaddl" => (1, 0b0000),
        "saddw" => (0, 0b0001),
        "uaddw" => (1, 0b0001),
        "ssubl" => (0, 0b0010),
        "usubl" => (1, 0b0010),
        "smlal" => (0, 0b1000),
        "umlal" => (1, 0b1000),
        "smlsl" => (0, 0b1010),
        "umlsl" => (1, 0b1010),
        "smull" => (0, 0b1100),
        "umull" => (1, 0b1100),
        "pmull" => (0, 0b1110),
        _ => return None,
    };
    Some((u, opcode, q))
}

fn by_element(mnemonic: &str) -> Option<(u32, u32, u32, bool)> {
    let (base, q) = match mnemonic.strip_suffix('2') {
        Some(base) => (base, 1),
        None => (mnemonic, 0),
    };
    let (u, opcode, long) = match base {
        "mul" => (0, 0b1000, false),
        "mla" => (1, 0b0000, false),
        "mls" => (1, 0b0100, false),
        "sqdmulh" => (0, 0b1100, false),
        "sqrdmulh" => (0, 0b1101, false),
        "smull" => (0, 0b1010, true),
        "umull" => (1, 0b1010, true),
        "smlal" => (0, 0b0010, true),
        "umlal" => (1, 0b0010, true),
        "smlsl" => (0, 0b0110, true),
        "umlsl" => (1, 0b0110, true),
        _ => return None,
    };
    Some((u, opcode, q, long))
}

enum MiscSize {
    Any,
    Fixed(u32),
    Narrow,
}

fn two_misc(mnemonic: &str) -> Option<(u32, u32, MiscSize)> {
    Some(match mnemonic {
        "rev64" => (0, 0b00000, MiscSize::Any),
        "rev32" => (1, 0b00000, MiscSize::Any),
        "rev16" => (0, 0b00001, MiscSize::Any),
        "saddlp" => (0, 0b00010, MiscSize::Any),
        "uaddlp" => (1, 0b00010, MiscSize::Any),
        "sadalp" => (0, 0b00110, MiscSize::Any),
        "uadalp" => (1, 0b00110, MiscSize::Any),
        "cls" => (0, 0b00100, MiscSize::Any),
        "clz" => (1, 0b00100, MiscSize::Any),
        "cnt" => (0, 0b00101, MiscSize::Fixed(0)),
        "not" | "mvn" => (1, 0b00101, MiscSize::Fixed(0)),
        "rbit" => (1, 0b00101, MiscSize::Fixed(1)),
        "abs" => (0, 0b01011, MiscSize::Any),
        "neg" => (1, 0b01011, MiscSize::Any),
        "xtn" | "xtn2" => (0, 0b10010, MiscSize::Narrow),
        "sqxtun" | "sqxtun2" => (1, 0b10010, MiscSize::Narrow),
        "sqxtn" | "sqxtn2" => (0, 0b10100, MiscSize::Narrow),
        "uqxtn" | "uqxtn2" => (1, 0b10100, MiscSize::Narrow),
        _ => return None,
    })
}

fn across(mnemonic: &str) -> Option<(u32, u32)> {
    Some(match mnemonic {
        "addv" => (0, 0b11011),
        "saddlv" => (0, 0b00011),
        "uaddlv" => (1, 0b00011),
        "smaxv" => (0, 0b01010),
        "umaxv" => (1, 0b01010),
        "sminv" => (0, 0b11010),
        "uminv" => (1, 0b11010),
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ShiftForm {
    Left,
    Right,
    NarrowRight,
    WidenLeft,
}

fn shift_immediate(mnemonic: &str) -> Option<(u32, u32, ShiftForm)> {
    Some(match mnemonic {
        "shl" => (0, 0b01010, ShiftForm::Left),
        "sli" => (1, 0b01010, ShiftForm::Left),
        "sqshl" => (0, 0b01110, ShiftForm::Left),
        "uqshl" => (1, 0b01110, ShiftForm::Left),
        "sshr" => (0, 0b00000, ShiftForm::Right),
        "ushr" => (1, 0b00000, ShiftForm::Right),
        "ssra" => (0, 0b00010, ShiftForm::Right),
        "usra" => (1, 0b00010, ShiftForm::Right),
        "srshr" => (0, 0b00100, ShiftForm::Right),
        "urshr" => (1, 0b00100, ShiftForm::Right),
        "srsra" => (0, 0b00110, ShiftForm::Right),
        "ursra" => (1, 0b00110, ShiftForm::Right),
        "sri" => (1, 0b01000, ShiftForm::Right),
        "shrn" | "shrn2" => (0, 0b10000, ShiftForm::NarrowRight),
        "rshrn" | "rshrn2" => (0, 0b10001, ShiftForm::NarrowRight),
        "sshll" | "sshll2" => (0, 0b10100, ShiftForm::WidenLeft),
        "ushll" | "ushll2" => (1, 0b10100, ShiftForm::WidenLeft),
        _ => return None,
    })
}

fn permute(mnemonic: &str) -> Option<u32> {
    Some(match mnemonic {
        "uzp1" => 0b001,
        "trn1" => 0b010,
        "zip1" => 0b011,
        "uzp2" => 0b101,
        "trn2" => 0b110,
        "zip2" => 0b111,
        _ => return None,
    })
}

fn element_imm5(bits: u8, index: u8) -> Option<u32> {
    let size = match bits {
        8 => 0,
        16 => 1,
        32 => 2,
        64 => 3,
        _ => return None,
    };
    if u32::from(index) >= 128 / u32::from(bits) {
        return None;
    }
    Some(u32::from(index) << (size + 1) | 1 << size)
}

fn modified_immediate(arr: Arr, value: i64, shift: Option<(ShiftKind, u8)>, invert: bool) -> Option<(u32, u32, u32)> {
    let value = value as u64;
    match (arr.bits, shift) {
        (64, None) => {
            if invert {
                return None;
            }
            let mut abcdefgh = 0u32;
            for byte in 0..8 {
                match (value >> (8 * byte)) & 0xff {
                    0 => {}
                    0xff => abcdefgh |= 1 << byte,
                    _ => return None,
                }
            }
            Some((1, 0b1110, abcdefgh))
        }
        (8, None | Some((ShiftKind::Lsl, 0))) if !invert && value <= 0xff => Some((0, 0b1110, value as u32)),
        (16, shift) if value <= 0xff => {
            let amount = match shift {
                None => 0,
                Some((ShiftKind::Lsl, amount @ (0 | 8))) => amount,
                _ => return None,
            };
            Some((u32::from(invert), 0b1000 | u32::from(amount / 8) << 1, value as u32))
        }
        (32, shift) if value <= 0xff => match shift {
            None => Some((u32::from(invert), 0, value as u32)),
            Some((ShiftKind::Lsl, amount @ (0 | 8 | 16 | 24))) => Some((u32::from(invert), u32::from(amount / 8) << 1, value as u32)),
            Some((ShiftKind::Msl, amount @ (8 | 16))) => Some((u32::from(invert), 0b1100 | u32::from(amount / 8 - 1), value as u32)),
            _ => None,
        },
        _ => None,
    }
}

fn vector(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let err = || unsupported(line);
    let has_vector = args
        .iter()
        .any(|arg| matches!(arg, Arg::Vec { .. } | Arg::Elem { .. } | Arg::List { .. }));
    let sha3 = matches!(mnemonic, "eor3" | "bcax" | "rax1" | "xar");
    if !has_vector && !sha3 {
        return Ok(false);
    }
    let reg = |num: &u8| u32::from(*num);
    if let Some((u, opcode, q, long)) = by_element(mnemonic)
        && let [
            Arg::Vec { num: d, arr: da },
            Arg::Vec { num: n, arr: na },
            Arg::Elem { num: m, bits, index },
        ] = args
    {
        let size = match bits {
            16 => 1,
            32 => 2,
            _ => return Err(err()),
        };
        let (h, l, mbit) = if size == 1 {
            if *m >= 16 || *index >= 8 {
                return Err(err());
            }
            (u32::from(*index >> 2), u32::from((*index >> 1) & 1), u32::from(index & 1))
        } else {
            if *index >= 4 {
                return Err(err());
            }
            (u32::from(*index >> 1), u32::from(index & 1), u32::from(*m >> 4))
        };
        let qbit = if long { q } else { da.q() };
        let _ = na;
        asm.word(
            qbit << 30
                | u << 29
                | 0x0f00_0000
                | size << 22
                | l << 21
                | mbit << 20
                | (u32::from(*m) & 0xf) << 16
                | opcode << 12
                | h << 11
                | reg(n) << 5
                | reg(d),
        );
        return Ok(true);
    }
    if let Some(same) = three_same(mnemonic)
        && let [
            Arg::Vec { num: d, arr },
            Arg::Vec { num: n, arr: arr_n },
            Arg::Vec { num: m, arr: arr_m },
        ] = args
    {
        if arr != arr_n || arr != arr_m || arr.bits > 64 || (mnemonic == "pmul" && arr.bits != 8) {
            return Err(err());
        }
        let size = same.size.unwrap_or(arr.size());
        asm.word(arr.q() << 30 | same.u << 29 | 0x0e20_0400 | size << 22 | reg(m) << 16 | same.opcode << 11 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    if let Some((u, opcode, q)) = three_different(mnemonic)
        && let [Arg::Vec { num: d, .. }, Arg::Vec { num: n, arr }, Arg::Vec { num: m, .. }] = args
    {
        asm.word(q << 30 | u << 29 | 0x0e20_0000 | arr.size() << 22 | reg(m) << 16 | opcode << 12 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    if let Some((u, opcode, size_rule)) = two_misc(mnemonic)
        && let [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }] = args
    {
        if mnemonic == "rbit" && (na.bits != 8 || da != na) {
            return Err(err());
        }
        let (q, size) = match size_rule {
            MiscSize::Any => (na.q(), na.size()),
            MiscSize::Fixed(size) => (na.q(), size),
            MiscSize::Narrow => (u32::from(mnemonic.ends_with('2')), da.size()),
        };
        asm.word(q << 30 | u << 29 | 0x0e20_0800 | size << 22 | opcode << 12 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    if let Some((u, opcode)) = across(mnemonic)
        && let [Arg::Fp { num: d, .. }, Arg::Vec { num: n, arr }] = args
    {
        asm.word(arr.q() << 30 | u << 29 | 0x0e30_0800 | arr.size() << 22 | opcode << 12 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    if let Some((u, opcode, form)) = shift_immediate(mnemonic)
        && let [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }, Arg::Imm(shift)] = args
    {
        let (q, esize) = match form {
            ShiftForm::Left | ShiftForm::Right => (na.q(), i64::from(na.bits)),
            ShiftForm::NarrowRight => (u32::from(mnemonic.ends_with('2')), i64::from(da.bits)),
            ShiftForm::WidenLeft => (u32::from(mnemonic.ends_with('2')), i64::from(na.bits)),
        };
        let imm7 = match form {
            ShiftForm::Left | ShiftForm::WidenLeft if (0..esize).contains(shift) => esize + shift,
            ShiftForm::Right | ShiftForm::NarrowRight if (1..=esize).contains(shift) => 2 * esize - shift,
            _ => return Err(err()),
        };
        asm.word(q << 30 | u << 29 | 0x0f00_0400 | (imm7 as u32) << 16 | opcode << 11 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    if let Some(opcode) = permute(mnemonic)
        && let [Arg::Vec { num: d, arr }, Arg::Vec { num: n, .. }, Arg::Vec { num: m, .. }] = args
    {
        asm.word(arr.q() << 30 | 0x0e00_0800 | arr.size() << 22 | reg(m) << 16 | opcode << 12 | reg(n) << 5 | reg(d));
        return Ok(true);
    }
    match (mnemonic, args) {
        (
            "ext",
            [
                Arg::Vec { num: d, arr },
                Arg::Vec { num: n, .. },
                Arg::Vec { num: m, .. },
                Arg::Imm(index),
            ],
        ) if (0..16).contains(index) => {
            asm.word(arr.q() << 30 | 0x2e00_0000 | reg(m) << 16 | (*index as u32) << 11 | reg(n) << 5 | reg(d));
        }
        ("tbl" | "tbx", [Arg::Vec { num: d, arr }, Arg::List { first, count, .. }, Arg::Vec { num: m, .. }]) => {
            let op = u32::from(mnemonic == "tbx");
            asm.word(arr.q() << 30 | 0x0e00_0000 | reg(m) << 16 | (u32::from(*count) - 1) << 13 | op << 12 | reg(first) << 5 | reg(d));
        }
        ("dup", [Arg::Vec { num: d, arr }, Arg::Gpr { num: n, .. }]) => {
            let imm5 = element_imm5(arr.bits, 0).ok_or_else(err)?;
            asm.word(arr.q() << 30 | 0x0e00_0c00 | imm5 << 16 | reg(n) << 5 | reg(d));
        }
        ("dup", [Arg::Vec { num: d, arr }, Arg::Elem { num: n, bits, index }]) => {
            let imm5 = element_imm5(*bits, *index).ok_or_else(err)?;
            asm.word(arr.q() << 30 | 0x0e00_0400 | imm5 << 16 | reg(n) << 5 | reg(d));
        }
        ("mov" | "ins", [Arg::Elem { num: d, bits, index }, Arg::Gpr { num: n, .. }]) => {
            let imm5 = element_imm5(*bits, *index).ok_or_else(err)?;
            asm.word(0x4e00_1c00 | imm5 << 16 | reg(n) << 5 | reg(d));
        }
        (
            "mov" | "ins",
            [
                Arg::Elem { num: d, bits, index },
                Arg::Elem {
                    num: n,
                    bits: bits_n,
                    index: index_n,
                },
            ],
        ) if bits == bits_n => {
            let imm5 = element_imm5(*bits, *index).ok_or_else(err)?;
            let size = imm5.trailing_zeros();
            let imm4 = u32::from(*index_n) << size;
            asm.word(0x6e00_0400 | imm5 << 16 | imm4 << 11 | reg(n) << 5 | reg(d));
        }
        ("mov" | "umov", [Arg::Gpr { num: d, wide }, Arg::Elem { num: n, bits, index }]) => {
            let imm5 = element_imm5(*bits, *index).ok_or_else(err)?;
            if *wide != (*bits == 64) && mnemonic == "mov" {
                return Err(err());
            }
            asm.word(u32::from(*bits == 64) << 30 | 0x0e00_3c00 | imm5 << 16 | reg(n) << 5 | reg(d));
        }
        ("mov", [Arg::Vec { num: d, arr }, Arg::Vec { num: n, .. }]) => {
            asm.word(arr.q() << 30 | 0x0ea0_1c00 | reg(n) << 16 | reg(n) << 5 | reg(d));
        }
        ("movi" | "mvni" | "orr" | "bic", [Arg::Vec { num: d, arr }, Arg::Imm(value), rest @ ..]) => {
            let shift = match rest {
                [] => None,
                [Arg::Shift(kind, amount)] => Some((*kind, *amount)),
                _ => return Err(err()),
            };
            let (op, cmode, abcdefgh) = match mnemonic {
                "movi" => modified_immediate(*arr, *value, shift, false),
                "mvni" => modified_immediate(*arr, *value, shift, true),
                _ => {
                    if arr.bits != 16 && arr.bits != 32 || matches!(shift, Some((ShiftKind::Msl, _))) {
                        return Err(err());
                    }
                    modified_immediate(*arr, *value, shift, mnemonic == "bic").map(|(op, cmode, imm)| (op, cmode | 1, imm))
                }
            }
            .ok_or_else(err)?;
            asm.word(arr.q() << 30 | op << 29 | 0x0f00_0400 | (abcdefgh >> 5) << 16 | cmode << 12 | (abcdefgh & 0x1f) << 5 | reg(d));
        }
        (
            "eor3" | "bcax",
            [
                Arg::Vec { num: d, .. },
                Arg::Vec { num: n, .. },
                Arg::Vec { num: m, .. },
                Arg::Vec { num: a, .. },
            ],
        ) => {
            let base = if mnemonic == "eor3" { 0xce00_0000 } else { 0xce20_0000 };
            asm.word(base | reg(m) << 16 | reg(a) << 10 | reg(n) << 5 | reg(d));
        }
        ("rax1", [Arg::Vec { num: d, .. }, Arg::Vec { num: n, .. }, Arg::Vec { num: m, .. }]) => {
            asm.word(0xce60_8c00 | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        (
            "xar",
            [
                Arg::Vec { num: d, .. },
                Arg::Vec { num: n, .. },
                Arg::Vec { num: m, .. },
                Arg::Imm(rotate),
            ],
        ) if (0..64).contains(rotate) => {
            asm.word(0xce80_0000 | reg(m) << 16 | (*rotate as u32) << 10 | reg(n) << 5 | reg(d));
        }
        ("aese" | "aesd" | "aesmc" | "aesimc", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }])
            if *da == Arr { lanes: 16, bits: 8 } && da == na =>
        {
            let op = match mnemonic {
                "aese" => 0x4800,
                "aesd" => 0x5800,
                "aesmc" => 0x6800,
                _ => 0x7800,
            };
            asm.word(0x4e28_0000 | op | reg(n) << 5 | reg(d));
        }
        (
            "sha1c" | "sha1p" | "sha1m",
            [
                Arg::Fp { num: d, bytes: 16 },
                Arg::Fp { num: n, bytes: 4 },
                Arg::Vec { num: m, arr },
            ],
        ) if *arr == Arr { lanes: 4, bits: 32 } => {
            let op = match mnemonic {
                "sha1c" => 0x0000,
                "sha1p" => 0x1000,
                _ => 0x2000,
            };
            asm.word(0x5e00_0000 | op | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        (
            "sha1su0",
            [
                Arg::Vec { num: d, arr: da },
                Arg::Vec { num: n, arr: na },
                Arg::Vec { num: m, arr: ma },
            ],
        ) if *da == Arr { lanes: 4, bits: 32 } && da == na && da == ma => {
            asm.word(0x5e00_3000 | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        ("sha1su1", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }]) if *da == Arr { lanes: 4, bits: 32 } && da == na => {
            asm.word(0x5e28_1800 | reg(n) << 5 | reg(d));
        }
        (
            "sha256h" | "sha256h2",
            [
                Arg::Fp { num: d, bytes: 16 },
                Arg::Fp { num: n, bytes: 16 },
                Arg::Vec { num: m, arr },
            ],
        ) if *arr == Arr { lanes: 4, bits: 32 } => {
            let op = if mnemonic == "sha256h" { 0x4000 } else { 0x5000 };
            asm.word(0x5e00_0000 | op | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        ("sha256su0", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }]) if *da == Arr { lanes: 4, bits: 32 } && da == na => {
            asm.word(0x5e28_2800 | reg(n) << 5 | reg(d));
        }
        (
            "sha256su1",
            [
                Arg::Vec { num: d, arr: da },
                Arg::Vec { num: n, arr: na },
                Arg::Vec { num: m, arr: ma },
            ],
        ) if *da == Arr { lanes: 4, bits: 32 } && da == na && da == ma => {
            asm.word(0x5e00_6000 | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        (
            "sha512h" | "sha512h2",
            [
                Arg::Fp { num: d, bytes: 16 },
                Arg::Fp { num: n, bytes: 16 },
                Arg::Vec { num: m, arr },
            ],
        ) if *arr == Arr { lanes: 2, bits: 64 } => {
            let op = if mnemonic == "sha512h" { 0x8000 } else { 0x8400 };
            asm.word(0xce60_0000 | op | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        ("sha512su0", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }]) if *da == Arr { lanes: 2, bits: 64 } && da == na => {
            asm.word(0xcec0_8000 | reg(n) << 5 | reg(d));
        }
        (
            "sha512su1",
            [
                Arg::Vec { num: d, arr: da },
                Arg::Vec { num: n, arr: na },
                Arg::Vec { num: m, arr: ma },
            ],
        ) if *da == Arr { lanes: 2, bits: 64 } && da == na && da == ma => {
            asm.word(0xce60_8800 | reg(m) << 16 | reg(n) << 5 | reg(d));
        }
        ("fcvtl" | "fcvtl2", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }]) => {
            let (q, sz) = match (mnemonic, *da, *na) {
                ("fcvtl", Arr { lanes: 4, bits: 32 }, Arr { lanes: 4, bits: 16 }) => (0u32, 0u32),
                ("fcvtl2", Arr { lanes: 4, bits: 32 }, Arr { lanes: 8, bits: 16 }) => (1, 0),
                ("fcvtl", Arr { lanes: 2, bits: 64 }, Arr { lanes: 2, bits: 32 }) => (0, 1),
                ("fcvtl2", Arr { lanes: 2, bits: 64 }, Arr { lanes: 4, bits: 32 }) => (1, 1),
                _ => return Err(err()),
            };
            asm.word(q << 30 | 0x0e21_7800 | sz << 22 | reg(n) << 5 | reg(d));
        }
        ("fcvtn" | "fcvtn2", [Arg::Vec { num: d, arr: da }, Arg::Vec { num: n, arr: na }]) => {
            let (q, sz) = match (mnemonic, *da, *na) {
                ("fcvtn", Arr { lanes: 4, bits: 16 }, Arr { lanes: 4, bits: 32 }) => (0u32, 0u32),
                ("fcvtn2", Arr { lanes: 8, bits: 16 }, Arr { lanes: 4, bits: 32 }) => (1, 0),
                ("fcvtn", Arr { lanes: 2, bits: 32 }, Arr { lanes: 2, bits: 64 }) => (0, 1),
                ("fcvtn2", Arr { lanes: 4, bits: 32 }, Arr { lanes: 2, bits: 64 }) => (1, 1),
                _ => return Err(err()),
            };
            asm.word(q << 30 | 0x0e21_6800 | sz << 22 | reg(n) << 5 | reg(d));
        }
        (
            "ld1" | "ld2" | "ld3" | "ld4" | "st1" | "st2" | "st3" | "st4",
            [
                Arg::List { first, count, arr },
                Arg::Mem {
                    base,
                    offset: 0,
                    pre: false,
                    index: None,
                    lo12: None,
                },
                rest @ ..,
            ],
        ) => {
            let load = u32::from(mnemonic.starts_with("ld"));
            let structure = mnemonic.as_bytes()[2] - b'0';
            if structure != 1 && *count != structure {
                return Err(err());
            }
            let opcode = match (structure, count) {
                (1, 1) => 0b0111,
                (1, 2) => 0b1010,
                (1, 3) => 0b0110,
                (1, 4) => 0b0010,
                (2, _) => 0b1000,
                (3, _) => 0b0100,
                _ => 0b0000,
            };
            let head = arr.q() << 30 | load << 22 | opcode << 12 | arr.size() << 10 | u32::from(*base) << 5 | reg(first);
            match rest {
                [] => asm.word(0x0c00_0000 | head),
                [Arg::Imm(post)] => {
                    let total = i64::from(*count) * i64::from(arr.lanes) * i64::from(arr.bits) / 8;
                    if *post != total {
                        return Err(err());
                    }
                    asm.word(0x0c80_0000 | head | 31 << 16);
                }
                [Arg::Gpr { num, wide: true }] if *num != ZR => asm.word(0x0c80_0000 | head | reg(num) << 16),
                _ => return Err(err()),
            }
        }
        (
            "ld1r",
            [
                Arg::List { first, count: 1, arr },
                Arg::Mem {
                    base,
                    offset: 0,
                    pre: false,
                    index: None,
                    lo12: None,
                },
                rest @ ..,
            ],
        ) => {
            let head = arr.q() << 30 | arr.size() << 10 | u32::from(*base) << 5 | reg(first);
            match rest {
                [] => asm.word(0x0d40_c000 | head),
                [Arg::Imm(post)] if *post == i64::from(arr.bits) / 8 => asm.word(0x0dc0_c000 | head | 31 << 16),
                _ => return Err(err()),
            }
        }
        (
            "fmov",
            [
                Arg::Gpr { num: d, wide: true },
                Arg::Elem {
                    num: n,
                    bits: 64,
                    index: 1,
                },
            ],
        ) => asm.word(0x9eae_0000 | reg(n) << 5 | reg(d)),
        (
            "fmov",
            [
                Arg::Elem {
                    num: d,
                    bits: 64,
                    index: 1,
                },
                Arg::Gpr { num: n, wide: true },
            ],
        ) => asm.word(0x9eaf_0000 | reg(n) << 5 | reg(d)),
        _ => return Err(err()),
    }
    Ok(true)
}

fn fp_type(bytes: u8) -> Option<u32> {
    match bytes {
        2 => Some(3),
        4 => Some(0),
        8 => Some(1),
        _ => None,
    }
}

fn fp_two_source(mnemonic: &str) -> Option<u32> {
    Some(match mnemonic {
        "fmul" => 0,
        "fdiv" => 1,
        "fadd" => 2,
        "fsub" => 3,
        "fmax" => 4,
        "fmin" => 5,
        "fmaxnm" => 6,
        "fminnm" => 7,
        "fnmul" => 8,
        _ => return None,
    })
}

fn fp_one_source(mnemonic: &str) -> Option<u32> {
    Some(match mnemonic {
        "fabs" => 1,
        "fneg" => 2,
        "fsqrt" => 3,
        "frintn" => 8,
        "frintp" => 9,
        "frintm" => 10,
        "frintz" => 11,
        "frinta" => 12,
        "frintx" => 14,
        "frinti" => 15,
        _ => return None,
    })
}

fn scalar_fp(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let reg = |num: &u8| u32::from(*num);
    match (mnemonic, args) {
        ("fjcvtzs", [Arg::Gpr { num: d, wide: false }, Arg::Fp { num: n, bytes: 8 }]) => asm.word(0x1e7e_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Gpr { num: d, wide: false }, Arg::Fp { num: n, bytes: 2 }]) => asm.word(0x1ee6_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 2 }, Arg::Gpr { num: n, wide: false }]) => asm.word(0x1ee7_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Gpr { num: d, wide: true }, Arg::Fp { num: n, bytes: 2 }]) => asm.word(0x9ee6_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 2 }, Arg::Gpr { num: n, wide: true }]) => asm.word(0x9ee7_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Gpr { num: d, wide: false }, Arg::Fp { num: n, bytes: 4 }]) => asm.word(0x1e26_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 4 }, Arg::Gpr { num: n, wide: false }]) => asm.word(0x1e27_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Gpr { num: d, wide: true }, Arg::Fp { num: n, bytes: 8 }]) => asm.word(0x9e66_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 8 }, Arg::Gpr { num: n, wide: true }]) => asm.word(0x9e67_0000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 2 }, Arg::Fp { num: n, bytes: 2 }]) => asm.word(0x1ee0_4000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 8 }, Arg::Fp { num: n, bytes: 8 }]) => asm.word(0x1e60_4000 | reg(n) << 5 | reg(d)),
        ("fmov", [Arg::Fp { num: d, bytes: 4 }, Arg::Fp { num: n, bytes: 4 }]) => asm.word(0x1e20_4000 | reg(n) << 5 | reg(d)),
        ("fcvt", [Arg::Fp { num: d, bytes: bd }, Arg::Fp { num: n, bytes: bn }]) if bd != bn => {
            let Some(dst) = fp_type(*bd) else {
                return Err(unsupported(line));
            };
            let Some(src) = fp_type(*bn) else {
                return Err(unsupported(line));
            };
            let (src, dst) = if nanorust_sim_core::armed(nanorust_sim_core::Canary::AsmA64FcvtTypes) {
                (dst, src)
            } else {
                (src, dst)
            };
            asm.word(0x1e22_4000 | src << 22 | dst << 15 | reg(n) << 5 | reg(d));
        }
        ("fcmp" | "fcmpe", [Arg::Fp { num: n, bytes }, Arg::Fp { num: m, bytes: bm }]) if bytes == bm && fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let e = u32::from(mnemonic == "fcmpe");
            asm.word(0x1e20_2000 | ftype << 22 | reg(m) << 16 | reg(n) << 5 | e << 4);
        }
        ("fcmp" | "fcmpe", [Arg::Fp { num: n, bytes }, Arg::Imm(0)]) if fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let e = u32::from(mnemonic == "fcmpe");
            asm.word(0x1e20_2008 | ftype << 22 | reg(n) << 5 | e << 4);
        }
        (
            "fcsel",
            [
                Arg::Fp { num: d, bytes },
                Arg::Fp { num: n, bytes: bn },
                Arg::Fp { num: m, bytes: bm },
                cond,
            ],
        ) if bytes == bn && bytes == bm && fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let cond = cond_arg(cond, line)?;
            asm.word(0x1e20_0c00 | ftype << 22 | reg(m) << 16 | cond << 12 | reg(n) << 5 | reg(d));
        }
        ("scvtf" | "ucvtf", [Arg::Fp { num: d, bytes }, Arg::Gpr { num: n, wide }]) if fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let opcode = if mnemonic == "scvtf" { 2u32 } else { 3u32 };
            asm.word(u32::from(*wide) << 31 | 0x1e20_0000 | ftype << 22 | opcode << 16 | reg(n) << 5 | reg(d));
        }
        (
            "fcvtzs" | "fcvtzu" | "fcvtns" | "fcvtnu" | "fcvtps" | "fcvtpu" | "fcvtms" | "fcvtmu" | "fcvtas" | "fcvtau",
            [Arg::Gpr { num: d, wide }, Arg::Fp { num: n, bytes }],
        ) if fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let (rmode, opcode) = match mnemonic {
                "fcvtns" => (0u32, 0u32),
                "fcvtnu" => (0, 1),
                "fcvtps" => (1, 0),
                "fcvtpu" => (1, 1),
                "fcvtms" => (2, 0),
                "fcvtmu" => (2, 1),
                "fcvtzs" => (3, 0),
                "fcvtzu" => (3, 1),
                "fcvtas" => (0, 4),
                _ => (0, 5),
            };
            asm.word(u32::from(*wide) << 31 | 0x1e20_0000 | ftype << 22 | rmode << 19 | opcode << 16 | reg(n) << 5 | reg(d));
        }
        (
            _,
            [
                Arg::Fp { num: d, bytes },
                Arg::Fp { num: n, bytes: bn },
                Arg::Fp { num: m, bytes: bm },
            ],
        ) if bytes == bn && bytes == bm && fp_type(*bytes).is_some() && fp_two_source(mnemonic).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let opcode = fp_two_source(mnemonic).expect("checked above");
            asm.word(0x1e20_0800 | ftype << 22 | reg(m) << 16 | opcode << 12 | reg(n) << 5 | reg(d));
        }
        (_, [Arg::Fp { num: d, bytes }, Arg::Fp { num: n, bytes: bn }])
            if bytes == bn && fp_type(*bytes).is_some() && fp_one_source(mnemonic).is_some() =>
        {
            let ftype = fp_type(*bytes).expect("checked above");
            let opcode = fp_one_source(mnemonic).expect("checked above");
            asm.word(0x1e20_4000 | ftype << 22 | opcode << 15 | reg(n) << 5 | reg(d));
        }
        (
            "fmadd" | "fmsub" | "fnmadd" | "fnmsub",
            [
                Arg::Fp { num: d, bytes },
                Arg::Fp { num: n, bytes: bn },
                Arg::Fp { num: m, bytes: bm },
                Arg::Fp { num: a, bytes: ba },
            ],
        ) if bytes == bn && bytes == bm && bytes == ba && fp_type(*bytes).is_some() => {
            let ftype = fp_type(*bytes).expect("checked above");
            let (o1, o0) = match mnemonic {
                "fmadd" => (0, 0),
                "fmsub" => (0, 1),
                "fnmadd" => (1, 0),
                _ => (1, 1),
            };
            asm.word(0x1f00_0000 | ftype << 22 | o1 << 21 | reg(m) << 16 | o0 << 15 | reg(a) << 10 | reg(n) << 5 | reg(d));
        }
        ("sha1h", [Arg::Fp { num: d, bytes: 4 }, Arg::Fp { num: n, bytes: 4 }]) => {
            asm.word(0x5e28_0800 | reg(n) << 5 | reg(d));
        }
        ("movi", [Arg::Fp { num: d, bytes: 8 }, Arg::Imm(value)]) => {
            let (_, _, abcdefgh) = modified_immediate(Arr { lanes: 1, bits: 64 }, *value, None, false).ok_or_else(|| unsupported(line))?;
            asm.word(0x2f00_e400 | (abcdefgh >> 5) << 16 | (abcdefgh & 0x1f) << 5 | reg(d));
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn parse_numbered_sysreg(name: &str) -> Option<(u32, u32, u32, u32, u32)> {
    let mut parts = name.split('_');
    let op0 = parts.next()?.strip_prefix('s')?.parse::<u32>().ok()?;
    let op1 = parts.next()?.parse::<u32>().ok()?;
    let crn = parts.next()?.strip_prefix('c')?.parse::<u32>().ok()?;
    let crm = parts.next()?.strip_prefix('c')?.parse::<u32>().ok()?;
    let op2 = parts.next()?.parse::<u32>().ok()?;
    if parts.next().is_some() || !(2..=3).contains(&op0) || op1 > 7 || crn > 15 || crm > 15 || op2 > 7 {
        return None;
    }
    Some((op0, op1, crn, crm, op2))
}

fn plain_base(arg: &Arg) -> Option<u32> {
    match arg {
        Arg::Mem {
            base,
            offset: 0,
            pre: false,
            index: None,
            lo12: None,
        } => Some(u32::from(*base)),
        _ => None,
    }
}

fn atomic_size_suffix(suffix: &str, wide: bool) -> Option<u32> {
    match suffix {
        "b" if !wide => Some(0),
        "h" if !wide => Some(1),
        "" => Some(if wide { 3 } else { 2 }),
        _ => None,
    }
}

fn atomic_order_width(rest: &str, allow_acq: bool, wide: bool) -> Option<(u32, u32, u32)> {
    let (order, width) = if let Some(prefix) = rest.strip_suffix('b') {
        (prefix, "b")
    } else if let Some(prefix) = rest.strip_suffix('h') {
        (prefix, "h")
    } else {
        (rest, "")
    };
    let size = atomic_size_suffix(width, wide)?;
    let (acq, rel) = match order {
        "" => (0u32, 0u32),
        "a" if allow_acq => (1, 0),
        "l" => (0, 1),
        "al" if allow_acq => (1, 1),
        _ => return None,
    };
    Some((size, acq, rel))
}

fn atomic(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let err = || unsupported(line);
    if let Some((base_word, suffix)) = mnemonic
        .strip_prefix("ldar")
        .map(|s| (0x08df_fc00u32, s))
        .or_else(|| mnemonic.strip_prefix("stlr").map(|s| (0x089f_fc00, s)))
        .or_else(|| mnemonic.strip_prefix("ldxr").map(|s| (0x085f_7c00, s)))
        .or_else(|| mnemonic.strip_prefix("ldaxr").map(|s| (0x085f_fc00, s)))
        .or_else(|| mnemonic.strip_prefix("ldapr").map(|s| (0x38bf_c000, s)))
        && matches!(suffix, "" | "b" | "h")
    {
        let [rt, mem] = args else {
            return Err(err());
        };
        let (t, wide) = gpr(rt).ok_or_else(err)?;
        let size = atomic_size_suffix(suffix, wide).ok_or_else(err)?;
        let base = plain_base(mem).ok_or_else(err)?;
        asm.word(base_word | size << 30 | base << 5 | t);
        return Ok(true);
    }
    if let Some((rel, suffix)) = mnemonic
        .strip_prefix("stlxr")
        .map(|s| (1u32, s))
        .or_else(|| mnemonic.strip_prefix("stxr").map(|s| (0u32, s)))
        && matches!(suffix, "" | "b" | "h")
    {
        let [ws, rt, mem] = args else {
            return Err(err());
        };
        let (s, wide_s) = gpr(ws).ok_or_else(err)?;
        let (t, wide) = gpr(rt).ok_or_else(err)?;
        if wide_s {
            return Err(err());
        }
        let size = atomic_size_suffix(suffix, wide).ok_or_else(err)?;
        let base = plain_base(mem).ok_or_else(err)?;
        if s != 31 && (s == t || s == base) {
            return Err(err());
        }
        asm.word(0x0800_7c00 | size << 30 | s << 16 | rel << 15 | base << 5 | t);
        return Ok(true);
    }
    match (mnemonic, args) {
        ("ldxp" | "ldaxp", [rt, rt2, mem]) => {
            let (t, wide) = gpr(rt).ok_or_else(err)?;
            let (t2, wide2) = gpr(rt2).ok_or_else(err)?;
            if wide != wide2 || t == t2 {
                return Err(err());
            }
            let base = plain_base(mem).ok_or_else(err)?;
            let acq = u32::from(mnemonic == "ldaxp");
            asm.word(0x887f_0000 | u32::from(wide) << 30 | acq << 15 | t2 << 10 | base << 5 | t);
            return Ok(true);
        }
        ("stxp" | "stlxp", [ws, rt, rt2, mem]) => {
            let (s, wide_s) = gpr(ws).ok_or_else(err)?;
            let (t, wide) = gpr(rt).ok_or_else(err)?;
            let (t2, wide2) = gpr(rt2).ok_or_else(err)?;
            let base = plain_base(mem).ok_or_else(err)?;
            if wide_s || wide != wide2 || (s != 31 && (s == t || s == t2 || s == base)) {
                return Err(err());
            }
            let rel = u32::from(mnemonic == "stlxp");
            asm.word(0x8820_0000 | u32::from(wide) << 30 | s << 16 | rel << 15 | t2 << 10 | base << 5 | t);
            return Ok(true);
        }
        _ => {}
    }
    if let Some(rest) = mnemonic.strip_prefix("cas")
        && matches!(rest, "" | "a" | "l" | "al" | "b" | "ab" | "lb" | "alb" | "h" | "ah" | "lh" | "alh")
    {
        let [rs, rt, mem] = args else {
            return Err(err());
        };
        let (s, wide_s) = gpr(rs).ok_or_else(err)?;
        let (t, wide_t) = gpr(rt).ok_or_else(err)?;
        if wide_s != wide_t {
            return Err(err());
        }
        let (size, acq, rel) = atomic_order_width(rest, true, wide_s).ok_or_else(err)?;
        let base = plain_base(mem).ok_or_else(err)?;
        asm.word(0x08a0_7c00 | size << 30 | acq << 22 | s << 16 | rel << 15 | base << 5 | t);
        return Ok(true);
    }
    let lse_prefixes: [(&str, u32, bool); 17] = [
        ("swp", 8, false),
        ("ldadd", 0, false),
        ("ldclr", 1, false),
        ("ldeor", 2, false),
        ("ldset", 3, false),
        ("ldsmax", 4, false),
        ("ldsmin", 5, false),
        ("ldumax", 6, false),
        ("ldumin", 7, false),
        ("stadd", 0, true),
        ("stclr", 1, true),
        ("steor", 2, true),
        ("stset", 3, true),
        ("stsmax", 4, true),
        ("stsmin", 5, true),
        ("stumax", 6, true),
        ("stumin", 7, true),
    ];
    for (prefix, opc, is_store) in lse_prefixes {
        let Some(rest) = mnemonic.strip_prefix(prefix) else {
            continue;
        };
        let valid_rest = if is_store {
            matches!(rest, "" | "l" | "b" | "lb" | "h" | "lh")
        } else {
            matches!(rest, "" | "a" | "l" | "al" | "b" | "ab" | "lb" | "alb" | "h" | "ah" | "lh" | "alh")
        };
        if !valid_rest {
            continue;
        }
        if is_store {
            let [rs, mem] = args else {
                return Err(err());
            };
            let (s, wide) = gpr(rs).ok_or_else(err)?;
            let (size, acq, rel) = atomic_order_width(rest, false, wide).ok_or_else(err)?;
            let base = plain_base(mem).ok_or_else(err)?;
            asm.word(0x3820_0000 | size << 30 | acq << 23 | rel << 22 | s << 16 | opc << 12 | base << 5 | 31);
        } else {
            let [rs, rt, mem] = args else {
                return Err(err());
            };
            let (s, wide_s) = gpr(rs).ok_or_else(err)?;
            let (t, wide_t) = gpr(rt).ok_or_else(err)?;
            if wide_s != wide_t {
                return Err(err());
            }
            let (size, acq, rel) = atomic_order_width(rest, true, wide_s).ok_or_else(err)?;
            let base = plain_base(mem).ok_or_else(err)?;
            asm.word(0x3820_0000 | size << 30 | acq << 23 | rel << 22 | s << 16 | opc << 12 | base << 5 | t);
        }
        return Ok(true);
    }
    Ok(false)
}

fn system(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let err = || unsupported(line);
    let sysreg = |name: &str| -> Option<u32> {
        let lower = name.to_ascii_lowercase();
        let (op0, op1, crn, crm, op2) = match lower.as_str() {
            "nzcv" => (3u32, 3u32, 4u32, 2u32, 0u32),
            "daif" => (3, 3, 4, 2, 1),
            "dit" => (3, 3, 4, 2, 5),
            "ssbs" => (3, 3, 4, 2, 6),
            "tco" => (3, 3, 4, 2, 7),
            "fpcr" => (3, 3, 4, 4, 0),
            "fpsr" => (3, 3, 4, 4, 1),
            "ctr_el0" => (3, 3, 0, 0, 1),
            "dczid_el0" => (3, 3, 0, 0, 7),
            "rndr" => (3, 3, 2, 4, 0),
            "rndrrs" => (3, 3, 2, 4, 1),
            "pmcr_el0" => (3, 3, 9, 12, 0),
            "pmcntenset_el0" => (3, 3, 9, 12, 1),
            "pmccntr_el0" => (3, 3, 9, 13, 0),
            "pmuserenr_el0" => (3, 3, 9, 14, 0),
            "tpidr_el0" => (3, 3, 13, 0, 2),
            "tpidrro_el0" => (3, 3, 13, 0, 3),
            "cntfrq_el0" => (3, 3, 14, 0, 0),
            "cntpct_el0" => (3, 3, 14, 0, 1),
            "cntvct_el0" => (3, 3, 14, 0, 2),
            "cntpctss_el0" => (3, 3, 14, 0, 5),
            "cntvctss_el0" => (3, 3, 14, 0, 6),
            "midr_el1" => (3, 0, 0, 0, 0),
            "id_aa64pfr0_el1" => (3, 0, 0, 4, 0),
            "id_aa64pfr1_el1" => (3, 0, 0, 4, 1),
            "id_aa64zfr0_el1" => (3, 0, 0, 4, 4),
            "id_aa64isar0_el1" => (3, 0, 0, 6, 0),
            "id_aa64isar1_el1" => (3, 0, 0, 6, 1),
            "id_aa64isar2_el1" => (3, 0, 0, 6, 2),
            "id_aa64mmfr0_el1" => (3, 0, 0, 7, 0),
            "id_aa64mmfr1_el1" => (3, 0, 0, 7, 1),
            "id_aa64mmfr2_el1" => (3, 0, 0, 7, 2),
            _ => parse_numbered_sysreg(&lower)?,
        };
        Some((op0 - 2) << 19 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5)
    };
    match (mnemonic, args) {
        ("mrs", [Arg::Gpr { num, wide: true }, Arg::Word(name)]) => asm.word(0xd530_0000 | sysreg(name).ok_or_else(err)? | u32::from(*num)),
        ("msr", [Arg::Word(name), Arg::Gpr { num, wide: true }]) => asm.word(0xd510_0000 | sysreg(name).ok_or_else(err)? | u32::from(*num)),
        ("msr", [Arg::Word(name), Arg::Imm(value)]) => {
            let (op1, op2) = match name.to_ascii_lowercase().as_str() {
                "dit" => (3u32, 2u32),
                "ssbs" => (3, 1),
                "pan" => (0, 4),
                "uao" => (0, 3),
                "daifset" => (3, 6),
                "daifclr" => (3, 7),
                _ => return Err(err()),
            };
            if !(0..16).contains(value) {
                return Err(err());
            }
            asm.word(0xd500_401f | op1 << 16 | (*value as u32) << 8 | op2 << 5);
        }
        ("dc", [Arg::Word(op), Arg::Gpr { num, wide: true }]) => {
            let (op1, crn, crm, op2) = match op.to_ascii_lowercase().as_str() {
                "zva" => (3u32, 7u32, 4u32, 1u32),
                "cvac" => (3, 7, 10, 1),
                "cvau" => (3, 7, 11, 1),
                "civac" => (3, 7, 14, 1),
                _ => return Err(err()),
            };
            asm.word(0xd508_0000 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5 | u32::from(*num));
        }
        ("ic", [Arg::Word(op), Arg::Gpr { num, wide: true }]) => {
            let (op1, crn, crm, op2) = match op.to_ascii_lowercase().as_str() {
                "ivau" => (3u32, 7u32, 5u32, 1u32),
                _ => return Err(err()),
            };
            asm.word(0xd508_0000 | op1 << 16 | crn << 12 | crm << 8 | op2 << 5 | u32::from(*num));
        }
        (
            "prfm",
            [
                Arg::Word(name),
                Arg::Mem {
                    base,
                    offset,
                    pre: false,
                    index: None,
                    lo12: None,
                },
            ],
        ) => {
            let lower = name.to_ascii_lowercase();
            let kind = match lower.get(..3) {
                Some("pld") => 0,
                Some("pli") => 1,
                Some("pst") => 2,
                _ => return Err(err()),
            };
            let target = match lower.get(3..5) {
                Some("l1") => 0,
                Some("l2") => 1,
                Some("l3") => 2,
                _ => return Err(err()),
            };
            let policy = match lower.get(5..) {
                Some("keep") => 0,
                Some("strm") => 1,
                _ => return Err(err()),
            };
            if *offset < 0 || offset % 8 != 0 || offset / 8 > 4095 {
                return Err(err());
            }
            asm.word(0xf980_0000 | ((offset / 8) as u32) << 10 | u32::from(*base) << 5 | kind << 3 | target << 1 | policy);
        }
        ("dmb" | "dsb", [arg]) => {
            let crm = match arg {
                Arg::Word(option) => match option.to_ascii_lowercase().as_str() {
                    "oshld" => 0x1,
                    "oshst" => 0x2,
                    "osh" => 0x3,
                    "nshld" => 0x5,
                    "nshst" => 0x6,
                    "nsh" => 0x7,
                    "ishld" => 0x9,
                    "ishst" => 0xa,
                    "ish" => 0xb,
                    "ld" => 0xd,
                    "st" => 0xe,
                    "sy" => 0xf,
                    _ => return Err(err()),
                },
                Arg::Imm(value) if (0..16).contains(value) => *value as u32,
                _ => return Err(err()),
            };
            let base = if mnemonic == "dmb" { 0xd503_30bf } else { 0xd503_309f };
            asm.word(base | crm << 8);
        }
        ("isb", []) => asm.word(0xd503_3fdf),
        ("isb", [Arg::Word(option)]) if option.eq_ignore_ascii_case("sy") => asm.word(0xd503_3fdf),
        ("isb", [Arg::Imm(value)]) if (0..16).contains(value) => asm.word(0xd503_30df | (*value as u32) << 8),
        ("clrex", []) => asm.word(0xd503_3f5f),
        ("clrex", [Arg::Imm(value)]) if (0..16).contains(value) => asm.word(0xd503_305f | (*value as u32) << 8),
        ("sb", []) => asm.word(0xd503_30ff),
        ("wfe", []) => asm.word(0xd503_205f),
        ("wfi", []) => asm.word(0xd503_207f),
        ("sev", []) => asm.word(0xd503_209f),
        ("sevl", []) => asm.word(0xd503_20bf),
        ("dgh", []) => asm.word(0xd503_20df),
        ("xpaclri", []) => asm.word(0xd503_20ff),
        ("esb", []) => asm.word(0xd503_221f),
        ("csdb", []) => asm.word(0xd503_229f),
        ("psb", [Arg::Word(w)]) if w.eq_ignore_ascii_case("csync") => asm.word(0xd503_223f),
        ("tsb", [Arg::Word(w)]) if w.eq_ignore_ascii_case("csync") => asm.word(0xd503_225f),
        ("bti", []) => asm.word(0xd503_241f),
        ("bti", [Arg::Word(target)]) => {
            let bits = match target.to_ascii_lowercase().as_str() {
                "c" => 1u32,
                "j" => 2,
                "jc" => 3,
                _ => return Err(err()),
            };
            asm.word(0xd503_241f | bits << 6);
        }
        ("hint", [Arg::Imm(value)]) if (0..128).contains(value) => asm.word(0xd503_201f | (*value as u32) << 5),
        ("svc", [Arg::Imm(value)]) => asm.word(0xd400_0001 | ((*value as u32) & 0xffff) << 5),
        ("brk", [Arg::Imm(value)]) => asm.word(0xd420_0000 | ((*value as u32) & 0xffff) << 5),
        ("udf", [Arg::Imm(value)]) => asm.word((*value as u32) & 0xffff),
        _ => return Ok(false),
    }
    Ok(true)
}

fn integer(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<(), AsmError> {
    let err = || unsupported(line);
    let zr = |wide: bool| Arg::Gpr { num: ZR, wide };
    match (mnemonic, args) {
        ("add" | "adds" | "sub" | "subs", [rd, rn, rest @ ..]) => {
            add_sub(asm, mnemonic.starts_with("sub"), mnemonic.ends_with('s'), rd, rn, rest, line)?;
        }
        ("cmp" | "cmn", [rn, rest @ ..]) => {
            let (_, wide, _) = gpr_or_sp(rn).ok_or_else(err)?;
            add_sub(asm, mnemonic == "cmp", true, &zr(wide), rn, rest, line)?;
        }
        ("neg" | "negs", [rd, rm, rest @ ..]) => {
            let (_, wide) = gpr(rd).ok_or_else(err)?;
            let mut tail = vec![rm.clone()];
            tail.extend_from_slice(rest);
            add_sub(asm, true, mnemonic == "negs", rd, &zr(wide), &tail, line)?;
        }
        ("adc" | "adcs" | "sbc" | "sbcs", _) | ("ngc" | "ngcs", _) => {
            let (d, n, m, wide) = match (mnemonic, args) {
                ("ngc" | "ngcs", [rd, rm]) => {
                    let (d, wide) = gpr(rd).ok_or_else(err)?;
                    let (m, _) = gpr(rm).ok_or_else(err)?;
                    (d, 31, m, wide)
                }
                _ => three_gpr(args, line)?,
            };
            let op = u32::from(mnemonic.starts_with("sbc") || mnemonic.starts_with("ngc"));
            let set = u32::from(mnemonic.ends_with('s'));
            asm.word(u32::from(wide) << 31 | op << 30 | set << 29 | 0x1a00_0000 | m << 16 | n << 5 | d);
        }
        ("and" | "orr" | "eor" | "ands" | "bic" | "orn" | "eon" | "bics", [rd, rn, rest @ ..]) => {
            let (opc, invert) = match mnemonic {
                "and" => (0, false),
                "orr" => (1, false),
                "eor" => (2, false),
                "ands" => (3, false),
                "bic" => (0, true),
                "orn" => (1, true),
                "eon" => (2, true),
                _ => (3, true),
            };
            logical(asm, opc, invert, rd, rn, rest, line)?;
        }
        ("tst", [rn, rest @ ..]) => {
            let (_, wide) = gpr(rn).ok_or_else(err)?;
            logical(asm, 3, false, &zr(wide), rn, rest, line)?;
        }
        ("mvn", [rd, rm, rest @ ..]) => {
            let (_, wide) = gpr(rd).ok_or_else(err)?;
            let mut tail = vec![rm.clone()];
            tail.extend_from_slice(rest);
            logical(asm, 1, true, rd, &zr(wide), &tail, line)?;
        }
        ("mov", [rd, Arg::Imm(value)]) => mov_immediate(asm, rd, *value, line)?,
        ("mov", [rd, rm]) => {
            let (d, wide, d_sp) = gpr_or_sp(rd).ok_or_else(err)?;
            let (m, wide_m, m_sp) = gpr_or_sp(rm).ok_or_else(err)?;
            if wide != wide_m {
                return Err(err());
            }
            if d_sp || m_sp {
                asm.word(u32::from(wide) << 31 | 0x1100_0000 | m << 5 | d);
            } else {
                asm.word(u32::from(wide) << 31 | 0x2a00_03e0 | m << 16 | d);
            }
        }
        ("movz", [rd, rest @ ..]) => move_wide(asm, 2, rd, rest, line)?,
        ("movn", [rd, rest @ ..]) => move_wide(asm, 0, rd, rest, line)?,
        ("movk", [rd, rest @ ..]) => move_wide(asm, 3, rd, rest, line)?,
        ("mul" | "mneg", [_, _, _]) => {
            let (d, n, m, wide) = three_gpr(args, line)?;
            let o0 = u32::from(mnemonic == "mneg");
            asm.word(u32::from(wide) << 31 | 0x1b00_0000 | m << 16 | o0 << 15 | 31 << 10 | n << 5 | d);
        }
        ("madd" | "msub", [rd, rn, rm, ra]) => {
            let (d, n, m, wide) = three_gpr(&[rd.clone(), rn.clone(), rm.clone()], line)?;
            let (a, wide_a) = gpr(ra).ok_or_else(err)?;
            if wide_a != wide {
                return Err(err());
            }
            let o0 = u32::from(mnemonic == "msub");
            asm.word(u32::from(wide) << 31 | 0x1b00_0000 | m << 16 | o0 << 15 | a << 10 | n << 5 | d);
        }
        ("umulh" | "smulh", [_, _, _]) => {
            let (d, n, m, wide) = three_gpr(args, line)?;
            if !wide {
                return Err(err());
            }
            let u = u32::from(mnemonic == "umulh");
            asm.word(0x9b40_7c00 | u << 23 | m << 16 | n << 5 | d);
        }
        ("umull" | "smull" | "umaddl" | "smaddl" | "umsubl" | "smsubl", [rd, rn, rm, rest @ ..]) => {
            let (d, wide) = gpr(rd).ok_or_else(err)?;
            let (n, wide_n) = gpr(rn).ok_or_else(err)?;
            let (m, wide_m) = gpr(rm).ok_or_else(err)?;
            if !wide || wide_n || wide_m {
                return Err(err());
            }
            let a = match rest {
                [] => 31,
                [ra] => gpr(ra).ok_or_else(err)?.0,
                _ => return Err(err()),
            };
            let u = u32::from(mnemonic.starts_with('u'));
            let o0 = u32::from(mnemonic.contains("sub"));
            asm.word(0x9b20_0000 | u << 23 | m << 16 | o0 << 15 | a << 10 | n << 5 | d);
        }
        ("udiv" | "sdiv", [_, _, _]) => {
            let (d, n, m, wide) = three_gpr(args, line)?;
            let o1 = u32::from(mnemonic == "sdiv");
            asm.word(u32::from(wide) << 31 | 0x1ac0_0800 | m << 16 | o1 << 10 | n << 5 | d);
        }
        ("lsl" | "lsr" | "asr" | "ror", [rd, rn, Arg::Gpr { .. }]) => {
            let (d, n, m, wide) = three_gpr(args, line)?;
            let op2 = match mnemonic {
                "lsl" => 0,
                "lsr" => 1,
                "asr" => 2,
                _ => 3,
            };
            let _ = (rd, rn);
            asm.word(u32::from(wide) << 31 | 0x1ac0_2000 | m << 16 | op2 << 10 | n << 5 | d);
        }
        ("lsl" | "lsr" | "asr" | "ror", [rd, rn, Arg::Imm(shift)]) => {
            let (_, wide) = gpr(rd).ok_or_else(err)?;
            let width: i64 = if wide { 64 } else { 32 };
            if !(0..width).contains(shift) {
                return Err(err());
            }
            let shift = *shift as u32;
            let width = width as u32;
            match mnemonic {
                "lsl" => bitfield(asm, 2, rd, rn, (width - shift) % width, width - 1 - shift, line)?,
                "lsr" => bitfield(asm, 2, rd, rn, shift, width - 1, line)?,
                "asr" => bitfield(asm, 0, rd, rn, shift, width - 1, line)?,
                _ => {
                    let (d, _) = gpr(rd).ok_or_else(err)?;
                    let (n, _) = gpr(rn).ok_or_else(err)?;
                    let sf = u32::from(wide);
                    asm.word(sf << 31 | 0x1380_0000 | sf << 22 | n << 16 | shift << 10 | n << 5 | d);
                }
            }
        }
        ("sbfx" | "ubfx" | "bfxil", [rd, rn, Arg::Imm(lsb), Arg::Imm(width)]) => {
            let opc = match mnemonic {
                "sbfx" => 0,
                "bfxil" => 1,
                _ => 2,
            };
            if *width < 1 || *lsb < 0 {
                return Err(err());
            }
            bitfield(asm, opc, rd, rn, *lsb as u32, (lsb + width - 1) as u32, line)?;
        }
        ("sbfiz" | "ubfiz" | "bfi", [rd, rn, Arg::Imm(lsb), Arg::Imm(width)]) => {
            let (_, wide) = gpr(rd).ok_or_else(err)?;
            let size: i64 = if wide { 64 } else { 32 };
            let opc = match mnemonic {
                "sbfiz" => 0,
                "bfi" => 1,
                _ => 2,
            };
            if *width < 1 || *lsb < 0 || *lsb >= size {
                return Err(err());
            }
            bitfield(asm, opc, rd, rn, ((size - lsb) % size) as u32, (width - 1) as u32, line)?;
        }
        ("sxtw" | "uxtw" | "sxtb" | "sxth" | "uxtb" | "uxth", [rd, rn]) => {
            let (signed, bits) = match mnemonic {
                "sxtw" => (true, 31),
                "sxtb" => (true, 7),
                "sxth" => (true, 15),
                "uxtb" => (false, 7),
                "uxth" => (false, 15),
                _ => (false, 31),
            };
            if mnemonic == "uxtw" {
                return Err(err());
            }
            let (d, wide) = gpr(rd).ok_or_else(err)?;
            let (n, _) = gpr(rn).ok_or_else(err)?;
            let sf = u32::from(wide && signed);
            let opc = if signed { 0 } else { 2 };
            asm.word(sf << 31 | opc << 29 | 0x1300_0000 | sf << 22 | bits << 10 | n << 5 | d);
        }
        ("extr", [rd, rn, rm, Arg::Imm(lsb)]) => {
            let (d, n, m, wide) = three_gpr(&[rd.clone(), rn.clone(), rm.clone()], line)?;
            let width = if wide { 64 } else { 32 };
            if !(0..width).contains(lsb) {
                return Err(err());
            }
            let sf = u32::from(wide);
            asm.word(sf << 31 | 0x1380_0000 | sf << 22 | m << 16 | (*lsb as u32) << 10 | n << 5 | d);
        }
        ("csel" | "csinc" | "csinv" | "csneg", [rd, rn, rm, cond]) => {
            let (d, n, m, wide) = three_gpr(&[rd.clone(), rn.clone(), rm.clone()], line)?;
            let cond = cond_arg(cond, line)?;
            let (op, o2) = match mnemonic {
                "csel" => (0, 0),
                "csinc" => (0, 1),
                "csinv" => (1, 0),
                _ => (1, 1),
            };
            asm.word(u32::from(wide) << 31 | op << 30 | 0x1a80_0000 | m << 16 | cond << 12 | o2 << 10 | n << 5 | d);
        }
        ("cset" | "csetm", [rd, cond]) => {
            let (d, wide) = gpr(rd).ok_or_else(err)?;
            let cond = invert_condition(cond_arg(cond, line)?);
            let op = u32::from(mnemonic == "csetm");
            asm.word(u32::from(wide) << 31 | op << 30 | 0x1a80_0000 | 31 << 16 | cond << 12 | (1 - op) << 10 | 31 << 5 | d);
        }
        ("cinc" | "cinv" | "cneg", [rd, rn, cond]) => {
            let (d, wide) = gpr(rd).ok_or_else(err)?;
            let (n, _) = gpr(rn).ok_or_else(err)?;
            let cond = invert_condition(cond_arg(cond, line)?);
            let (op, o2) = match mnemonic {
                "cinc" => (0, 1),
                "cinv" => (1, 0),
                _ => (1, 1),
            };
            asm.word(u32::from(wide) << 31 | op << 30 | 0x1a80_0000 | n << 16 | cond << 12 | o2 << 10 | n << 5 | d);
        }
        ("ccmp" | "ccmn", [rn, second, Arg::Imm(nzcv), cond]) => {
            let (n, wide) = gpr(rn).ok_or_else(err)?;
            let cond = cond_arg(cond, line)?;
            let op = u32::from(mnemonic == "ccmp");
            if !(0..16).contains(nzcv) {
                return Err(err());
            }
            let operand = match second {
                Arg::Gpr { num, .. } => u32::from(*num) << 16,
                Arg::Imm(value) if (0..32).contains(value) => (*value as u32) << 16 | 1 << 11,
                _ => return Err(err()),
            };
            asm.word(u32::from(wide) << 31 | op << 30 | 0x3a40_0000 | operand | cond << 12 | n << 5 | *nzcv as u32);
        }
        ("crc32b" | "crc32h" | "crc32w" | "crc32x" | "crc32cb" | "crc32ch" | "crc32cw" | "crc32cx", [rd, rn, rm]) => {
            let (d, wide_d) = gpr(rd).ok_or_else(err)?;
            let (n, wide_n) = gpr(rn).ok_or_else(err)?;
            let (m, wide_m) = gpr(rm).ok_or_else(err)?;
            let (c, sz, sf) = match mnemonic {
                "crc32b" => (0u32, 0u32, false),
                "crc32h" => (0, 1, false),
                "crc32w" => (0, 2, false),
                "crc32x" => (0, 3, true),
                "crc32cb" => (1, 0, false),
                "crc32ch" => (1, 1, false),
                "crc32cw" => (1, 2, false),
                _ => (1, 3, true),
            };
            if wide_d || wide_n || wide_m != sf {
                return Err(err());
            }
            asm.word(u32::from(sf) << 31 | 0x1ac0_4000 | m << 16 | c << 12 | sz << 10 | n << 5 | d);
        }
        ("clz" | "cls" | "rbit" | "rev" | "rev16" | "rev32" | "rev64", [rd, rn]) => {
            let (d, wide) = gpr(rd).ok_or_else(err)?;
            let (n, wide_n) = gpr(rn).ok_or_else(err)?;
            if wide != wide_n {
                return Err(err());
            }
            let opcode = match (mnemonic, wide) {
                ("rbit", _) => 0,
                ("rev16", _) => 1,
                ("rev32", true) => 2,
                ("rev", false) => 2,
                ("rev" | "rev64", true) => 3,
                ("clz", _) => 4,
                ("cls", _) => 5,
                _ => return Err(err()),
            };
            asm.word(u32::from(wide) << 31 | 0x5ac0_0000 | opcode << 10 | n << 5 | d);
        }
        ("ldp" | "stp", _) => load_store_pair(asm, mnemonic == "ldp", args, line)?,
        ("ldpsw", _) => return Err(err()),
        ("b", [Arg::Word(label)]) => asm.branch(0x1400_0000, Branch::Imm26, label, line)?,
        ("bl", [Arg::Word(label)]) => {
            if asm.symbols.iter().any(|symbol| symbol == label) {
                asm.reloc(RelocKind::A64Call26, label, line)?;
                asm.word(0x9400_0000);
            } else {
                asm.branch(0x9400_0000, Branch::Imm26, label, line)?;
            }
        }
        ("br" | "blr" | "ret", rest) => {
            let n = match rest {
                [] if mnemonic == "ret" => 30,
                [reg] => gpr(reg).filter(|(_, wide)| *wide).ok_or_else(err)?.0,
                _ => return Err(err()),
            };
            let base = match mnemonic {
                "br" => 0xd61f_0000,
                "blr" => 0xd63f_0000,
                _ => 0xd65f_0000,
            };
            asm.word(base | n << 5);
        }
        ("cbz" | "cbnz", [rt, Arg::Word(label)]) => {
            let (t, wide) = gpr(rt).ok_or_else(err)?;
            let op = u32::from(mnemonic == "cbnz");
            asm.branch(u32::from(wide) << 31 | 0x3400_0000 | op << 24 | t, Branch::Imm19, label, line)?;
        }
        ("tbz" | "tbnz", [rt, Arg::Imm(bit), Arg::Word(label)]) => {
            let (t, _) = gpr(rt).ok_or_else(err)?;
            if !(0..64).contains(bit) {
                return Err(err());
            }
            let bit = *bit as u32;
            let op = u32::from(mnemonic == "tbnz");
            asm.branch(
                (bit >> 5) << 31 | 0x3600_0000 | op << 24 | (bit & 31) << 19 | t,
                Branch::Imm14,
                label,
                line,
            )?;
        }
        ("adr", [rd, Arg::Word(label)]) => {
            let (d, _) = gpr(rd).ok_or_else(err)?;
            asm.branch(0x1000_0000 | d, Branch::Adr, label, line)?;
        }
        ("adrp", [rd, Arg::Word(symbol)]) => {
            let (d, _) = gpr(rd).ok_or_else(err)?;
            asm.reloc(RelocKind::A64AdrPage21, symbol, line)?;
            asm.word(0x9000_0000 | d);
        }
        ("nop", []) => asm.word(0xd503_201f),
        ("yield", []) => asm.word(0xd503_203f),
        _ => {
            if let Some(cond) = mnemonic
                .strip_prefix("b.")
                .or_else(|| mnemonic.strip_prefix('b'))
                .and_then(condition)
            {
                let [Arg::Word(label)] = args else {
                    return Err(err());
                };
                return asm.branch(0x5400_0000 | cond, Branch::Imm19, label, line);
            }
            return Err(err());
        }
    }
    Ok(())
}

fn strip_line_comment(line: &str) -> &str {
    match line.as_bytes().windows(2).position(|pair| pair[0] == b'/' && pair[1] == b'/') {
        Some(index) => &line[..index],
        None => line,
    }
}

fn instruction(asm: &mut Asm, line: &str) -> Result<(), AsmError> {
    let mut line = strip_line_comment(line).trim();
    while let Some((label, rest)) = line.split_once(':') {
        let label = label.trim();
        if label.is_empty() || !label.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$') {
            break;
        }
        if asm.labels.len() >= LABELS_MAX {
            return Err(AsmError::Unsupported("too many labels".to_string()));
        }
        let numeric = label.chars().all(|c| c.is_ascii_digit());
        if !numeric && asm.labels.iter().any(|(name, _)| name == label) {
            return Err(AsmError::Syntax(format!("label {label} defined twice")));
        }
        asm.labels.push((label.to_string(), asm.out.len()));
        line = rest.trim();
    }
    if line.is_empty() || line.starts_with(".cfi_") || line.starts_with(".arch_extension ") || line.starts_with(".arch ") {
        return Ok(());
    }
    if line.starts_with('.') {
        return Err(AsmError::Unsupported(format!("directive {line}")));
    }
    let (raw_mnemonic, rest) = match line.split_once(char::is_whitespace) {
        Some((mnemonic, rest)) => (mnemonic.to_ascii_lowercase(), rest.trim()),
        None => (line.to_ascii_lowercase(), ""),
    };
    let (mnemonic, default_arr) = split_mnemonic_arr(&raw_mnemonic);
    let args: Vec<Arg> = split_args(rest)
        .iter()
        .map(|arg| parse_arg(arg, default_arr))
        .collect::<Result<_, _>>()?;
    if load_store(asm, &mnemonic, &args, line)?
        || atomic(asm, &mnemonic, &args, line)?
        || scalar_fp(asm, &mnemonic, &args, line)?
        || system(asm, &mnemonic, &args, line)?
    {
        return Ok(());
    }
    if vector(asm, &mnemonic, &args, line)? {
        return Ok(());
    }
    integer(asm, &mnemonic, &args, line)
}

fn resolve(labels: &[(String, usize)], fixup: &Fixup) -> Option<usize> {
    let label = fixup.label.as_str();
    let numeric = |name: &str| !name.is_empty() && name.chars().all(|c| c.is_ascii_digit());
    if let Some(name) = label.strip_suffix(['b', 'B']).filter(|name| numeric(name)) {
        return labels
            .iter()
            .rev()
            .find(|(other, at)| other == name && *at <= fixup.at)
            .map(|(_, at)| *at);
    }
    if let Some(name) = label.strip_suffix(['f', 'F']).filter(|name| numeric(name)) {
        return labels.iter().find(|(other, at)| other == name && *at > fixup.at).map(|(_, at)| *at);
    }
    labels.iter().find(|(other, _)| other == label).map(|(_, at)| *at)
}

fn strip_labels<'a>(asm: &mut Asm, mut line: &'a str) -> Result<&'a str, AsmError> {
    line = line.trim();
    while let Some((label, rest)) = line.split_once(':') {
        let label = label.trim();
        if label.is_empty() || !label.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$') {
            break;
        }
        if asm.labels.len() >= LABELS_MAX {
            return Err(AsmError::Unsupported("too many labels".to_string()));
        }
        let numeric = label.chars().all(|c| c.is_ascii_digit());
        if !numeric && asm.labels.iter().any(|(name, _)| name == label) {
            return Err(AsmError::Syntax(format!("label {label} defined twice")));
        }
        asm.labels.push((label.to_string(), asm.out.len()));
        line = rest.trim();
    }
    Ok(line)
}

fn is_numeric_local_ref(label: &str) -> bool {
    label
        .strip_suffix(['b', 'B', 'f', 'F'])
        .is_some_and(|name| !name.is_empty() && name.chars().all(|c| c.is_ascii_digit()))
}

pub fn assemble(text: &str, symbols: &[String]) -> Result<(Vec<u8>, Vec<Reloc>), AsmError> {
    let lines = crate::expand::expand(text, false)?;
    let mut asm = Asm::new();
    asm.symbols = symbols.to_vec();
    for raw in &lines {
        instruction(&mut asm, raw)?;
        if asm.out.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("block too large".to_string()));
        }
    }
    asm.finish()
}

pub fn assemble_global(text: &str, symbols: &[String], macho: bool) -> Result<crate::GlobalAsm, AsmError> {
    let lines = crate::expand::expand(text, false)?;
    let mut asm = Asm::new();
    asm.symbols = symbols.to_vec();
    let mut directives = crate::expand::GlobalDirectives::default();
    let mut sections = crate::section::Sections::default();
    for raw in &lines {
        let labels_before = asm.labels.len();
        let rest = strip_labels(&mut asm, raw)?;
        if !sections.in_text() {
            sections.labels(asm.labels.split_off(labels_before));
        }
        if rest.is_empty() {
            continue;
        }
        if let Some(effect) = crate::expand::parse_global_directive(&mut directives, rest, true, macho)? {
            match effect {
                crate::expand::DirectiveEffect::None | crate::expand::DirectiveEffect::SyntaxAtt(_) => {}
                crate::expand::DirectiveEffect::Section(change) => sections.change(change)?,
                effect if !sections.in_text() => sections.data(effect, rest)?,
                crate::expand::DirectiveEffect::EmitBytes(bytes) => {
                    asm.out.extend_from_slice(&bytes);
                }
                crate::expand::DirectiveEffect::EmitData(..) => {
                    return Err(AsmError::Unsupported(format!("data relocation in text section {rest}")));
                }
                crate::expand::DirectiveEffect::Align { bytes, .. } => {
                    let rem = asm.out.len() % bytes;
                    if rem != 0 {
                        let pad = bytes - rem;
                        if pad % 4 == 0 {
                            for _ in 0..(pad / 4) {
                                asm.word(0xd503_201f);
                            }
                        } else {
                            asm.out.resize(asm.out.len() + pad, 0);
                        }
                    }
                }
            }
        } else if !sections.in_text() {
            return Err(AsmError::Unsupported(format!("instruction in data section {rest}")));
        } else {
            instruction(&mut asm, rest)?;
        }
        if asm.out.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("block too large".to_string()));
        }
    }
    let labels_copy = asm.labels.clone();
    let datas = sections.finish(&directives, &labels_copy)?;
    let (code, relocs) = asm.finish_with_externs(true)?;
    let defined = crate::expand::build_global_symbols(&labels_copy, &directives, code.len());
    Ok(crate::GlobalAsm {
        code,
        relocs,
        symbols: defined,
        datas,
    })
}

pub fn assemble_global_block(block: &crate::Block, macho: bool) -> Result<crate::GlobalAsm, AsmError> {
    if let Some(operand) = block
        .operands
        .iter()
        .find(|operand| operand.constant.is_none() && operand.symbol.is_none())
    {
        return Err(AsmError::Unsupported(format!("global_asm operand {operand:?}")));
    }
    let text = render(block, &vec![None; block.operands.len()])?;
    assemble_global(&text, &symbols_of(block), macho)
}

impl Asm {
    pub fn finish(self) -> Result<(Vec<u8>, Vec<Reloc>), AsmError> {
        self.finish_with_externs(false)
    }

    fn finish_with_externs(self, allow_extern_branches: bool) -> Result<(Vec<u8>, Vec<Reloc>), AsmError> {
        let Asm {
            mut out,
            labels,
            fixups,
            mut relocs,
            ..
        } = self;
        for fixup in &fixups {
            let Some(target) = resolve(&labels, fixup) else {
                if allow_extern_branches && fixup.kind == Branch::Imm26 && !is_numeric_local_ref(&fixup.label) {
                    assert!(fixup.at + 4 <= out.len());
                    let word = u32::from_le_bytes(out[fixup.at..fixup.at + 4].try_into().expect("four bytes"));
                    let kind = if word == 0x9400_0000 {
                        RelocKind::A64Call26
                    } else if word == 0x1400_0000 {
                        RelocKind::A64Jump26
                    } else {
                        return Err(AsmError::Unsupported(format!("branch to {}", fixup.label)));
                    };
                    relocs.push(Reloc {
                        offset: fixup.at,
                        symbol: fixup.label.clone(),
                        addend: 0,
                        kind,
                    });
                    continue;
                }
                return Err(AsmError::Unsupported(format!("branch to {}", fixup.label)));
            };
            assert!(fixup.at + 4 <= out.len());
            let delta = target as i64 - fixup.at as i64;
            let mut word = u32::from_le_bytes(out[fixup.at..fixup.at + 4].try_into().expect("four bytes"));
            let field = |bits: u32, shift: u32| -> Result<u32, AsmError> {
                let words = delta >> 2;
                let limit = 1i64 << (bits - 1);
                if !(-limit..limit).contains(&words) {
                    return Err(AsmError::Unsupported("branch too far".to_string()));
                }
                Ok(((words as u32) & ((1u32 << bits) - 1)) << shift)
            };
            word |= match fixup.kind {
                Branch::Imm26 => field(26, 0)?,
                Branch::Imm19 => field(19, 5)?,
                Branch::Imm14 => field(14, 5)?,
                Branch::Adr => {
                    if !(-(1i64 << 20)..(1i64 << 20)).contains(&delta) {
                        return Err(AsmError::Unsupported("adr too far".to_string()));
                    }
                    let value = delta as u32 & 0x1f_ffff;
                    (value & 3) << 29 | (value >> 2) << 5
                }
            };
            out[fixup.at..fixup.at + 4].copy_from_slice(&word.to_le_bytes());
        }
        Ok((out, relocs))
    }
}

fn explicit(name: &str) -> Option<u8> {
    match register(&name.to_ascii_lowercase()) {
        Some(Arg::Gpr { num, .. }) if num != ZR => Some(num),
        Some(Arg::Fp { num, .. }) => Some(VEC_BASE + num),
        _ => {
            let digits = name.strip_prefix('v')?;
            let number = digits.parse::<u8>().ok()?;
            (number < 32).then_some(VEC_BASE + number)
        }
    }
}

const GPR_ORDER: [u8; 26] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27,
];
const FRAME_BYTES: i64 = 176;
const OUT_POINTER_OFFSET: i64 = 160;

pub fn assign(block: &crate::Block) -> Result<Vec<Option<u8>>, AsmError> {
    use crate::{Class, Constraint};
    if block.operands.len() > crate::OPERANDS_MAX {
        return Err(AsmError::Unsupported(format!("{} operands", block.operands.len())));
    }
    let mut taken: Vec<u8> = Vec::new();
    let mut assigned: Vec<Option<u8>> = vec![None; block.operands.len()];
    for (index, operand) in block.operands.iter().enumerate() {
        if let Constraint::Explicit(name) = &operand.constraint {
            let Some(reg) = explicit(name) else {
                if operand.clobber_only && !operand.input {
                    continue;
                }
                return Err(AsmError::Unsupported(format!("register {name}")));
            };
            if reg == 18 && operand.clobber_only && !operand.input {
                continue;
            }
            if matches!(reg, 18 | 19 | 29 | 31) {
                return Err(AsmError::Registers(format!("operand in {name}")));
            }
            taken.push(reg);
            assigned[index] = Some(reg);
        }
    }
    for (index, operand) in block.operands.iter().enumerate() {
        let Constraint::Class(class) = operand.constraint else {
            continue;
        };
        if operand.constant.is_some() || operand.symbol.is_some() {
            continue;
        }
        let pick = match class {
            Class::Reg => GPR_ORDER.iter().copied().find(|reg| !taken.contains(reg)),
            Class::VReg => (0..32).map(|n| VEC_BASE + n).find(|reg| !taken.contains(reg)),
            Class::VRegLow16 => (0..16).map(|n| VEC_BASE + n).find(|reg| !taken.contains(reg)),
            _ => return Err(AsmError::Unsupported(format!("register class {class:?} on aarch64"))),
        };
        let Some(reg) = pick else {
            return Err(AsmError::Registers("out of registers".to_string()));
        };
        taken.push(reg);
        assigned[index] = Some(reg);
    }
    Ok(assigned)
}

pub fn render(block: &crate::Block, assigned: &[Option<u8>]) -> Result<String, AsmError> {
    let mut text = String::new();
    for piece in &block.pieces {
        match piece {
            crate::Piece::Text(s) => text.push_str(s),
            crate::Piece::Placeholder { operand, modifier } => {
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
                let Some(reg) = assigned[*operand] else {
                    return Err(AsmError::Syntax(format!("operand {operand} has no register")));
                };
                if reg >= VEC_BASE {
                    let prefix = match modifier {
                        None | Some('v') => 'v',
                        Some(c @ ('b' | 'h' | 's' | 'd' | 'q')) => *c,
                        Some(other) => return Err(AsmError::Unsupported(format!("vector modifier {other}"))),
                    };
                    text.push_str(&format!("{prefix}{}", reg - VEC_BASE));
                    continue;
                }
                match modifier {
                    None | Some('x') => text.push_str(&format!("x{reg}")),
                    Some('w') => text.push_str(&format!("w{reg}")),
                    Some(other) => return Err(AsmError::Unsupported(format!("modifier {other}"))),
                }
            }
        }
    }
    Ok(text)
}

fn symbols_of(block: &crate::Block) -> Vec<String> {
    block.operands.iter().filter_map(|operand| operand.symbol.clone()).collect()
}

pub fn assemble_naked(block: &crate::Block) -> Result<crate::Helper, AsmError> {
    if let Some(operand) = block
        .operands
        .iter()
        .find(|operand| operand.constant.is_none() && operand.symbol.is_none())
    {
        return Err(AsmError::Unsupported(format!("naked operand {operand:?}")));
    }
    let text = render(block, &vec![None; block.operands.len()])?;
    let (code, relocs) = assemble(&text, &symbols_of(block))?;
    Ok(crate::Helper { code, relocs })
}

pub fn assemble_helper(block: &crate::Block) -> Result<crate::Helper, AsmError> {
    let assigned = assign(block)?;
    let text = render(block, &assigned)?;
    let (body, body_relocs) = assemble(&text, &symbols_of(block))?;
    let slot = |index: usize| (index * crate::SLOT_BYTES) as i64;
    let mut prologue = format!("stp x29, x30, [sp, #-{FRAME_BYTES}]!\nmov x29, sp\n");
    for (position, pair) in [(19, 20), (21, 22), (23, 24), (25, 26), (27, 28)].iter().enumerate() {
        prologue.push_str(&format!("stp x{}, x{}, [sp, #{}]\n", pair.0, pair.1, 16 + 16 * position));
    }
    for (position, pair) in [(8, 9), (10, 11), (12, 13), (14, 15)].iter().enumerate() {
        prologue.push_str(&format!("stp d{}, d{}, [sp, #{}]\n", pair.0, pair.1, 96 + 16 * position));
    }
    prologue.push_str(&format!("str x1, [sp, #{OUT_POINTER_OFFSET}]\nmov x19, x0\n"));
    for (index, operand) in block.operands.iter().enumerate() {
        if !operand.input || operand.constant.is_some() || operand.symbol.is_some() {
            continue;
        }
        let reg = assigned[index].ok_or_else(|| AsmError::Registers(format!("input {index}")))?;
        if reg >= VEC_BASE {
            prologue.push_str(&format!("ldr q{}, [x19, #{}]\n", reg - VEC_BASE, slot(index)));
        } else {
            prologue.push_str(&format!("ldr x{reg}, [x19, #{}]\n", slot(index)));
        }
    }
    let (mut code, _) = assemble(&prologue, &[])?;
    let body_start = code.len();
    code.extend_from_slice(&body);
    let relocs: Vec<Reloc> = body_relocs
        .into_iter()
        .map(|reloc| Reloc {
            offset: reloc.offset + body_start,
            ..reloc
        })
        .collect();
    if block.noreturn {
        code.extend_from_slice(&0xd420_0020u32.to_le_bytes());
        return Ok(crate::Helper { code, relocs });
    }
    let mut epilogue = format!("ldr x19, [sp, #{OUT_POINTER_OFFSET}]\n");
    for (index, operand) in block.operands.iter().enumerate() {
        if !operand.output || operand.clobber_only {
            continue;
        }
        let reg = assigned[index].ok_or_else(|| AsmError::Registers(format!("output {index}")))?;
        if reg >= VEC_BASE {
            epilogue.push_str(&format!("str q{}, [x19, #{}]\n", reg - VEC_BASE, slot(index)));
        } else {
            epilogue.push_str(&format!("str x{reg}, [x19, #{}]\n", slot(index)));
        }
    }
    for (position, pair) in [(19, 20), (21, 22), (23, 24), (25, 26), (27, 28)].iter().enumerate() {
        epilogue.push_str(&format!("ldp x{}, x{}, [sp, #{}]\n", pair.0, pair.1, 16 + 16 * position));
    }
    for (position, pair) in [(8, 9), (10, 11), (12, 13), (14, 15)].iter().enumerate() {
        epilogue.push_str(&format!("ldp d{}, d{}, [sp, #{}]\n", pair.0, pair.1, 96 + 16 * position));
    }
    epilogue.push_str(&format!("ldp x29, x30, [sp], #{FRAME_BYTES}\nret\n"));
    let (tail, _) = assemble(&epilogue, &[])?;
    code.extend_from_slice(&tail);
    Ok(crate::Helper { code, relocs })
}
