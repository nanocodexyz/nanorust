use crate::{AsmError, CODE_BYTES_MAX, LABELS_MAX, Reloc, RelocKind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mem {
    pub base: Option<u8>,
    pub index: Option<(u8, u8)>,
    pub disp: i32,
    pub rip: bool,
    pub symbol: Option<u16>,
    pub segment: Option<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Decor {
    mask: u8,
    zero: bool,
    broadcast: Option<u8>,
}

impl Decor {
    fn is_empty(self) -> bool {
        self.mask == 0 && !self.zero && self.broadcast.is_none()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arg {
    Reg(u8, u8),
    Vec(u8, u16),
    Mask(u8),
    Imm(i64),
    Mem(Mem, Option<u8>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rm {
    Reg(u8),
    Mem(Mem),
}

struct Fixup {
    at: usize,
    start: usize,
    label: String,
}

pub struct Asm {
    pub out: Vec<u8>,
    labels: Vec<(String, usize)>,
    fixups: Vec<Fixup>,
    symbols: Vec<String>,
    relocs: Vec<Reloc>,
    pending: Option<(usize, u16, i32)>,
    pending_prefix: Option<u8>,
}

const RSP: u8 = 4;
const EXPR_DEPTH_MAX: u32 = 32;
const REGS_PER_EXPR_MAX: usize = 2;

fn rex_byte(w: bool, r: u8, x: u8, b: u8, force: bool) -> Option<u8> {
    let value = 0x40 | (u8::from(w) << 3) | (((r >> 3) & 1) << 2) | (((x >> 3) & 1) << 1) | ((b >> 3) & 1);
    if value != 0x40 || force { Some(value) } else { None }
}

fn rm_bits(rm: Rm) -> (u8, u8) {
    match rm {
        Rm::Reg(reg) => (0, reg),
        Rm::Mem(mem) => (mem.index.map_or(0, |(index, _)| index), mem.base.unwrap_or(0)),
    }
}

fn fits_i8(value: i64) -> bool {
    i8::try_from(value).is_ok()
}

fn sized_imm(value: i64, bytes: u8, line: &str) -> Result<i64, AsmError> {
    let bits = u32::from(bytes) * 8;
    if bits == 64 {
        return if i32::try_from(value).is_ok() {
            Ok(value)
        } else {
            Err(AsmError::Syntax(format!("immediate out of range in '{line}'")))
        };
    }
    let signed_ok = value >= -(1i64 << (bits - 1)) && value < (1i64 << (bits - 1));
    let unsigned_ok = value >= 0 && value < (1i64 << bits);
    if !signed_ok && !unsigned_ok {
        return Err(AsmError::Syntax(format!("immediate out of range in '{line}'")));
    }
    let shift = 64 - bits;
    Ok((value << shift) >> shift)
}

impl Asm {
    pub fn new() -> Asm {
        Asm {
            out: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            symbols: Vec::new(),
            relocs: Vec::new(),
            pending: None,
            pending_prefix: None,
        }
    }

    pub fn modrm(&mut self, reg: u8, rm: Rm) -> Result<(), AsmError> {
        self.modrm_scaled(reg, rm, 1)
    }

    fn modrm_scaled(&mut self, reg: u8, rm: Rm, disp8_scale: i32) -> Result<(), AsmError> {
        let mem = match rm {
            Rm::Reg(number) => {
                self.out.push(0xc0 | ((reg & 7) << 3) | (number & 7));
                return Ok(());
            }
            Rm::Mem(mem) => mem,
        };
        let swapped = nanorust_sim_core::armed(nanorust_sim_core::Canary::AsmSibScale);
        let scale_bits = |scale: u8| match scale {
            1 => Ok(0u8),
            2 => Ok(if swapped { 2 } else { 1 }),
            4 => Ok(if swapped { 1 } else { 2 }),
            8 => Ok(3),
            _ => Err(AsmError::Syntax(format!("scale {scale}"))),
        };
        if mem.rip {
            assert!(mem.base.is_none() && mem.index.is_none());
            self.out.push(((reg & 7) << 3) | 5);
            match mem.symbol {
                Some(symbol) => {
                    self.pending = Some((self.out.len(), symbol, mem.disp));
                    self.out.extend_from_slice(&[0; 4]);
                }
                None => self.out.extend_from_slice(&mem.disp.to_le_bytes()),
            }
            return Ok(());
        }
        if mem.index.is_some_and(|(index, _)| index == RSP) {
            return Err(AsmError::Unsupported("rsp as index".to_string()));
        }
        let Some(base) = mem.base else {
            self.out.push(((reg & 7) << 3) | 4);
            let (index_bits, scale) = match mem.index {
                Some((index, scale)) => (index & 7, scale_bits(scale)?),
                None => (4, 0),
            };
            self.out.push((scale << 6) | (index_bits << 3) | 5);
            self.out.extend_from_slice(&mem.disp.to_le_bytes());
            return Ok(());
        };
        let needs_sib = mem.index.is_some() || base & 7 == 4;
        let (mode, disp8) = if mem.disp == 0 && base & 7 != 5 {
            (0u8, 0i8)
        } else if disp8_scale > 0 && mem.disp % disp8_scale == 0 {
            if let Ok(scaled) = i8::try_from(mem.disp / disp8_scale) {
                (1u8, scaled)
            } else {
                (2u8, 0i8)
            }
        } else {
            (2u8, 0i8)
        };
        let rm_field = if needs_sib { 4 } else { base & 7 };
        self.out.push((mode << 6) | ((reg & 7) << 3) | rm_field);
        if needs_sib {
            let (index_bits, scale) = match mem.index {
                Some((index, scale)) => (index & 7, scale_bits(scale)?),
                None => (4, 0),
            };
            self.out.push((scale << 6) | (index_bits << 3) | (base & 7));
        }
        match mode {
            1 => self.out.push(disp8 as u8),
            2 => self.out.extend_from_slice(&mem.disp.to_le_bytes()),
            _ => {}
        }
        Ok(())
    }

    fn emit_prefixes(&mut self, rm: Rm) {
        if let Rm::Mem(mem) = rm
            && let Some(segment) = mem.segment
        {
            self.out.push(segment);
        }
        if let Some(prefix) = self.pending_prefix.take() {
            self.out.push(prefix);
        }
    }

    pub fn legacy(&mut self, enc: Legacy<'_>) -> Result<(), AsmError> {
        self.emit_prefixes(enc.rm);
        if enc.osize {
            self.out.push(0x66);
        }
        if let Some(prefix) = enc.mandatory {
            self.out.push(prefix);
        }
        let (x, b) = rm_bits(enc.rm);
        if let Some(prefix) = rex_byte(enc.w, enc.reg, x, b, enc.force_rex) {
            self.out.push(prefix);
        }
        self.out.extend_from_slice(enc.opcode);
        self.modrm(enc.reg, enc.rm)
    }

    fn vex(&mut self, enc: Vex) -> Result<(), AsmError> {
        self.emit_prefixes(enc.rm);
        let (x, b) = rm_bits(enc.rm);
        let r_bit = if enc.reg & 8 == 0 { 0x80 } else { 0 };
        let tail = (u8::from(enc.l) << 2) | enc.pp | ((!enc.vvvv & 0xf) << 3);
        if enc.map == 1 && !enc.w && x & 8 == 0 && b & 8 == 0 {
            self.out.extend_from_slice(&[0xc5, r_bit | tail]);
        } else {
            let x_bit = if x & 8 == 0 { 0x40 } else { 0 };
            let b_bit = if b & 8 == 0 { 0x20 } else { 0 };
            self.out
                .extend_from_slice(&[0xc4, r_bit | x_bit | b_bit | enc.map, (u8::from(enc.w) << 7) | tail]);
        }
        self.out.push(enc.opcode);
        self.modrm(enc.reg, enc.rm)
    }

    fn evex(&mut self, enc: Evex) -> Result<(), AsmError> {
        assert!((1..=3).contains(&enc.map));
        assert!(enc.pp <= 3);
        assert!(enc.ll <= 2);
        assert!(enc.aaa <= 7);
        assert!(enc.reg < 32);
        assert!(enc.vvvv < 32);
        self.emit_prefixes(enc.rm);
        let (x_bit, b_bit) = match enc.rm {
            Rm::Reg(number) => {
                assert!(number < 32);
                (if number & 16 == 0 { 0x40 } else { 0 }, if number & 8 == 0 { 0x20 } else { 0 })
            }
            Rm::Mem(mem) => {
                let index = mem.index.map_or(0, |(idx, _)| idx);
                let base = mem.base.unwrap_or(0);
                (if index & 8 == 0 { 0x40 } else { 0 }, if base & 8 == 0 { 0x20 } else { 0 })
            }
        };
        let r_bit = if enc.reg & 8 == 0 { 0x80 } else { 0 };
        let rp_bit = if enc.reg & 16 == 0 { 0x10 } else { 0 };
        let p0 = r_bit | x_bit | b_bit | rp_bit | (enc.map & 0x03);
        let p1 = (u8::from(enc.w) << 7) | ((!enc.vvvv & 0x0f) << 3) | 0x04 | (enc.pp & 0x03);
        let vp_bit = if enc.vvvv & 16 == 0 { 0x08 } else { 0 };
        let p2 = (u8::from(enc.z) << 7) | ((enc.ll & 0x03) << 5) | (u8::from(enc.b) << 4) | vp_bit | (enc.aaa & 0x07);
        self.out.extend_from_slice(&[0x62, p0, p1, p2, enc.opcode]);
        self.modrm_scaled(enc.reg, enc.rm, enc.disp8_scale)
    }

    fn int(&mut self, bytes: u8, opcode: &[u8], reg: u8, reg_gpr: bool, rm: Rm) -> Result<(), AsmError> {
        let byte_reg = |number: u8| bytes == 1 && (4..8).contains(&number);
        let force_rex = (reg_gpr && byte_reg(reg)) || matches!(rm, Rm::Reg(number) if byte_reg(number));
        self.legacy(Legacy {
            osize: bytes == 2,
            mandatory: None,
            w: bytes == 8,
            opcode,
            reg,
            rm,
            force_rex,
        })
    }

    fn imm(&mut self, value: i64, bytes: u8) {
        let all = value.to_le_bytes();
        self.out.extend_from_slice(&all[..usize::from(bytes)]);
    }

    pub fn push(&mut self, gpr: u8) {
        if gpr >= 8 {
            self.out.push(0x41);
        }
        self.out.push(0x50 + (gpr & 7));
    }

    pub fn pop(&mut self, gpr: u8) {
        if gpr >= 8 {
            self.out.push(0x41);
        }
        self.out.push(0x58 + (gpr & 7));
    }

    pub fn mov_load(&mut self, dst: u8, base: u8, disp: i32) -> Result<(), AsmError> {
        let mem = Mem {
            base: Some(base),
            index: None,
            disp,
            rip: false,
            symbol: None,
            segment: None,
        };
        self.int(8, &[0x8b], dst, true, Rm::Mem(mem))
    }

    pub fn mov_store(&mut self, base: u8, disp: i32, src: u8) -> Result<(), AsmError> {
        let mem = Mem {
            base: Some(base),
            index: None,
            disp,
            rip: false,
            symbol: None,
            segment: None,
        };
        self.int(8, &[0x89], src, true, Rm::Mem(mem))
    }

    pub fn vec_move(&mut self, opcode: u8, xmm: u8, base: u8, disp: i32) -> Result<(), AsmError> {
        let mem = Mem {
            base: Some(base),
            index: None,
            disp,
            rip: false,
            symbol: None,
            segment: None,
        };
        self.legacy(Legacy {
            osize: false,
            mandatory: Some(0xf3),
            w: false,
            opcode: &[0x0f, opcode],
            reg: xmm,
            rm: Rm::Mem(mem),
            force_rex: false,
        })
    }

    pub fn ymm_move(&mut self, store: bool, ymm: u8, base: u8, disp: i32) -> Result<(), AsmError> {
        let mem = Mem {
            base: Some(base),
            index: None,
            disp,
            rip: false,
            symbol: None,
            segment: None,
        };
        self.vex(Vex {
            pp: PF3,
            map: M0F,
            w: false,
            l: true,
            vvvv: 0,
            opcode: if store { 0x7f } else { 0x6f },
            reg: ymm,
            rm: Rm::Mem(mem),
        })
    }

    pub fn evex_vec_move(&mut self, store: bool, wide: bool, reg: u8, base: u8, disp: i32) -> Result<(), AsmError> {
        let mem = Mem {
            base: Some(base),
            index: None,
            disp,
            rip: false,
            symbol: None,
            segment: None,
        };
        self.evex(Evex {
            pp: PF3,
            map: M0F,
            w: false,
            ll: u8::from(wide),
            vvvv: 0,
            opcode: if store { 0x7f } else { 0x6f },
            reg,
            rm: Rm::Mem(mem),
            aaa: 0,
            z: false,
            b: false,
            disp8_scale: if wide { 32 } else { 16 },
        })
    }

    pub fn add_rsp(&mut self, amount: i32) -> Result<(), AsmError> {
        self.int(8, &[0x81], 0, false, Rm::Reg(RSP))?;
        self.imm(i64::from(amount), 4);
        Ok(())
    }
}

pub struct Legacy<'a> {
    pub osize: bool,
    pub mandatory: Option<u8>,
    pub w: bool,
    pub opcode: &'a [u8],
    pub reg: u8,
    pub rm: Rm,
    pub force_rex: bool,
}

struct Vex {
    pp: u8,
    map: u8,
    w: bool,
    l: bool,
    vvvv: u8,
    opcode: u8,
    reg: u8,
    rm: Rm,
}

struct Evex {
    pp: u8,
    map: u8,
    w: bool,
    ll: u8,
    vvvv: u8,
    opcode: u8,
    reg: u8,
    rm: Rm,
    aaa: u8,
    z: bool,
    b: bool,
    disp8_scale: i32,
}

#[derive(Clone, Debug, Default)]
struct Lin {
    constant: i128,
    regs: Vec<(u8, u8, i128)>,
    rip: bool,
    symbol: Option<u16>,
}

struct Expr<'a> {
    tokens: Vec<&'a str>,
    at: usize,
    symbols: &'a mut Vec<String>,
}

fn tokenize(text: &str) -> Result<Vec<&str>, AsmError> {
    let mut tokens = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' || c == b'$' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.' || bytes[i] == b'$') {
                i += 1;
            }
            tokens.push(&text[start..i]);
            continue;
        }
        if (c == b'<' || c == b'>') && bytes.get(i + 1) == Some(&c) {
            tokens.push(&text[i..i + 2]);
            i += 2;
            continue;
        }
        if b"+-*/()~&|^".contains(&c) {
            tokens.push(&text[i..i + 1]);
            i += 1;
            continue;
        }
        return Err(AsmError::Syntax(format!("character '{}' in '{text}'", c as char)));
    }
    Ok(tokens)
}

fn parse_number(text: &str) -> Option<i128> {
    let lower = text.to_ascii_lowercase();
    if let Some(hex) = lower.strip_prefix("0x") {
        return u64::from_str_radix(hex, 16).ok().map(i128::from);
    }
    if let Some(binary) = lower.strip_prefix("0b") {
        return u64::from_str_radix(binary, 2).ok().map(i128::from);
    }
    if lower.starts_with(|c: char| c.is_ascii_digit()) {
        if let Some(hex) = lower.strip_suffix('h') {
            return u64::from_str_radix(hex, 16).ok().map(i128::from);
        }
        return lower.parse::<u64>().ok().map(i128::from);
    }
    None
}

fn constant(value: i128) -> Lin {
    Lin {
        constant: value,
        ..Lin::default()
    }
}

impl<'a> Expr<'a> {
    fn peek(&self) -> Option<&'a str> {
        self.tokens.get(self.at).copied()
    }

    fn sum(&mut self, depth: u32) -> Result<Lin, AsmError> {
        let mut left = self.product(depth)?;
        while let Some(op) = self.peek().filter(|op| matches!(*op, "+" | "-" | "&" | "|" | "^")) {
            self.at += 1;
            let right = self.product(depth)?;
            left = match op {
                "+" => add_lin(left, right, 1)?,
                "-" => add_lin(left, right, -1)?,
                _ => {
                    let (a, b) = (constant_of(&left)?, constant_of(&right)?);
                    constant(match op {
                        "&" => a & b,
                        "|" => a | b,
                        _ => a ^ b,
                    })
                }
            };
        }
        Ok(left)
    }

    fn product(&mut self, depth: u32) -> Result<Lin, AsmError> {
        let mut left = self.unary(depth)?;
        while let Some(op) = self.peek().filter(|op| matches!(*op, "*" | "/" | "<<" | ">>")) {
            self.at += 1;
            let right = self.unary(depth)?;
            left = match op {
                "*" => {
                    if is_constant(&left) {
                        scale_lin(right, left.constant)?
                    } else if is_constant(&right) {
                        scale_lin(left, right.constant)?
                    } else {
                        return Err(AsmError::Syntax("register times register".to_string()));
                    }
                }
                _ => {
                    let (a, b) = (constant_of(&left)?, constant_of(&right)?);
                    constant(match op {
                        "/" if b != 0 => a / b,
                        "<<" if (0..64).contains(&b) => a << b,
                        ">>" if (0..64).contains(&b) => a >> b,
                        _ => return Err(AsmError::Syntax(format!("operator {op}"))),
                    })
                }
            };
        }
        Ok(left)
    }

    fn unary(&mut self, depth: u32) -> Result<Lin, AsmError> {
        if depth > EXPR_DEPTH_MAX {
            return Err(AsmError::Syntax("expression too deep".to_string()));
        }
        let Some(token) = self.peek() else {
            return Err(AsmError::Syntax("expression ends early".to_string()));
        };
        self.at += 1;
        match token {
            "-" => scale_lin(self.unary(depth + 1)?, -1),
            "+" => self.unary(depth + 1),
            "~" => Ok(constant(!constant_of(&self.unary(depth + 1)?)?)),
            "(" => {
                let inner = self.sum(depth + 1)?;
                if self.peek() != Some(")") {
                    return Err(AsmError::Syntax("missing )".to_string()));
                }
                self.at += 1;
                Ok(inner)
            }
            _ => {
                if let Some(value) = parse_number(token) {
                    return Ok(constant(value));
                }
                let lower = token.to_ascii_lowercase();
                if let Some((gpr, bytes)) = crate::gpr_by_name(&lower) {
                    return Ok(Lin {
                        regs: vec![(gpr.0, bytes, 1)],
                        ..Lin::default()
                    });
                }
                if lower == "rip" {
                    return Ok(Lin {
                        rip: true,
                        ..Lin::default()
                    });
                }
                if let Some(index) = self.symbols.iter().position(|symbol| symbol == token) {
                    return Ok(Lin {
                        symbol: Some(index as u16),
                        ..Lin::default()
                    });
                }
                let is_ident = is_numeric_local_ref(token)
                    || token
                        .as_bytes()
                        .first()
                        .is_some_and(|&c| c.is_ascii_alphabetic() || c == b'_' || c == b'.' || c == b'$');
                if is_ident && self.symbols.len() < u16::MAX as usize {
                    let index = self.symbols.len() as u16;
                    self.symbols.push(token.to_string());
                    return Ok(Lin {
                        symbol: Some(index),
                        ..Lin::default()
                    });
                }
                Err(AsmError::Syntax(format!("term {token}")))
            }
        }
    }
}

fn is_constant(lin: &Lin) -> bool {
    lin.regs.is_empty() && !lin.rip && lin.symbol.is_none()
}

fn add_lin(mut left: Lin, right: Lin, sign: i128) -> Result<Lin, AsmError> {
    if sign < 0 && (right.rip || right.symbol.is_some()) {
        return Err(AsmError::Syntax("negated symbol or rip".to_string()));
    }
    if (left.rip && right.rip) || (left.symbol.is_some() && right.symbol.is_some()) {
        return Err(AsmError::Syntax("two symbols or rip in one address".to_string()));
    }
    left.constant = left.constant.wrapping_add(right.constant.wrapping_mul(sign));
    for (reg, bytes, coeff) in right.regs {
        left.regs.push((reg, bytes, coeff * sign));
    }
    left.rip |= right.rip;
    left.symbol = left.symbol.or(right.symbol);
    Ok(left)
}

fn scale_lin(mut lin: Lin, factor: i128) -> Result<Lin, AsmError> {
    if factor != 1 && (lin.rip || lin.symbol.is_some()) {
        return Err(AsmError::Syntax("scaled symbol or rip".to_string()));
    }
    lin.constant = lin.constant.wrapping_mul(factor);
    for entry in &mut lin.regs {
        entry.2 *= factor;
    }
    lin.regs.retain(|(_, _, coeff)| *coeff != 0);
    Ok(lin)
}

fn constant_of(lin: &Lin) -> Result<i128, AsmError> {
    if is_constant(lin) {
        Ok(lin.constant)
    } else {
        Err(AsmError::Syntax("register or symbol in constant expression".to_string()))
    }
}

fn eval(text: &str, symbols: &mut Vec<String>) -> Result<Lin, AsmError> {
    let mut expr = Expr {
        tokens: tokenize(text)?,
        at: 0,
        symbols,
    };
    let lin = expr.sum(0)?;
    if expr.at != expr.tokens.len() {
        return Err(AsmError::Syntax(format!("expression '{text}'")));
    }
    if lin.regs.len() > REGS_PER_EXPR_MAX {
        return Err(AsmError::Syntax(format!("too many registers in '{text}'")));
    }
    Ok(lin)
}

pub(crate) fn const_expr(text: &str) -> Result<i64, AsmError> {
    let mut symbols = Vec::new();
    let lin = eval(text, &mut symbols)?;
    wrap_i64(constant_of(&lin)?)
}

fn wrap_i64(value: i128) -> Result<i64, AsmError> {
    if value < i128::from(i64::MIN) || value > i128::from(u64::MAX) {
        return Err(AsmError::Syntax(format!("number {value} out of range")));
    }
    Ok(value as i64)
}

fn segment_prefix(name: &str) -> Option<u8> {
    match name {
        "es" => Some(0x26),
        "cs" => Some(0x2e),
        "ss" => Some(0x36),
        "ds" => Some(0x3e),
        "fs" => Some(0x64),
        "gs" => Some(0x65),
        _ => None,
    }
}

fn strip_segment(text: &str) -> Option<(u8, &str)> {
    let (prefix, rest) = text.split_once(':')?;
    let seg = segment_prefix(prefix.trim())?;
    Some((seg, rest.trim_start()))
}

fn parse_mem(inner: &str, outer: &str, size: Option<u8>, segment: Option<u8>, symbols: &mut Vec<String>) -> Result<Arg, AsmError> {
    let text = if outer.trim().is_empty() {
        inner.to_string()
    } else {
        format!("({outer}) + {inner}")
    };
    let lin = eval(&text, symbols)?;
    let disp = i32::try_from(wrap_i64(lin.constant)?).map_err(|_| AsmError::Syntax(format!("displacement in [{inner}]")))?;
    let mut mem = Mem {
        base: None,
        index: None,
        disp,
        rip: lin.rip,
        symbol: lin.symbol,
        segment,
    };
    if lin.rip {
        if !lin.regs.is_empty() {
            return Err(AsmError::Syntax(format!("rip with registers in [{inner}]")));
        }
        return Ok(Arg::Mem(mem, size));
    }
    if lin.symbol.is_some() {
        return Err(AsmError::Unsupported(format!("absolute symbol address [{inner}]")));
    }
    let mut ones: Vec<u8> = Vec::new();
    for (reg, bytes, coeff) in &lin.regs {
        if *bytes != 8 {
            return Err(AsmError::Unsupported(format!("address register size in [{inner}]")));
        }
        match coeff {
            1 => ones.push(*reg),
            2 | 4 | 8 => {
                if mem.index.is_some() {
                    return Err(AsmError::Syntax(format!("two index registers in [{inner}]")));
                }
                mem.index = Some((*reg, *coeff as u8));
            }
            _ => return Err(AsmError::Syntax(format!("scale {coeff} in [{inner}]"))),
        }
    }
    match (ones.as_slice(), mem.index) {
        ([], _) => {}
        ([base], _) => mem.base = Some(*base),
        ([first, second], None) => {
            let (base, index) = if *second == RSP { (*second, *first) } else { (*first, *second) };
            mem.base = Some(base);
            mem.index = Some((index, 1));
        }
        _ => return Err(AsmError::Syntax(format!("address [{inner}]"))),
    }
    Ok(Arg::Mem(mem, size))
}

fn vec_by_name(name: &str) -> Option<(u8, u16)> {
    let (digits, bits) = if let Some(digits) = name.strip_prefix("xmm") {
        (digits, 128)
    } else if let Some(digits) = name.strip_prefix("ymm") {
        (digits, 256)
    } else {
        (name.strip_prefix("zmm")?, 512)
    };
    let number = digits.parse::<u8>().ok()?;
    (number < 32).then_some((number, bits))
}

fn mask_by_name(name: &str) -> Option<u8> {
    let digits = name.strip_prefix('k')?;
    let number = digits.parse::<u8>().ok()?;
    (number < 8).then_some(number)
}

fn strip_braces(text: &str) -> Result<(&str, Decor), AsmError> {
    let mut rest = text.trim_end();
    let mut decor = Decor::default();
    let mut saw_mask = false;
    while let Some(before_close) = rest.strip_suffix('}') {
        let Some(open) = before_close.rfind('{') else {
            return Err(AsmError::Syntax(format!("unmatched '}}' in '{text}'")));
        };
        let raw_tag = before_close[open + 1..].trim();
        let tag = raw_tag.strip_prefix('%').unwrap_or(raw_tag).to_ascii_lowercase();
        match tag.as_str() {
            "z" => {
                if decor.zero {
                    return Err(AsmError::Syntax(format!("duplicate {{z}} in '{text}'")));
                }
                decor.zero = true;
            }
            "1to2" | "1to4" | "1to8" | "1to16" | "1to32" => {
                if decor.broadcast.is_some() {
                    return Err(AsmError::Syntax(format!("duplicate broadcast in '{text}'")));
                }
                let factor = tag[3..].parse::<u8>().expect("valid broadcast factor");
                decor.broadcast = Some(factor);
            }
            other => {
                if let Some(mask) = mask_by_name(other) {
                    if saw_mask {
                        return Err(AsmError::Syntax(format!("duplicate opmask in '{text}'")));
                    }
                    saw_mask = true;
                    decor.mask = mask;
                } else {
                    return Err(AsmError::Unsupported(format!("decorator {{{raw_tag}}}")));
                }
            }
        }
        rest = before_close[..open].trim_end();
    }
    Ok((rest, decor))
}

fn parse_arg(text: &str, symbols: &mut Vec<String>) -> Result<(Arg, Decor), AsmError> {
    let (trimmed, decor) = strip_braces(text.trim())?;
    let lower = trimmed.to_ascii_lowercase();
    let sizes = [
        ("byte", 1u8),
        ("word", 2),
        ("dword", 4),
        ("qword", 8),
        ("xmmword", 16),
        ("oword", 16),
        ("ymmword", 32),
        ("zmmword", 64),
    ];
    let mut size = None;
    let mut rest = lower.as_str();
    for (name, bytes) in sizes {
        if let Some(after) = rest.strip_prefix(name) {
            let after = after.trim_start();
            if let Some(after) = after.strip_prefix("ptr") {
                size = Some(bytes);
                rest = after.trim_start();
                break;
            }
            if after.starts_with('[') || strip_segment(after).is_some() {
                size = Some(bytes);
                rest = after;
                break;
            }
        }
    }
    let mut segment = None;
    if let Some((seg, after)) = strip_segment(rest) {
        segment = Some(seg);
        rest = after;
    }
    let original = &trimmed[lower.len() - rest.len()..];
    if let Some(open) = rest.find('[') {
        let Some(close) = rest.rfind(']') else {
            return Err(AsmError::Syntax(format!("operand {text}")));
        };
        if close < open || !rest[close + 1..].trim().is_empty() {
            return Err(AsmError::Syntax(format!("operand {text}")));
        }
        return Ok((
            parse_mem(&original[open + 1..close], &original[..open], size, segment, symbols)?,
            decor,
        ));
    }
    if let Some(seg) = segment {
        let lin = eval(original, symbols)?;
        let disp = i32::try_from(wrap_i64(constant_of(&lin)?)?).map_err(|_| AsmError::Syntax(format!("displacement in '{text}'")))?;
        return Ok((
            Arg::Mem(
                Mem {
                    base: None,
                    index: None,
                    disp,
                    rip: false,
                    symbol: None,
                    segment: Some(seg),
                },
                size,
            ),
            decor,
        ));
    }
    if let Some((gpr, bytes)) = crate::gpr_by_name(rest) {
        return Ok((Arg::Reg(gpr.0, bytes), decor));
    }
    if let Some((number, bits)) = vec_by_name(rest) {
        return Ok((Arg::Vec(number, bits), decor));
    }
    if let Some(mask) = mask_by_name(rest) {
        return Ok((Arg::Mask(mask), decor));
    }
    let lin = eval(rest, symbols)?;
    Ok((Arg::Imm(wrap_i64(constant_of(&lin)?)?), decor))
}

fn split_args(text: &str) -> Vec<String> {
    let mut args = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '[' | '(' | '{' => depth += 1,
            ']' | ')' | '}' => depth -= 1,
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

fn condition(suffix: &str) -> Option<u8> {
    Some(match suffix {
        "o" => 0x0,
        "no" => 0x1,
        "b" | "c" | "nae" => 0x2,
        "ae" | "nb" | "nc" => 0x3,
        "e" | "z" => 0x4,
        "ne" | "nz" => 0x5,
        "be" | "na" => 0x6,
        "a" | "nbe" => 0x7,
        "s" => 0x8,
        "ns" => 0x9,
        "p" | "pe" => 0xa,
        "np" | "po" => 0xb,
        "l" | "nge" => 0xc,
        "ge" | "nl" => 0xd,
        "le" | "ng" => 0xe,
        "g" | "nle" => 0xf,
        _ => return None,
    })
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
        "rcl" => 2,
        "rcr" => 3,
        "shl" | "sal" => 4,
        "shr" => 5,
        "sar" => 7,
        _ => return None,
    })
}

fn fixed(mnemonic: &str) -> Option<&'static [u8]> {
    Some(match mnemonic {
        "syscall" => &[0x0f, 0x05],
        "cpuid" => &[0x0f, 0xa2],
        "rdtsc" => &[0x0f, 0x31],
        "rdpmc" => &[0x0f, 0x33],
        "rdtscp" => &[0x0f, 0x01, 0xf9],
        "xgetbv" => &[0x0f, 0x01, 0xd0],
        "pause" => &[0xf3, 0x90],
        "nop" => &[0x90],
        "ud2" => &[0x0f, 0x0b],
        "int3" => &[0xcc],
        "hlt" => &[0xf4],
        "lfence" => &[0x0f, 0xae, 0xe8],
        "mfence" => &[0x0f, 0xae, 0xf0],
        "sfence" => &[0x0f, 0xae, 0xf8],
        "cld" => &[0xfc],
        "std" => &[0xfd],
        "clc" => &[0xf8],
        "stc" => &[0xf9],
        "cmc" => &[0xf5],
        "ret" => &[0xc3],
        "leave" => &[0xc9],
        "cqo" => &[0x48, 0x99],
        "cdq" => &[0x99],
        "cdqe" => &[0x48, 0x98],
        "cwde" => &[0x98],
        "lahf" => &[0x9f],
        "sahf" => &[0x9e],
        "pushfq" => &[0x9c],
        "popfq" => &[0x9d],
        "movsb" => &[0xa4],
        "movsq" => &[0x48, 0xa5],
        "stosb" => &[0xaa],
        "stosq" => &[0x48, 0xab],
        "lodsb" => &[0xac],
        "vzeroall" => &[0xc5, 0xfc, 0x77],
        "vzeroupper" => &[0xc5, 0xf8, 0x77],
        "endbr64" => &[0xf3, 0x0f, 0x1e, 0xfa],
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Form {
    Rm,
    RmI,
    Mr,
    MrI,
    RGpr,
    RGprOnly,
    RGprI,
    GprR,
    GprMr,
    GprMrI,
    ShImm(u8),
    R4,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tuple {
    Fv32,
    Fv64,
    Fvm,
    T1s8,
    T1s16,
    T1s32,
    T1s64,
    T2,
    T4,
    T8,
    Hv32,
    Hvm,
    Qvm,
    Ovm,
    M128,
    Movddup,
}

#[derive(Clone, Copy, Debug)]
struct EvexEntry {
    name: &'static str,
    pp: u8,
    map: u8,
    opcode: u8,
    form: Form,
    nds: bool,
    w: bool,
    tuple: Tuple,
    min_bits: u16,
    same_width: bool,
}

#[allow(clippy::too_many_arguments)]
const fn ev(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, nds: bool, w: bool, tuple: Tuple) -> EvexEntry {
    EvexEntry {
        name,
        pp,
        map,
        opcode,
        form,
        nds,
        w,
        tuple,
        min_bits: 128,
        same_width: true,
    }
}

#[allow(clippy::too_many_arguments)]
const fn ev_min(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, nds: bool, w: bool, tuple: Tuple, min_bits: u16) -> EvexEntry {
    EvexEntry {
        min_bits,
        ..ev(name, pp, map, opcode, form, nds, w, tuple)
    }
}

#[allow(clippy::too_many_arguments)]
const fn ev_mix(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, nds: bool, w: bool, tuple: Tuple, min_bits: u16) -> EvexEntry {
    EvexEntry {
        min_bits,
        same_width: false,
        ..ev(name, pp, map, opcode, form, nds, w, tuple)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VexKind {
    No,
    Nds,
    Two,
    Either,
    Only,
    OnlyTwo,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    name: &'static str,
    pp: u8,
    map: u8,
    opcode: u8,
    form: Form,
    vex: VexKind,
    w: bool,
    wsize: bool,
}

const fn e(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, vex: VexKind) -> Entry {
    Entry {
        name,
        pp,
        map,
        opcode,
        form,
        vex,
        w: false,
        wsize: false,
    }
}

const fn ew(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, vex: VexKind) -> Entry {
    Entry {
        w: true,
        ..e(name, pp, map, opcode, form, vex)
    }
}

const fn es(name: &'static str, pp: u8, map: u8, opcode: u8, form: Form, vex: VexKind) -> Entry {
    Entry {
        wsize: true,
        ..e(name, pp, map, opcode, form, vex)
    }
}

const P66: u8 = 1;
const PF3: u8 = 2;
const PF2: u8 = 3;
const M0F: u8 = 1;
const M38: u8 = 2;
const M3A: u8 = 3;

use Form::{GprMr, GprMrI, GprR, Mr, MrI, R4, RGpr, RGprI, RGprOnly, Rm as RmF, RmI, ShImm};
use VexKind::{Either, Nds, No, Only, OnlyTwo, Two};

const TABLE: &[Entry] = &[
    e("paddb", P66, M0F, 0xfc, RmF, Nds),
    e("paddw", P66, M0F, 0xfd, RmF, Nds),
    e("paddd", P66, M0F, 0xfe, RmF, Nds),
    e("paddq", P66, M0F, 0xd4, RmF, Nds),
    e("psubb", P66, M0F, 0xf8, RmF, Nds),
    e("psubw", P66, M0F, 0xf9, RmF, Nds),
    e("psubd", P66, M0F, 0xfa, RmF, Nds),
    e("psubq", P66, M0F, 0xfb, RmF, Nds),
    e("paddsb", P66, M0F, 0xec, RmF, Nds),
    e("paddsw", P66, M0F, 0xed, RmF, Nds),
    e("paddusb", P66, M0F, 0xdc, RmF, Nds),
    e("paddusw", P66, M0F, 0xdd, RmF, Nds),
    e("psubsb", P66, M0F, 0xe8, RmF, Nds),
    e("psubsw", P66, M0F, 0xe9, RmF, Nds),
    e("psubusb", P66, M0F, 0xd8, RmF, Nds),
    e("psubusw", P66, M0F, 0xd9, RmF, Nds),
    e("pmullw", P66, M0F, 0xd5, RmF, Nds),
    e("pmulhw", P66, M0F, 0xe5, RmF, Nds),
    e("pmulhuw", P66, M0F, 0xe4, RmF, Nds),
    e("pmuludq", P66, M0F, 0xf4, RmF, Nds),
    e("pmaddwd", P66, M0F, 0xf5, RmF, Nds),
    e("psadbw", P66, M0F, 0xf6, RmF, Nds),
    e("pavgb", P66, M0F, 0xe0, RmF, Nds),
    e("pavgw", P66, M0F, 0xe3, RmF, Nds),
    e("pminub", P66, M0F, 0xda, RmF, Nds),
    e("pmaxub", P66, M0F, 0xde, RmF, Nds),
    e("pminsw", P66, M0F, 0xea, RmF, Nds),
    e("pmaxsw", P66, M0F, 0xee, RmF, Nds),
    e("pand", P66, M0F, 0xdb, RmF, Nds),
    e("pandn", P66, M0F, 0xdf, RmF, Nds),
    e("por", P66, M0F, 0xeb, RmF, Nds),
    e("pxor", P66, M0F, 0xef, RmF, Nds),
    e("pcmpeqb", P66, M0F, 0x74, RmF, Nds),
    e("pcmpeqw", P66, M0F, 0x75, RmF, Nds),
    e("pcmpeqd", P66, M0F, 0x76, RmF, Nds),
    e("pcmpgtb", P66, M0F, 0x64, RmF, Nds),
    e("pcmpgtw", P66, M0F, 0x65, RmF, Nds),
    e("pcmpgtd", P66, M0F, 0x66, RmF, Nds),
    e("punpcklbw", P66, M0F, 0x60, RmF, Nds),
    e("punpcklwd", P66, M0F, 0x61, RmF, Nds),
    e("punpckldq", P66, M0F, 0x62, RmF, Nds),
    e("punpcklqdq", P66, M0F, 0x6c, RmF, Nds),
    e("punpckhbw", P66, M0F, 0x68, RmF, Nds),
    e("punpckhwd", P66, M0F, 0x69, RmF, Nds),
    e("punpckhdq", P66, M0F, 0x6a, RmF, Nds),
    e("punpckhqdq", P66, M0F, 0x6d, RmF, Nds),
    e("packsswb", P66, M0F, 0x63, RmF, Nds),
    e("packuswb", P66, M0F, 0x67, RmF, Nds),
    e("packssdw", P66, M0F, 0x6b, RmF, Nds),
    e("psrlw", P66, M0F, 0xd1, RmF, Nds),
    e("psrld", P66, M0F, 0xd2, RmF, Nds),
    e("psrlq", P66, M0F, 0xd3, RmF, Nds),
    e("psraw", P66, M0F, 0xe1, RmF, Nds),
    e("psrad", P66, M0F, 0xe2, RmF, Nds),
    e("psllw", P66, M0F, 0xf1, RmF, Nds),
    e("pslld", P66, M0F, 0xf2, RmF, Nds),
    e("psllq", P66, M0F, 0xf3, RmF, Nds),
    e("psrlw", P66, M0F, 0x71, ShImm(2), Nds),
    e("psraw", P66, M0F, 0x71, ShImm(4), Nds),
    e("psllw", P66, M0F, 0x71, ShImm(6), Nds),
    e("psrld", P66, M0F, 0x72, ShImm(2), Nds),
    e("psrad", P66, M0F, 0x72, ShImm(4), Nds),
    e("pslld", P66, M0F, 0x72, ShImm(6), Nds),
    e("psrlq", P66, M0F, 0x73, ShImm(2), Nds),
    e("psrldq", P66, M0F, 0x73, ShImm(3), Nds),
    e("psllq", P66, M0F, 0x73, ShImm(6), Nds),
    e("pslldq", P66, M0F, 0x73, ShImm(7), Nds),
    e("pshufd", P66, M0F, 0x70, RmI, Two),
    e("pshufhw", PF3, M0F, 0x70, RmI, Two),
    e("pshuflw", PF2, M0F, 0x70, RmI, Two),
    e("pshufb", P66, M38, 0x00, RmF, Nds),
    e("phaddw", P66, M38, 0x01, RmF, Nds),
    e("phaddd", P66, M38, 0x02, RmF, Nds),
    e("pmaddubsw", P66, M38, 0x04, RmF, Nds),
    e("psignb", P66, M38, 0x08, RmF, Nds),
    e("pmulhrsw", P66, M38, 0x0b, RmF, Nds),
    e("ptest", P66, M38, 0x17, RmF, Two),
    e("pabsb", P66, M38, 0x1c, RmF, Two),
    e("pabsw", P66, M38, 0x1d, RmF, Two),
    e("pabsd", P66, M38, 0x1e, RmF, Two),
    e("pmovsxbw", P66, M38, 0x20, RmF, Two),
    e("pmovsxwd", P66, M38, 0x23, RmF, Two),
    e("pmovsxdq", P66, M38, 0x25, RmF, Two),
    e("pmovzxbw", P66, M38, 0x30, RmF, Two),
    e("pmovzxbd", P66, M38, 0x31, RmF, Two),
    e("pmovzxwd", P66, M38, 0x33, RmF, Two),
    e("pmovzxdq", P66, M38, 0x35, RmF, Two),
    e("pmuldq", P66, M38, 0x28, RmF, Nds),
    e("pcmpeqq", P66, M38, 0x29, RmF, Nds),
    e("packusdw", P66, M38, 0x2b, RmF, Nds),
    e("pcmpgtq", P66, M38, 0x37, RmF, Nds),
    e("pminsb", P66, M38, 0x38, RmF, Nds),
    e("pminsd", P66, M38, 0x39, RmF, Nds),
    e("pminuw", P66, M38, 0x3a, RmF, Nds),
    e("pminud", P66, M38, 0x3b, RmF, Nds),
    e("pmaxsb", P66, M38, 0x3c, RmF, Nds),
    e("pmaxsd", P66, M38, 0x3d, RmF, Nds),
    e("pmaxuw", P66, M38, 0x3e, RmF, Nds),
    e("pmaxud", P66, M38, 0x3f, RmF, Nds),
    e("pmulld", P66, M38, 0x40, RmF, Nds),
    e("aesimc", P66, M38, 0xdb, RmF, Two),
    e("aesenc", P66, M38, 0xdc, RmF, Nds),
    e("aesenclast", P66, M38, 0xdd, RmF, Nds),
    e("aesdec", P66, M38, 0xde, RmF, Nds),
    e("aesdeclast", P66, M38, 0xdf, RmF, Nds),
    e("sha1nexte", 0, M38, 0xc8, RmF, No),
    e("sha1msg1", 0, M38, 0xc9, RmF, No),
    e("sha1msg2", 0, M38, 0xca, RmF, No),
    e("sha256rnds2", 0, M38, 0xcb, RmF, No),
    e("sha256msg1", 0, M38, 0xcc, RmF, No),
    e("sha256msg2", 0, M38, 0xcd, RmF, No),
    e("sha1rnds4", 0, M3A, 0xcc, RmI, No),
    e("roundps", P66, M3A, 0x08, RmI, Two),
    e("roundpd", P66, M3A, 0x09, RmI, Two),
    e("roundss", P66, M3A, 0x0a, RmI, Nds),
    e("roundsd", P66, M3A, 0x0b, RmI, Nds),
    e("blendps", P66, M3A, 0x0c, RmI, Nds),
    e("blendpd", P66, M3A, 0x0d, RmI, Nds),
    e("pblendw", P66, M3A, 0x0e, RmI, Nds),
    e("palignr", P66, M3A, 0x0f, RmI, Nds),
    e("pextrb", P66, M3A, 0x14, GprMrI, Two),
    e("pextrd", P66, M3A, 0x16, GprMrI, Two),
    ew("pextrq", P66, M3A, 0x16, GprMrI, Two),
    e("pinsrb", P66, M3A, 0x20, RGprI, Nds),
    e("insertps", P66, M3A, 0x21, RmI, Nds),
    e("pinsrd", P66, M3A, 0x22, RGprI, Nds),
    ew("pinsrq", P66, M3A, 0x22, RGprI, Nds),
    e("dpps", P66, M3A, 0x40, RmI, Nds),
    e("mpsadbw", P66, M3A, 0x42, RmI, Nds),
    e("pclmulqdq", P66, M3A, 0x44, RmI, Nds),
    e("aeskeygenassist", P66, M3A, 0xdf, RmI, Two),
    e("pinsrw", P66, M0F, 0xc4, RGprI, Nds),
    e("pextrw", P66, M0F, 0xc5, GprMrI, Two),
    e("pmovmskb", P66, M0F, 0xd7, GprR, Two),
    e("movmskps", 0, M0F, 0x50, GprR, Two),
    e("movmskpd", P66, M0F, 0x50, GprR, Two),
    e("movdqa", P66, M0F, 0x6f, RmF, Two),
    e("movdqa", P66, M0F, 0x7f, Mr, Two),
    e("movdqu", PF3, M0F, 0x6f, RmF, Two),
    e("movdqu", PF3, M0F, 0x7f, Mr, Two),
    e("movaps", 0, M0F, 0x28, RmF, Two),
    e("movaps", 0, M0F, 0x29, Mr, Two),
    e("movapd", P66, M0F, 0x28, RmF, Two),
    e("movapd", P66, M0F, 0x29, Mr, Two),
    e("movups", 0, M0F, 0x10, RmF, Two),
    e("movups", 0, M0F, 0x11, Mr, Two),
    e("movupd", P66, M0F, 0x10, RmF, Two),
    e("movupd", P66, M0F, 0x11, Mr, Two),
    e("movss", PF3, M0F, 0x10, RmF, Either),
    e("movss", PF3, M0F, 0x11, Mr, Two),
    e("movsd", PF2, M0F, 0x10, RmF, Either),
    e("movsd", PF2, M0F, 0x11, Mr, Two),
    e("movq", PF3, M0F, 0x7e, RmF, Two),
    e("movq", P66, M0F, 0xd6, Mr, Two),
    ew("movq", P66, M0F, 0x6e, RGpr, Two),
    ew("movq", P66, M0F, 0x7e, GprMr, Two),
    e("movd", P66, M0F, 0x6e, RGpr, Two),
    e("movd", P66, M0F, 0x7e, GprMr, Two),
    e("movhpd", P66, M0F, 0x16, RmF, Nds),
    e("movhpd", P66, M0F, 0x17, Mr, Two),
    e("movlpd", P66, M0F, 0x12, RmF, Nds),
    e("movlpd", P66, M0F, 0x13, Mr, Two),
    e("movhps", 0, M0F, 0x16, RmF, Nds),
    e("movhps", 0, M0F, 0x17, Mr, Two),
    e("movlps", 0, M0F, 0x12, RmF, Nds),
    e("movlps", 0, M0F, 0x13, Mr, Two),
    e("movhlps", 0, M0F, 0x12, RmF, Nds),
    e("movlhps", 0, M0F, 0x16, RmF, Nds),
    e("movsldup", PF3, M0F, 0x12, RmF, Two),
    e("movshdup", PF3, M0F, 0x16, RmF, Two),
    e("movddup", PF2, M0F, 0x12, RmF, Two),
    e("sqrtps", 0, M0F, 0x51, RmF, Two),
    e("sqrtpd", P66, M0F, 0x51, RmF, Two),
    e("sqrtss", PF3, M0F, 0x51, RmF, Nds),
    e("sqrtsd", PF2, M0F, 0x51, RmF, Nds),
    e("andps", 0, M0F, 0x54, RmF, Nds),
    e("andpd", P66, M0F, 0x54, RmF, Nds),
    e("andnps", 0, M0F, 0x55, RmF, Nds),
    e("andnpd", P66, M0F, 0x55, RmF, Nds),
    e("orps", 0, M0F, 0x56, RmF, Nds),
    e("orpd", P66, M0F, 0x56, RmF, Nds),
    e("xorps", 0, M0F, 0x57, RmF, Nds),
    e("xorpd", P66, M0F, 0x57, RmF, Nds),
    e("addps", 0, M0F, 0x58, RmF, Nds),
    e("addpd", P66, M0F, 0x58, RmF, Nds),
    e("addss", PF3, M0F, 0x58, RmF, Nds),
    e("addsd", PF2, M0F, 0x58, RmF, Nds),
    e("mulps", 0, M0F, 0x59, RmF, Nds),
    e("mulpd", P66, M0F, 0x59, RmF, Nds),
    e("mulss", PF3, M0F, 0x59, RmF, Nds),
    e("mulsd", PF2, M0F, 0x59, RmF, Nds),
    e("subps", 0, M0F, 0x5c, RmF, Nds),
    e("subpd", P66, M0F, 0x5c, RmF, Nds),
    e("subss", PF3, M0F, 0x5c, RmF, Nds),
    e("subsd", PF2, M0F, 0x5c, RmF, Nds),
    e("minps", 0, M0F, 0x5d, RmF, Nds),
    e("minpd", P66, M0F, 0x5d, RmF, Nds),
    e("minss", PF3, M0F, 0x5d, RmF, Nds),
    e("minsd", PF2, M0F, 0x5d, RmF, Nds),
    e("divps", 0, M0F, 0x5e, RmF, Nds),
    e("divpd", P66, M0F, 0x5e, RmF, Nds),
    e("divss", PF3, M0F, 0x5e, RmF, Nds),
    e("divsd", PF2, M0F, 0x5e, RmF, Nds),
    e("maxps", 0, M0F, 0x5f, RmF, Nds),
    e("maxpd", P66, M0F, 0x5f, RmF, Nds),
    e("maxss", PF3, M0F, 0x5f, RmF, Nds),
    e("maxsd", PF2, M0F, 0x5f, RmF, Nds),
    e("unpcklps", 0, M0F, 0x14, RmF, Nds),
    e("unpckhps", 0, M0F, 0x15, RmF, Nds),
    e("unpcklpd", P66, M0F, 0x14, RmF, Nds),
    e("unpckhpd", P66, M0F, 0x15, RmF, Nds),
    e("shufps", 0, M0F, 0xc6, RmI, Nds),
    e("shufpd", P66, M0F, 0xc6, RmI, Nds),
    e("cmpps", 0, M0F, 0xc2, RmI, Nds),
    e("cmppd", P66, M0F, 0xc2, RmI, Nds),
    e("cmpss", PF3, M0F, 0xc2, RmI, Nds),
    e("cmpsd", PF2, M0F, 0xc2, RmI, Nds),
    e("ucomiss", 0, M0F, 0x2e, RmF, Two),
    e("ucomisd", P66, M0F, 0x2e, RmF, Two),
    e("comiss", 0, M0F, 0x2f, RmF, Two),
    e("comisd", P66, M0F, 0x2f, RmF, Two),
    e("cvtss2sd", PF3, M0F, 0x5a, RmF, Nds),
    e("cvtsd2ss", PF2, M0F, 0x5a, RmF, Nds),
    e("cvtps2pd", 0, M0F, 0x5a, RmF, Two),
    e("cvtpd2ps", P66, M0F, 0x5a, RmF, Two),
    e("cvtdq2ps", 0, M0F, 0x5b, RmF, Two),
    e("cvtps2dq", P66, M0F, 0x5b, RmF, Two),
    e("cvttps2dq", PF3, M0F, 0x5b, RmF, Two),
    e("cvtdq2pd", PF3, M0F, 0xe6, RmF, Two),
    e("cvttpd2dq", P66, M0F, 0xe6, RmF, Two),
    es("cvtsi2ss", PF3, M0F, 0x2a, RGpr, Nds),
    es("cvtsi2sd", PF2, M0F, 0x2a, RGpr, Nds),
    es("cvttss2si", PF3, M0F, 0x2c, GprR, Two),
    es("cvttsd2si", PF2, M0F, 0x2c, GprR, Two),
    es("cvtss2si", PF3, M0F, 0x2d, GprR, Two),
    es("cvtsd2si", PF2, M0F, 0x2d, GprR, Two),
    e("vperm2i128", P66, M3A, 0x46, RmI, Only),
    e("vperm2f128", P66, M3A, 0x06, RmI, Only),
    ew("vpermq", P66, M3A, 0x00, RmI, OnlyTwo),
    ew("vpermpd", P66, M3A, 0x01, RmI, OnlyTwo),
    e("vpermd", P66, M38, 0x36, RmF, Only),
    e("vpermps", P66, M38, 0x16, RmF, Only),
    e("vpblendd", P66, M3A, 0x02, RmI, Only),
    e("vinserti128", P66, M3A, 0x38, RmI, Only),
    e("vinsertf128", P66, M3A, 0x18, RmI, Only),
    e("vextracti128", P66, M3A, 0x39, MrI, OnlyTwo),
    e("vextractf128", P66, M3A, 0x19, MrI, OnlyTwo),
    e("vpbroadcastb", P66, M38, 0x78, RmF, OnlyTwo),
    e("vpbroadcastw", P66, M38, 0x79, RmF, OnlyTwo),
    e("vpbroadcastd", P66, M38, 0x58, RmF, OnlyTwo),
    e("vpbroadcastq", P66, M38, 0x59, RmF, OnlyTwo),
    e("vbroadcastss", P66, M38, 0x18, RmF, OnlyTwo),
    e("vbroadcastsd", P66, M38, 0x19, RmF, OnlyTwo),
    e("vbroadcasti128", P66, M38, 0x5a, RmF, OnlyTwo),
    e("vpsrlvd", P66, M38, 0x45, RmF, Only),
    ew("vpsrlvq", P66, M38, 0x45, RmF, Only),
    e("vpsravd", P66, M38, 0x46, RmF, Only),
    e("vpsllvd", P66, M38, 0x47, RmF, Only),
    ew("vpsllvq", P66, M38, 0x47, RmF, Only),
    e("vblendvps", P66, M3A, 0x4a, R4, Only),
    e("vblendvpd", P66, M3A, 0x4b, R4, Only),
    e("vpblendvb", P66, M3A, 0x4c, R4, Only),
];

use Tuple::{Fv32, Fv64, Fvm, Hv32, Hvm, M128, Movddup, Ovm, Qvm, T1s8, T1s16, T1s32, T1s64, T2, T4, T8};

const EVEX_TABLE: &[EvexEntry] = &[
    ev("vmovdqu8", PF2, M0F, 0x6f, RmF, false, false, Fvm),
    ev("vmovdqu8", PF2, M0F, 0x7f, Mr, false, false, Fvm),
    ev("vmovdqu16", PF2, M0F, 0x6f, RmF, false, true, Fvm),
    ev("vmovdqu16", PF2, M0F, 0x7f, Mr, false, true, Fvm),
    ev("vmovdqu32", PF3, M0F, 0x6f, RmF, false, false, Fvm),
    ev("vmovdqu32", PF3, M0F, 0x7f, Mr, false, false, Fvm),
    ev("vmovdqu64", PF3, M0F, 0x6f, RmF, false, true, Fvm),
    ev("vmovdqu64", PF3, M0F, 0x7f, Mr, false, true, Fvm),
    ev("vmovdqa32", P66, M0F, 0x6f, RmF, false, false, Fvm),
    ev("vmovdqa32", P66, M0F, 0x7f, Mr, false, false, Fvm),
    ev("vmovdqa64", P66, M0F, 0x6f, RmF, false, true, Fvm),
    ev("vmovdqa64", P66, M0F, 0x7f, Mr, false, true, Fvm),
    ev("vmovaps", 0, M0F, 0x28, RmF, false, false, Fvm),
    ev("vmovaps", 0, M0F, 0x29, Mr, false, false, Fvm),
    ev("vmovapd", P66, M0F, 0x28, RmF, false, true, Fvm),
    ev("vmovapd", P66, M0F, 0x29, Mr, false, true, Fvm),
    ev("vmovups", 0, M0F, 0x10, RmF, false, false, Fvm),
    ev("vmovups", 0, M0F, 0x11, Mr, false, false, Fvm),
    ev("vmovupd", P66, M0F, 0x10, RmF, false, true, Fvm),
    ev("vmovupd", P66, M0F, 0x11, Mr, false, true, Fvm),
    ev_mix("vmovss", PF3, M0F, 0x10, RmF, true, false, T1s32, 128),
    ev_mix("vmovss", PF3, M0F, 0x10, RmF, false, false, T1s32, 128),
    ev_mix("vmovss", PF3, M0F, 0x11, Mr, false, false, T1s32, 128),
    ev_mix("vmovsd", PF2, M0F, 0x10, RmF, true, true, T1s64, 128),
    ev_mix("vmovsd", PF2, M0F, 0x10, RmF, false, true, T1s64, 128),
    ev_mix("vmovsd", PF2, M0F, 0x11, Mr, false, true, T1s64, 128),
    ev_mix("vmovd", P66, M0F, 0x6e, RGpr, false, false, T1s32, 128),
    ev_mix("vmovd", P66, M0F, 0x7e, GprMr, false, false, T1s32, 128),
    ev_mix("vmovq", PF3, M0F, 0x7e, RmF, false, true, T1s64, 128),
    ev_mix("vmovq", P66, M0F, 0xd6, Mr, false, true, T1s64, 128),
    ev_mix("vmovq", P66, M0F, 0x6e, RGprOnly, false, true, T1s64, 128),
    ev_mix("vmovq", P66, M0F, 0x7e, GprMr, false, true, T1s64, 128),
    ev("vmovsldup", PF3, M0F, 0x12, RmF, false, false, Fvm),
    ev("vmovshdup", PF3, M0F, 0x16, RmF, false, false, Fvm),
    ev_mix("vmovddup", PF2, M0F, 0x12, RmF, false, true, Movddup, 128),
    ev("vpaddb", P66, M0F, 0xfc, RmF, true, false, Fvm),
    ev("vpaddw", P66, M0F, 0xfd, RmF, true, false, Fvm),
    ev("vpaddd", P66, M0F, 0xfe, RmF, true, false, Fv32),
    ev("vpaddq", P66, M0F, 0xd4, RmF, true, true, Fv64),
    ev("vpsubb", P66, M0F, 0xf8, RmF, true, false, Fvm),
    ev("vpsubw", P66, M0F, 0xf9, RmF, true, false, Fvm),
    ev("vpsubd", P66, M0F, 0xfa, RmF, true, false, Fv32),
    ev("vpsubq", P66, M0F, 0xfb, RmF, true, true, Fv64),
    ev("vpaddsb", P66, M0F, 0xec, RmF, true, false, Fvm),
    ev("vpaddsw", P66, M0F, 0xed, RmF, true, false, Fvm),
    ev("vpaddusb", P66, M0F, 0xdc, RmF, true, false, Fvm),
    ev("vpaddusw", P66, M0F, 0xdd, RmF, true, false, Fvm),
    ev("vpsubsb", P66, M0F, 0xe8, RmF, true, false, Fvm),
    ev("vpsubsw", P66, M0F, 0xe9, RmF, true, false, Fvm),
    ev("vpsubusb", P66, M0F, 0xd8, RmF, true, false, Fvm),
    ev("vpsubusw", P66, M0F, 0xd9, RmF, true, false, Fvm),
    ev("vpmullw", P66, M0F, 0xd5, RmF, true, false, Fvm),
    ev("vpmulhw", P66, M0F, 0xe5, RmF, true, false, Fvm),
    ev("vpmulhuw", P66, M0F, 0xe4, RmF, true, false, Fvm),
    ev("vpmulhrsw", P66, M38, 0x0b, RmF, true, false, Fvm),
    ev("vpmuludq", P66, M0F, 0xf4, RmF, true, true, Fv64),
    ev("vpmuldq", P66, M38, 0x28, RmF, true, true, Fv64),
    ev("vpmulld", P66, M38, 0x40, RmF, true, false, Fv32),
    ev("vpmullq", P66, M38, 0x40, RmF, true, true, Fv64),
    ev("vpmaddwd", P66, M0F, 0xf5, RmF, true, false, Fvm),
    ev("vpmaddubsw", P66, M38, 0x04, RmF, true, false, Fvm),
    ev("vpsadbw", P66, M0F, 0xf6, RmF, true, false, Fvm),
    ev("vpavgb", P66, M0F, 0xe0, RmF, true, false, Fvm),
    ev("vpavgw", P66, M0F, 0xe3, RmF, true, false, Fvm),
    ev("vpabsb", P66, M38, 0x1c, RmF, false, false, Fvm),
    ev("vpabsw", P66, M38, 0x1d, RmF, false, false, Fvm),
    ev("vpabsd", P66, M38, 0x1e, RmF, false, false, Fv32),
    ev("vpabsq", P66, M38, 0x1f, RmF, false, true, Fv64),
    ev("vpminsb", P66, M38, 0x38, RmF, true, false, Fvm),
    ev("vpminsw", P66, M0F, 0xea, RmF, true, false, Fvm),
    ev("vpminsd", P66, M38, 0x39, RmF, true, false, Fv32),
    ev("vpminsq", P66, M38, 0x39, RmF, true, true, Fv64),
    ev("vpminub", P66, M0F, 0xda, RmF, true, false, Fvm),
    ev("vpminuw", P66, M38, 0x3a, RmF, true, false, Fvm),
    ev("vpminud", P66, M38, 0x3b, RmF, true, false, Fv32),
    ev("vpminuq", P66, M38, 0x3b, RmF, true, true, Fv64),
    ev("vpmaxsb", P66, M38, 0x3c, RmF, true, false, Fvm),
    ev("vpmaxsw", P66, M0F, 0xee, RmF, true, false, Fvm),
    ev("vpmaxsd", P66, M38, 0x3d, RmF, true, false, Fv32),
    ev("vpmaxsq", P66, M38, 0x3d, RmF, true, true, Fv64),
    ev("vpmaxub", P66, M0F, 0xde, RmF, true, false, Fvm),
    ev("vpmaxuw", P66, M38, 0x3e, RmF, true, false, Fvm),
    ev("vpmaxud", P66, M38, 0x3f, RmF, true, false, Fv32),
    ev("vpmaxuq", P66, M38, 0x3f, RmF, true, true, Fv64),
    ev("vpandd", P66, M0F, 0xdb, RmF, true, false, Fv32),
    ev("vpandq", P66, M0F, 0xdb, RmF, true, true, Fv64),
    ev("vpandnd", P66, M0F, 0xdf, RmF, true, false, Fv32),
    ev("vpandnq", P66, M0F, 0xdf, RmF, true, true, Fv64),
    ev("vpord", P66, M0F, 0xeb, RmF, true, false, Fv32),
    ev("vporq", P66, M0F, 0xeb, RmF, true, true, Fv64),
    ev("vpxord", P66, M0F, 0xef, RmF, true, false, Fv32),
    ev("vpxorq", P66, M0F, 0xef, RmF, true, true, Fv64),
    ev("vpternlogd", P66, M3A, 0x25, RmI, true, false, Fv32),
    ev("vpternlogq", P66, M3A, 0x25, RmI, true, true, Fv64),
    ev("vandps", 0, M0F, 0x54, RmF, true, false, Fv32),
    ev("vandpd", P66, M0F, 0x54, RmF, true, true, Fv64),
    ev("vandnps", 0, M0F, 0x55, RmF, true, false, Fv32),
    ev("vandnpd", P66, M0F, 0x55, RmF, true, true, Fv64),
    ev("vorps", 0, M0F, 0x56, RmF, true, false, Fv32),
    ev("vorpd", P66, M0F, 0x56, RmF, true, true, Fv64),
    ev("vxorps", 0, M0F, 0x57, RmF, true, false, Fv32),
    ev("vxorpd", P66, M0F, 0x57, RmF, true, true, Fv64),
    ev("vprord", P66, M0F, 0x72, ShImm(0), true, false, Fv32),
    ev("vprorq", P66, M0F, 0x72, ShImm(0), true, true, Fv64),
    ev("vprold", P66, M0F, 0x72, ShImm(1), true, false, Fv32),
    ev("vprolq", P66, M0F, 0x72, ShImm(1), true, true, Fv64),
    ev("vpsrlw", P66, M0F, 0x71, ShImm(2), true, false, Fvm),
    ev("vpsraw", P66, M0F, 0x71, ShImm(4), true, false, Fvm),
    ev("vpsllw", P66, M0F, 0x71, ShImm(6), true, false, Fvm),
    ev("vpsrld", P66, M0F, 0x72, ShImm(2), true, false, Fv32),
    ev("vpsrad", P66, M0F, 0x72, ShImm(4), true, false, Fv32),
    ev("vpsraq", P66, M0F, 0x72, ShImm(4), true, true, Fv64),
    ev("vpslld", P66, M0F, 0x72, ShImm(6), true, false, Fv32),
    ev("vpsrlq", P66, M0F, 0x73, ShImm(2), true, true, Fv64),
    ev("vpsrldq", P66, M0F, 0x73, ShImm(3), true, false, Fvm),
    ev("vpsllq", P66, M0F, 0x73, ShImm(6), true, true, Fv64),
    ev("vpslldq", P66, M0F, 0x73, ShImm(7), true, false, Fvm),
    ev_mix("vpsrlw", P66, M0F, 0xd1, RmF, true, false, M128, 128),
    ev_mix("vpsrld", P66, M0F, 0xd2, RmF, true, false, M128, 128),
    ev_mix("vpsrlq", P66, M0F, 0xd3, RmF, true, true, M128, 128),
    ev_mix("vpsraw", P66, M0F, 0xe1, RmF, true, false, M128, 128),
    ev_mix("vpsrad", P66, M0F, 0xe2, RmF, true, false, M128, 128),
    ev_mix("vpsraq", P66, M0F, 0xe2, RmF, true, true, M128, 128),
    ev_mix("vpsllw", P66, M0F, 0xf1, RmF, true, false, M128, 128),
    ev_mix("vpslld", P66, M0F, 0xf2, RmF, true, false, M128, 128),
    ev_mix("vpsllq", P66, M0F, 0xf3, RmF, true, true, M128, 128),
    ev("vprorvd", P66, M38, 0x14, RmF, true, false, Fv32),
    ev("vprorvq", P66, M38, 0x14, RmF, true, true, Fv64),
    ev("vprolvd", P66, M38, 0x15, RmF, true, false, Fv32),
    ev("vprolvq", P66, M38, 0x15, RmF, true, true, Fv64),
    ev("vpsrlvw", P66, M38, 0x10, RmF, true, true, Fvm),
    ev("vpsravw", P66, M38, 0x11, RmF, true, true, Fvm),
    ev("vpsllvw", P66, M38, 0x12, RmF, true, true, Fvm),
    ev("vpsrlvd", P66, M38, 0x45, RmF, true, false, Fv32),
    ev("vpsrlvq", P66, M38, 0x45, RmF, true, true, Fv64),
    ev("vpsravd", P66, M38, 0x46, RmF, true, false, Fv32),
    ev("vpsravq", P66, M38, 0x46, RmF, true, true, Fv64),
    ev("vpsllvd", P66, M38, 0x47, RmF, true, false, Fv32),
    ev("vpsllvq", P66, M38, 0x47, RmF, true, true, Fv64),
    ev("vpunpcklbw", P66, M0F, 0x60, RmF, true, false, Fvm),
    ev("vpunpcklwd", P66, M0F, 0x61, RmF, true, false, Fvm),
    ev("vpunpckldq", P66, M0F, 0x62, RmF, true, false, Fv32),
    ev("vpunpcklqdq", P66, M0F, 0x6c, RmF, true, true, Fv64),
    ev("vpunpckhbw", P66, M0F, 0x68, RmF, true, false, Fvm),
    ev("vpunpckhwd", P66, M0F, 0x69, RmF, true, false, Fvm),
    ev("vpunpckhdq", P66, M0F, 0x6a, RmF, true, false, Fv32),
    ev("vpunpckhqdq", P66, M0F, 0x6d, RmF, true, true, Fv64),
    ev("vunpcklps", 0, M0F, 0x14, RmF, true, false, Fv32),
    ev("vunpckhps", 0, M0F, 0x15, RmF, true, false, Fv32),
    ev("vunpcklpd", P66, M0F, 0x14, RmF, true, true, Fv64),
    ev("vunpckhpd", P66, M0F, 0x15, RmF, true, true, Fv64),
    ev("vpacksswb", P66, M0F, 0x63, RmF, true, false, Fvm),
    ev("vpackuswb", P66, M0F, 0x67, RmF, true, false, Fvm),
    ev("vpackssdw", P66, M0F, 0x6b, RmF, true, false, Fv32),
    ev("vpackusdw", P66, M38, 0x2b, RmF, true, false, Fv32),
    ev("vpshufb", P66, M38, 0x00, RmF, true, false, Fvm),
    ev("vpshufd", P66, M0F, 0x70, RmI, false, false, Fv32),
    ev("vpshufhw", PF3, M0F, 0x70, RmI, false, false, Fvm),
    ev("vpshuflw", PF2, M0F, 0x70, RmI, false, false, Fvm),
    ev_min("vshufi32x4", P66, M3A, 0x43, RmI, true, false, Fv32, 256),
    ev_min("vshufi64x2", P66, M3A, 0x43, RmI, true, true, Fv64, 256),
    ev_min("vshuff32x4", P66, M3A, 0x23, RmI, true, false, Fv32, 256),
    ev_min("vshuff64x2", P66, M3A, 0x23, RmI, true, true, Fv64, 256),
    ev("vshufps", 0, M0F, 0xc6, RmI, true, false, Fv32),
    ev("vshufpd", P66, M0F, 0xc6, RmI, true, true, Fv64),
    ev("vpalignr", P66, M3A, 0x0f, RmI, true, false, Fvm),
    ev("valignd", P66, M3A, 0x03, RmI, true, false, Fv32),
    ev("valignq", P66, M3A, 0x03, RmI, true, true, Fv64),
    ev("vpermb", P66, M38, 0x8d, RmF, true, false, Fvm),
    ev("vpermw", P66, M38, 0x8d, RmF, true, true, Fvm),
    ev_min("vpermd", P66, M38, 0x36, RmF, true, false, Fv32, 256),
    ev_min("vpermps", P66, M38, 0x16, RmF, true, false, Fv32, 256),
    ev_min("vpermq", P66, M3A, 0x00, RmI, false, true, Fv64, 256),
    ev_min("vpermq", P66, M38, 0x36, RmF, true, true, Fv64, 256),
    ev_min("vpermpd", P66, M3A, 0x01, RmI, false, true, Fv64, 256),
    ev_min("vpermpd", P66, M38, 0x16, RmF, true, true, Fv64, 256),
    ev("vpermt2b", P66, M38, 0x7d, RmF, true, false, Fvm),
    ev("vpermt2w", P66, M38, 0x7d, RmF, true, true, Fvm),
    ev("vpermt2d", P66, M38, 0x7e, RmF, true, false, Fv32),
    ev("vpermt2q", P66, M38, 0x7e, RmF, true, true, Fv64),
    ev("vpermt2ps", P66, M38, 0x7f, RmF, true, false, Fv32),
    ev("vpermt2pd", P66, M38, 0x7f, RmF, true, true, Fv64),
    ev("vpermi2b", P66, M38, 0x75, RmF, true, false, Fvm),
    ev("vpermi2w", P66, M38, 0x75, RmF, true, true, Fvm),
    ev("vpermi2d", P66, M38, 0x76, RmF, true, false, Fv32),
    ev("vpermi2q", P66, M38, 0x76, RmF, true, true, Fv64),
    ev("vpermi2ps", P66, M38, 0x77, RmF, true, false, Fv32),
    ev("vpermi2pd", P66, M38, 0x77, RmF, true, true, Fv64),
    ev_mix("vpbroadcastb", P66, M38, 0x78, RmF, false, false, T1s8, 128),
    ev_mix("vpbroadcastb", P66, M38, 0x7a, RGprOnly, false, false, T1s8, 128),
    ev_mix("vpbroadcastw", P66, M38, 0x79, RmF, false, false, T1s16, 128),
    ev_mix("vpbroadcastw", P66, M38, 0x7b, RGprOnly, false, false, T1s16, 128),
    ev_mix("vpbroadcastd", P66, M38, 0x58, RmF, false, false, T1s32, 128),
    ev_mix("vpbroadcastd", P66, M38, 0x7c, RGprOnly, false, false, T1s32, 128),
    ev_mix("vpbroadcastq", P66, M38, 0x59, RmF, false, true, T1s64, 128),
    ev_mix("vpbroadcastq", P66, M38, 0x7c, RGprOnly, false, true, T1s64, 128),
    ev_mix("vbroadcastss", P66, M38, 0x18, RmF, false, false, T1s32, 128),
    ev_mix("vbroadcastsd", P66, M38, 0x19, RmF, false, true, T1s64, 256),
    ev_mix("vbroadcasti32x2", P66, M38, 0x59, RmF, false, false, T2, 128),
    ev_mix("vbroadcastf32x2", P66, M38, 0x19, RmF, false, false, T2, 256),
    ev_mix("vbroadcasti32x4", P66, M38, 0x5a, RmF, false, false, T4, 256),
    ev_mix("vbroadcasti64x2", P66, M38, 0x5a, RmF, false, true, T4, 256),
    ev_mix("vbroadcastf32x4", P66, M38, 0x1a, RmF, false, false, T4, 256),
    ev_mix("vbroadcastf64x2", P66, M38, 0x1a, RmF, false, true, T4, 256),
    ev_mix("vbroadcasti32x8", P66, M38, 0x5b, RmF, false, false, T8, 512),
    ev_mix("vbroadcasti64x4", P66, M38, 0x5b, RmF, false, true, T8, 512),
    ev_mix("vbroadcastf32x8", P66, M38, 0x1b, RmF, false, false, T8, 512),
    ev_mix("vbroadcastf64x4", P66, M38, 0x1b, RmF, false, true, T8, 512),
    ev_mix("vinserti32x4", P66, M3A, 0x38, RmI, true, false, T4, 256),
    ev_mix("vinserti64x2", P66, M3A, 0x38, RmI, true, true, T4, 256),
    ev_mix("vinserti32x8", P66, M3A, 0x3a, RmI, true, false, T8, 512),
    ev_mix("vinserti64x4", P66, M3A, 0x3a, RmI, true, true, T8, 512),
    ev_mix("vinsertf32x4", P66, M3A, 0x18, RmI, true, false, T4, 256),
    ev_mix("vinsertf64x2", P66, M3A, 0x18, RmI, true, true, T4, 256),
    ev_mix("vinsertf32x8", P66, M3A, 0x1a, RmI, true, false, T8, 512),
    ev_mix("vinsertf64x4", P66, M3A, 0x1a, RmI, true, true, T8, 512),
    ev_mix("vextracti32x4", P66, M3A, 0x39, MrI, false, false, T4, 256),
    ev_mix("vextracti64x2", P66, M3A, 0x39, MrI, false, true, T4, 256),
    ev_mix("vextracti32x8", P66, M3A, 0x3b, MrI, false, false, T8, 512),
    ev_mix("vextracti64x4", P66, M3A, 0x3b, MrI, false, true, T8, 512),
    ev_mix("vextractf32x4", P66, M3A, 0x19, MrI, false, false, T4, 256),
    ev_mix("vextractf64x2", P66, M3A, 0x19, MrI, false, true, T4, 256),
    ev_mix("vextractf32x8", P66, M3A, 0x1b, MrI, false, false, T8, 512),
    ev_mix("vextractf64x4", P66, M3A, 0x1b, MrI, false, true, T8, 512),
    ev_mix("vpmovsxbw", P66, M38, 0x20, RmF, false, false, Hvm, 128),
    ev_mix("vpmovsxbd", P66, M38, 0x21, RmF, false, false, Qvm, 128),
    ev_mix("vpmovsxbq", P66, M38, 0x22, RmF, false, false, Ovm, 128),
    ev_mix("vpmovsxwd", P66, M38, 0x23, RmF, false, false, Hvm, 128),
    ev_mix("vpmovsxwq", P66, M38, 0x24, RmF, false, false, Qvm, 128),
    ev_mix("vpmovsxdq", P66, M38, 0x25, RmF, false, false, Hvm, 128),
    ev_mix("vpmovzxbw", P66, M38, 0x30, RmF, false, false, Hvm, 128),
    ev_mix("vpmovzxbd", P66, M38, 0x31, RmF, false, false, Qvm, 128),
    ev_mix("vpmovzxbq", P66, M38, 0x32, RmF, false, false, Ovm, 128),
    ev_mix("vpmovzxwd", P66, M38, 0x33, RmF, false, false, Hvm, 128),
    ev_mix("vpmovzxwq", P66, M38, 0x34, RmF, false, false, Qvm, 128),
    ev_mix("vpmovzxdq", P66, M38, 0x35, RmF, false, false, Hvm, 128),
    ev("vplzcntd", P66, M38, 0x44, RmF, false, false, Fv32),
    ev("vplzcntq", P66, M38, 0x44, RmF, false, true, Fv64),
    ev("vpopcntb", P66, M38, 0x54, RmF, false, false, Fvm),
    ev("vpopcntw", P66, M38, 0x54, RmF, false, true, Fvm),
    ev("vpopcntd", P66, M38, 0x55, RmF, false, false, Fv32),
    ev("vpopcntq", P66, M38, 0x55, RmF, false, true, Fv64),
    ev("vaesenc", P66, M38, 0xdc, RmF, true, false, Fvm),
    ev("vaesenclast", P66, M38, 0xdd, RmF, true, false, Fvm),
    ev("vaesdec", P66, M38, 0xde, RmF, true, false, Fvm),
    ev("vaesdeclast", P66, M38, 0xdf, RmF, true, false, Fvm),
    ev("vpclmulqdq", P66, M3A, 0x44, RmI, true, false, Fvm),
    ev("vgf2p8affineqb", P66, M3A, 0xce, RmI, true, true, Fv64),
    ev("vgf2p8affineinvqb", P66, M3A, 0xcf, RmI, true, true, Fv64),
    ev("vgf2p8mulb", P66, M38, 0xcf, RmF, true, false, Fvm),
    ev("vaddps", 0, M0F, 0x58, RmF, true, false, Fv32),
    ev("vaddpd", P66, M0F, 0x58, RmF, true, true, Fv64),
    ev_mix("vaddss", PF3, M0F, 0x58, RmF, true, false, T1s32, 128),
    ev_mix("vaddsd", PF2, M0F, 0x58, RmF, true, true, T1s64, 128),
    ev("vsubps", 0, M0F, 0x5c, RmF, true, false, Fv32),
    ev("vsubpd", P66, M0F, 0x5c, RmF, true, true, Fv64),
    ev_mix("vsubss", PF3, M0F, 0x5c, RmF, true, false, T1s32, 128),
    ev_mix("vsubsd", PF2, M0F, 0x5c, RmF, true, true, T1s64, 128),
    ev("vmulps", 0, M0F, 0x59, RmF, true, false, Fv32),
    ev("vmulpd", P66, M0F, 0x59, RmF, true, true, Fv64),
    ev_mix("vmulss", PF3, M0F, 0x59, RmF, true, false, T1s32, 128),
    ev_mix("vmulsd", PF2, M0F, 0x59, RmF, true, true, T1s64, 128),
    ev("vdivps", 0, M0F, 0x5e, RmF, true, false, Fv32),
    ev("vdivpd", P66, M0F, 0x5e, RmF, true, true, Fv64),
    ev_mix("vdivss", PF3, M0F, 0x5e, RmF, true, false, T1s32, 128),
    ev_mix("vdivsd", PF2, M0F, 0x5e, RmF, true, true, T1s64, 128),
    ev("vminps", 0, M0F, 0x5d, RmF, true, false, Fv32),
    ev("vminpd", P66, M0F, 0x5d, RmF, true, true, Fv64),
    ev_mix("vminss", PF3, M0F, 0x5d, RmF, true, false, T1s32, 128),
    ev_mix("vminsd", PF2, M0F, 0x5d, RmF, true, true, T1s64, 128),
    ev("vmaxps", 0, M0F, 0x5f, RmF, true, false, Fv32),
    ev("vmaxpd", P66, M0F, 0x5f, RmF, true, true, Fv64),
    ev_mix("vmaxss", PF3, M0F, 0x5f, RmF, true, false, T1s32, 128),
    ev_mix("vmaxsd", PF2, M0F, 0x5f, RmF, true, true, T1s64, 128),
    ev("vsqrtps", 0, M0F, 0x51, RmF, false, false, Fv32),
    ev("vsqrtpd", P66, M0F, 0x51, RmF, false, true, Fv64),
    ev_mix("vsqrtss", PF3, M0F, 0x51, RmF, true, false, T1s32, 128),
    ev_mix("vsqrtsd", PF2, M0F, 0x51, RmF, true, true, T1s64, 128),
    ev_mix("vcvtps2pd", 0, M0F, 0x5a, RmF, false, false, Hv32, 128),
    ev_mix("vcvtdq2pd", PF3, M0F, 0xe6, RmF, false, false, Hv32, 128),
    ev("vcvtdq2ps", 0, M0F, 0x5b, RmF, false, false, Fv32),
    ev("vcvtps2dq", P66, M0F, 0x5b, RmF, false, false, Fv32),
    ev("vcvttps2dq", PF3, M0F, 0x5b, RmF, false, false, Fv32),
];

fn fma_opcode(mnemonic: &str) -> Option<(u8, bool)> {
    let rest = mnemonic.strip_prefix("vf")?;
    let (kind, rest) = ["nmadd", "nmsub", "madd", "msub"]
        .iter()
        .find_map(|kind| rest.strip_prefix(kind).map(|rest| (*kind, rest)))?;
    let (order, suffix) = rest.split_at_checked(3)?;
    let base = match order {
        "132" => 0x96,
        "213" => 0xa6,
        "231" => 0xb6,
        _ => return None,
    };
    let kind_offset = match kind {
        "madd" => 2,
        "msub" => 4,
        "nmadd" => 6,
        _ => 8,
    };
    let (scalar, wide) = match suffix {
        "ps" => (0, false),
        "pd" => (0, true),
        "ss" => (1, false),
        "sd" => (1, true),
        _ => return None,
    };
    Some((base + kind_offset + scalar, wide))
}

fn fma4_opcode(mnemonic: &str) -> Option<u8> {
    Some(match mnemonic {
        "vfmaddps" => 0x68,
        "vfmaddpd" => 0x69,
        "vfmaddss" => 0x6a,
        "vfmaddsd" => 0x6b,
        _ => return None,
    })
}

fn map_bytes(map: u8, opcode: u8) -> Vec<u8> {
    match map {
        M38 => vec![0x0f, 0x38, opcode],
        M3A => vec![0x0f, 0x3a, opcode],
        _ => vec![0x0f, opcode],
    }
}

fn vec_rm(arg: &Arg) -> Option<Rm> {
    match arg {
        Arg::Vec(number, _) => Some(Rm::Reg(*number)),
        Arg::Mem(mem, _) => Some(Rm::Mem(*mem)),
        _ => None,
    }
}

fn gpr_rm(arg: &Arg) -> Option<(Rm, bool)> {
    match arg {
        Arg::Reg(number, bytes) => Some((Rm::Reg(*number), *bytes == 8)),
        Arg::Mem(mem, size) => Some((Rm::Mem(*mem), *size == Some(8))),
        _ => None,
    }
}

struct Picked {
    reg: u8,
    rm: Rm,
    imm: Option<u8>,
    w: bool,
}

fn imm8(arg: &Arg) -> Option<u8> {
    match arg {
        Arg::Imm(value) if (-128..256).contains(value) => Some(*value as u8),
        _ => None,
    }
}

fn pick(entry: &Entry, args: &[Arg]) -> Option<Picked> {
    let w = entry.w;
    let picked = |reg: u8, rm: Rm, imm: Option<u8>, w: bool| Some(Picked { reg, rm, imm, w });
    match (entry.form, args) {
        (Form::Rm, [Arg::Vec(dst, _), src]) => picked(*dst, vec_rm(src)?, None, w),
        (Form::Rm, [Arg::Vec(dst, _), src, Arg::Vec(0, 128)])
            if matches!(entry.name, "sha256rnds2" | "pblendvb" | "blendvps" | "blendvpd") =>
        {
            picked(*dst, vec_rm(src)?, None, w)
        }
        (Form::RmI, [Arg::Vec(dst, _), src, imm]) => picked(*dst, vec_rm(src)?, Some(imm8(imm)?), w),
        (Form::Mr, [Arg::Mem(mem, _), Arg::Vec(src, _)]) => picked(*src, Rm::Mem(*mem), None, w),
        (Form::MrI, [dst, Arg::Vec(src, _), imm]) => picked(*src, vec_rm(dst)?, Some(imm8(imm)?), w),
        (Form::RGpr, [Arg::Vec(dst, _), src]) => {
            let (rm, wide) = gpr_rm(src)?;
            if entry.w && !matches!(src, Arg::Reg(_, 8)) {
                return None;
            }
            picked(*dst, rm, None, w || (entry.wsize && wide))
        }
        (Form::RGprI, [Arg::Vec(dst, _), src, imm]) => picked(*dst, gpr_rm(src)?.0, Some(imm8(imm)?), w),
        (Form::GprR, [Arg::Reg(dst, bytes), src]) => picked(*dst, vec_rm(src)?, None, w || (entry.wsize && *bytes == 8)),
        (Form::GprMr, [dst, Arg::Vec(src, _)]) => {
            if entry.w && !matches!(dst, Arg::Reg(_, 8)) {
                return None;
            }
            picked(*src, gpr_rm(dst)?.0, None, w)
        }
        (Form::GprMrI, [dst, Arg::Vec(src, _), imm]) => {
            let (rm, _) = gpr_rm(dst)?;
            if entry.opcode == 0xc5 {
                let Rm::Reg(number) = rm else {
                    return None;
                };
                return picked(number, Rm::Reg(*src), Some(imm8(imm)?), w);
            }
            picked(*src, rm, Some(imm8(imm)?), w)
        }
        (Form::ShImm(digit), [Arg::Vec(dst, _), imm]) => picked(digit, Rm::Reg(*dst), Some(imm8(imm)?), w),
        _ => None,
    }
}

fn vex_entry(asm: &mut Asm, entry: &Entry, args: &[Arg], wide: bool) -> Result<bool, AsmError> {
    let ymm_only = entry.name.starts_with("vinsert") || entry.name.starts_with("vextract") || entry.name.starts_with("vperm");
    if ymm_only && !wide && entry.name != "vpermilps" {
        return Ok(false);
    }
    if let Form::ShImm(digit) = entry.form {
        let [Arg::Vec(dst, _), src, imm] = args else {
            return Ok(false);
        };
        let (Some(rm), Some(imm)) = (vec_rm(src), imm8(imm)) else {
            return Ok(false);
        };
        asm.vex(Vex {
            pp: entry.pp,
            map: entry.map,
            w: entry.w,
            l: wide,
            vvvv: *dst,
            opcode: entry.opcode,
            reg: digit,
            rm,
        })?;
        asm.out.push(imm);
        return Ok(true);
    }
    if entry.form == Form::R4 {
        let [Arg::Vec(dst, _), Arg::Vec(src1, _), src2, Arg::Vec(src3, _)] = args else {
            return Ok(false);
        };
        let Some(rm) = vec_rm(src2) else {
            return Ok(false);
        };
        asm.vex(Vex {
            pp: entry.pp,
            map: entry.map,
            w: false,
            l: wide,
            vvvv: *src1,
            opcode: entry.opcode,
            reg: *dst,
            rm,
        })?;
        asm.out.push(src3 << 4);
        return Ok(true);
    }
    let three = match entry.vex {
        Nds | Only => true,
        Two | OnlyTwo | No => false,
        Either => args.len() == 3,
    };
    let (vvvv, rest): (u8, Vec<Arg>) = if three {
        let [dst, Arg::Vec(src1, _), tail @ ..] = args else {
            return Ok(false);
        };
        let mut list = vec![*dst];
        list.extend_from_slice(tail);
        (*src1, list)
    } else {
        (0, args.to_vec())
    };
    let Some(picked) = pick(entry, &rest) else {
        return Ok(false);
    };
    asm.vex(Vex {
        pp: entry.pp,
        map: entry.map,
        w: picked.w,
        l: wide,
        vvvv,
        opcode: entry.opcode,
        reg: picked.reg,
        rm: picked.rm,
    })?;
    if let Some(imm) = picked.imm {
        asm.out.push(imm);
    }
    Ok(true)
}

fn legacy_entry(asm: &mut Asm, entry: &Entry, args: &[Arg]) -> Result<bool, AsmError> {
    let Some(picked) = pick(entry, args) else {
        return Ok(false);
    };
    let mandatory = match entry.pp {
        P66 => Some(0x66),
        PF3 => Some(0xf3),
        PF2 => Some(0xf2),
        _ => None,
    };
    let opcode = map_bytes(entry.map, entry.opcode);
    asm.legacy(Legacy {
        osize: false,
        mandatory,
        w: picked.w,
        opcode: &opcode,
        reg: picked.reg,
        rm: picked.rm,
        force_rex: false,
    })?;
    if let Some(imm) = picked.imm {
        asm.out.push(imm);
    }
    Ok(true)
}

#[allow(clippy::type_complexity)]
fn check_decors(args: &[Arg], decors: &[Decor]) -> Result<(u8, bool, Option<(usize, u8)>), AsmError> {
    let mut mask = 0u8;
    let mut zero = false;
    let mut broadcast: Option<(usize, u8)> = None;
    for (i, decor) in decors.iter().enumerate() {
        if decor.mask != 0 || decor.zero {
            if i != 0 {
                return Err(AsmError::Syntax("opmask only allowed on destination operand".to_string()));
            }
            if decor.zero && decor.mask == 0 {
                return Err(AsmError::Syntax("zeroing requires an opmask register".to_string()));
            }
            if decor.zero && matches!(args.first(), Some(Arg::Mem(..))) {
                return Err(AsmError::Syntax("zeroing not allowed on memory destination".to_string()));
            }
            mask = decor.mask;
            zero = decor.zero;
        }
        if let Some(factor) = decor.broadcast {
            if broadcast.is_some() {
                return Err(AsmError::Syntax("multiple broadcast decorators".to_string()));
            }
            if !matches!(args.get(i), Some(Arg::Mem(..))) {
                return Err(AsmError::Syntax("broadcast only allowed on memory operand".to_string()));
            }
            broadcast = Some((i, factor));
        }
    }
    Ok((mask, zero, broadcast))
}

fn evex_disp8_scale(tuple: Tuple, vec_bits: u16, broadcast: Option<u8>) -> Option<i32> {
    let vec_bytes = i32::from(vec_bits / 8);
    if let Some(factor) = broadcast {
        return match tuple {
            Tuple::Fv32 if u16::from(factor) == vec_bits / 32 => Some(4),
            Tuple::Fv64 if u16::from(factor) == vec_bits / 64 => Some(8),
            Tuple::Hv32 if u16::from(factor) == vec_bits / 64 => Some(4),
            _ => None,
        };
    }
    Some(match tuple {
        Tuple::Fv32 | Tuple::Fv64 | Tuple::Fvm => vec_bytes,
        Tuple::T1s8 => 1,
        Tuple::T1s16 => 2,
        Tuple::T1s32 => 4,
        Tuple::T1s64 | Tuple::T2 => 8,
        Tuple::T4 | Tuple::M128 => 16,
        Tuple::T8 => 32,
        Tuple::Hv32 | Tuple::Hvm => vec_bytes / 2,
        Tuple::Qvm => vec_bytes / 4,
        Tuple::Ovm => vec_bytes / 8,
        Tuple::Movddup => {
            if vec_bits == 128 {
                8
            } else {
                vec_bytes
            }
        }
    })
}

fn evex_entry(
    asm: &mut Asm,
    entry: &EvexEntry,
    args: &[Arg],
    mask: u8,
    zero: bool,
    broadcast: Option<(usize, u8)>,
) -> Result<bool, AsmError> {
    let mut vec_bits: Option<u16> = None;
    for arg in args {
        if let Arg::Vec(_, bits) = *arg {
            if entry.same_width {
                if let Some(prev) = vec_bits
                    && prev != bits
                {
                    return Ok(false);
                }
                vec_bits = Some(bits);
            } else {
                vec_bits = Some(vec_bits.map_or(bits, |prev| prev.max(bits)));
            }
        }
    }
    let Some(vec_bits) = vec_bits else {
        return Ok(false);
    };
    if vec_bits < entry.min_bits {
        return Ok(false);
    }
    let ll = match vec_bits {
        128 => 0u8,
        256 => 1u8,
        512 => 2u8,
        _ => return Ok(false),
    };
    let Some(disp8_scale) = evex_disp8_scale(entry.tuple, vec_bits, broadcast.map(|(_, f)| f)) else {
        return Ok(false);
    };
    for (idx, arg) in args.iter().enumerate() {
        if let Arg::Mem(_, Some(sz)) = *arg {
            if broadcast.is_some_and(|(b_idx, _)| b_idx == idx) {
                if i32::from(sz) != disp8_scale {
                    return Ok(false);
                }
            } else if entry.same_width && u16::from(sz) * 8 != vec_bits {
                return Ok(false);
            }
        }
    }
    if let Form::ShImm(digit) = entry.form {
        let [Arg::Vec(dst, _), src, imm] = args else {
            return Ok(false);
        };
        let (Some(rm), Some(imm)) = (vec_rm(src), imm8(imm)) else {
            return Ok(false);
        };
        if broadcast.is_some_and(|(b_idx, _)| b_idx != 1) {
            return Ok(false);
        }
        asm.evex(Evex {
            pp: entry.pp,
            map: entry.map,
            w: entry.w,
            ll,
            vvvv: *dst,
            opcode: entry.opcode,
            reg: digit,
            rm,
            aaa: mask,
            z: zero,
            b: broadcast.is_some(),
            disp8_scale,
        })?;
        asm.out.push(imm);
        return Ok(true);
    }
    let (vvvv, rest, rm_arg_idx): (u8, Vec<Arg>, usize) = if entry.nds {
        let [dst, Arg::Vec(src1, _), tail @ ..] = args else {
            return Ok(false);
        };
        let mut list = vec![*dst];
        list.extend_from_slice(tail);
        (*src1, list, 2)
    } else {
        let rm_idx = match entry.form {
            Form::Mr | Form::MrI | Form::GprMr => 0,
            _ => 1,
        };
        (0, args.to_vec(), rm_idx)
    };
    let (reg, rm, imm) = match (entry.form, rest.as_slice()) {
        (Form::Rm, [Arg::Vec(dst, _), src]) => {
            if matches!(entry.name, "vmovss" | "vmovsd") && !entry.nds && !matches!(src, Arg::Mem(..)) {
                return Ok(false);
            }
            let Some(rm) = vec_rm(src) else {
                return Ok(false);
            };
            (*dst, rm, None)
        }
        (Form::RmI, [Arg::Vec(dst, _), src, imm]) => {
            let (Some(rm), Some(imm)) = (vec_rm(src), imm8(imm)) else {
                return Ok(false);
            };
            (*dst, rm, Some(imm))
        }
        (Form::Mr, [Arg::Mem(mem, _), Arg::Vec(src, _)]) => (*src, Rm::Mem(*mem), None),
        (Form::MrI, [dst, Arg::Vec(src, _), imm]) => {
            let (Some(rm), Some(imm)) = (vec_rm(dst), imm8(imm)) else {
                return Ok(false);
            };
            (*src, rm, Some(imm))
        }
        (Form::RGpr, [Arg::Vec(dst, _), src]) => {
            let expected = if entry.w { 8 } else { 4 };
            if let Arg::Reg(_, bytes) = src
                && *bytes != expected
            {
                return Ok(false);
            }
            let Some((rm, _)) = gpr_rm(src) else {
                return Ok(false);
            };
            (*dst, rm, None)
        }
        (Form::RGprOnly, [Arg::Vec(dst, _), Arg::Reg(src, bytes)]) => {
            let expected = if entry.w { 8 } else { 4 };
            if *bytes != expected {
                return Ok(false);
            }
            (*dst, Rm::Reg(*src), None)
        }
        (Form::GprMr, [dst, Arg::Vec(src, _)]) => {
            let expected = if entry.w { 8 } else { 4 };
            if let Arg::Reg(_, bytes) = dst
                && *bytes != expected
            {
                return Ok(false);
            }
            let Some((rm, _)) = gpr_rm(dst) else {
                return Ok(false);
            };
            (*src, rm, None)
        }
        _ => return Ok(false),
    };
    if broadcast.is_some_and(|(b_idx, _)| b_idx != rm_arg_idx || !matches!(rm, Rm::Mem(_))) {
        return Ok(false);
    }
    asm.evex(Evex {
        pp: entry.pp,
        map: entry.map,
        w: entry.w,
        ll,
        vvvv,
        opcode: entry.opcode,
        reg,
        rm,
        aaa: mask,
        z: zero,
        b: broadcast.is_some(),
        disp8_scale,
    })?;
    if let Some(imm) = imm {
        asm.out.push(imm);
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn evex_fma(
    asm: &mut Asm,
    mnemonic: &str,
    opcode: u8,
    w: bool,
    args: &[Arg],
    mask: u8,
    zero: bool,
    broadcast: Option<(usize, u8)>,
) -> Result<bool, AsmError> {
    let [Arg::Vec(dst, dst_bits), Arg::Vec(src1, src1_bits), src2] = args else {
        return Ok(false);
    };
    if dst_bits != src1_bits {
        return Ok(false);
    }
    let scalar = mnemonic.ends_with("ss") || mnemonic.ends_with("sd");
    if scalar && *dst_bits != 128 {
        return Ok(false);
    }
    if let Arg::Vec(_, src2_bits) = src2
        && src2_bits != dst_bits
    {
        return Ok(false);
    }
    let Some(rm) = vec_rm(src2) else {
        return Ok(false);
    };
    if broadcast.is_some_and(|(b_idx, _)| b_idx != 2 || !matches!(rm, Rm::Mem(_))) {
        return Ok(false);
    }
    let tuple = match (scalar, w) {
        (true, false) => Tuple::T1s32,
        (true, true) => Tuple::T1s64,
        (false, false) => Tuple::Fv32,
        (false, true) => Tuple::Fv64,
    };
    let Some(disp8_scale) = evex_disp8_scale(tuple, *dst_bits, broadcast.map(|(_, f)| f)) else {
        return Ok(false);
    };
    if let Arg::Mem(_, Some(sz)) = src2 {
        if broadcast.is_some() {
            if i32::from(*sz) != disp8_scale {
                return Ok(false);
            }
        } else if !scalar && u16::from(*sz) * 8 != *dst_bits {
            return Ok(false);
        }
    }
    let ll = match *dst_bits {
        128 => 0u8,
        256 => 1u8,
        512 => 2u8,
        _ => return Ok(false),
    };
    asm.evex(Evex {
        pp: P66,
        map: M38,
        w,
        ll,
        vvvv: *src1,
        opcode,
        reg: *dst,
        rm,
        aaa: mask,
        z: zero,
        b: broadcast.is_some(),
        disp8_scale,
    })?;
    Ok(true)
}

fn vector(asm: &mut Asm, mnemonic: &str, args: &[Arg], decors: &[Decor], line: &str) -> Result<bool, AsmError> {
    let unsupported = || AsmError::Unsupported(format!("instruction '{line}'"));
    let has_zmm = args.iter().any(|arg| matches!(arg, Arg::Vec(_, 512) | Arg::Mem(_, Some(64))));
    let has_high_reg = args.iter().any(|arg| matches!(arg, Arg::Vec(number, _) if *number >= 16));
    let has_decor = decors.iter().any(|d| !d.is_empty());
    let needs_evex = has_zmm || has_high_reg || has_decor;
    let (mask, zero, broadcast) = if has_decor { check_decors(args, decors)? } else { (0, false, None) };
    if needs_evex {
        if let Some((opcode, w)) = fma_opcode(mnemonic) {
            if evex_fma(asm, mnemonic, opcode, w, args, mask, zero, broadcast)? {
                return Ok(true);
            }
            return Err(unsupported());
        }
        for entry in EVEX_TABLE.iter().filter(|entry| entry.name == mnemonic) {
            if evex_entry(asm, entry, args, mask, zero, broadcast)? {
                return Ok(true);
            }
        }
        return Err(unsupported());
    }
    let wide = args.iter().any(|arg| matches!(arg, Arg::Vec(_, 256) | Arg::Mem(_, Some(32))));
    if let Some((opcode, w)) = fma_opcode(mnemonic) {
        let [Arg::Vec(dst, _), Arg::Vec(src1, _), src2] = args else {
            return Err(unsupported());
        };
        let rm = vec_rm(src2).ok_or_else(unsupported)?;
        asm.vex(Vex {
            pp: P66,
            map: M38,
            w,
            l: wide,
            vvvv: *src1,
            opcode,
            reg: *dst,
            rm,
        })?;
        return Ok(true);
    }
    if let Some(opcode) = fma4_opcode(mnemonic) {
        let [Arg::Vec(dst, _), Arg::Vec(src1, _), src2, Arg::Vec(src3, _)] = args else {
            return Err(unsupported());
        };
        let rm = vec_rm(src2).ok_or_else(unsupported)?;
        asm.vex(Vex {
            pp: P66,
            map: M3A,
            w: false,
            l: wide,
            vvvv: *src1,
            opcode,
            reg: *dst,
            rm,
        })?;
        asm.out.push(src3 << 4);
        return Ok(true);
    }
    let direct = TABLE.iter().filter(|entry| entry.name == mnemonic);
    let direct_vex = direct.clone().any(|entry| matches!(entry.vex, Only | OnlyTwo));
    let base = mnemonic.strip_prefix('v').unwrap_or("");
    let via_v = TABLE.iter().filter(|entry| entry.name == base && entry.vex != No);
    let mut matched = false;
    if direct.clone().next().is_some() {
        matched = true;
        if !direct_vex && wide {
            return Err(unsupported());
        }
        for entry in direct {
            let done = if direct_vex {
                vex_entry(asm, entry, args, wide)?
            } else {
                legacy_entry(asm, entry, args)?
            };
            if done {
                return Ok(true);
            }
        }
    } else {
        for entry in via_v {
            matched = true;
            if vex_entry(asm, entry, args, wide)? {
                return Ok(true);
            }
        }
    }
    for entry in EVEX_TABLE.iter().filter(|entry| entry.name == mnemonic) {
        matched = true;
        if evex_entry(asm, entry, args, 0, false, None)? {
            return Ok(true);
        }
    }
    if matched { Err(unsupported()) } else { Ok(false) }
}

fn bmi(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<bool, AsmError> {
    let unsupported = || AsmError::Unsupported(format!("instruction '{line}'"));
    let (pp, map, opcode, layout) = match mnemonic {
        "mulx" => (PF2, M38, 0xf6, 0),
        "pdep" => (PF2, M38, 0xf5, 0),
        "pext" => (PF3, M38, 0xf5, 0),
        "andn" => (0, M38, 0xf2, 0),
        "sarx" => (PF3, M38, 0xf7, 1),
        "shlx" => (P66, M38, 0xf7, 1),
        "shrx" => (PF2, M38, 0xf7, 1),
        "bzhi" => (0, M38, 0xf5, 1),
        "bextr" => (0, M38, 0xf7, 1),
        "rorx" => (PF2, M3A, 0xf0, 2),
        "blsr" => (0, M38, 0xf3, 3),
        "blsmsk" => (0, M38, 0xf3, 4),
        "blsi" => (0, M38, 0xf3, 5),
        _ => return Ok(false),
    };
    let Some(Arg::Reg(dst, bytes)) = args.first() else {
        return Err(unsupported());
    };
    if *bytes < 4 {
        return Err(unsupported());
    }
    let (reg, vvvv, rm, imm) = match (layout, args) {
        (0, [_, Arg::Reg(src1, _), src2]) => (*dst, *src1, gpr_rm(src2).ok_or_else(unsupported)?.0, None),
        (1, [_, src, Arg::Reg(count, _)]) => (*dst, *count, gpr_rm(src).ok_or_else(unsupported)?.0, None),
        (2, [_, src, Arg::Imm(value)]) => (*dst, 0, gpr_rm(src).ok_or_else(unsupported)?.0, Some(*value as u8)),
        (3..=5, [_, src]) => (layout - 2, *dst, gpr_rm(src).ok_or_else(unsupported)?.0, None),
        _ => return Err(unsupported()),
    };
    asm.vex(Vex {
        pp,
        map,
        w: *bytes == 8,
        l: false,
        vvvv,
        opcode,
        reg,
        rm,
    })?;
    if let Some(imm) = imm {
        asm.out.push(imm);
    }
    Ok(true)
}

fn int_rm(arg: &Arg) -> Option<(Rm, Option<u8>)> {
    match arg {
        Arg::Reg(number, bytes) => Some((Rm::Reg(*number), Some(*bytes))),
        Arg::Mem(mem, size) => Some((Rm::Mem(*mem), *size)),
        _ => None,
    }
}

fn accumulator(asm: &mut Asm, bytes: u8, opcode: u8) {
    if bytes == 2 {
        asm.out.push(0x66);
    }
    if bytes == 8 {
        asm.out.push(0x48);
    }
    asm.out.push(opcode);
}

fn integer(asm: &mut Asm, mnemonic: &str, args: &[Arg], line: &str) -> Result<(), AsmError> {
    let unsupported = || AsmError::Unsupported(format!("instruction '{line}'"));
    let need_size = |size: Option<u8>| size.ok_or_else(|| AsmError::Syntax(format!("operand size unknown in '{line}'")));
    let pick_op = |bytes: u8, narrow: u8, wide: u8| if bytes == 1 { narrow } else { wide };
    if let Some(code) = alu_code(mnemonic) {
        match args {
            [dst, Arg::Reg(src, bytes)] => {
                let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
                if size.is_some_and(|size| size != *bytes) {
                    return Err(unsupported());
                }
                asm.int(*bytes, &[(code << 3) | pick_op(*bytes, 0, 1)], *src, true, rm)?;
            }
            [Arg::Reg(dst, bytes), Arg::Mem(mem, _)] => {
                asm.int(*bytes, &[(code << 3) | pick_op(*bytes, 2, 3)], *dst, true, Rm::Mem(*mem))?;
            }
            [dst, Arg::Imm(value)] => {
                let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
                let bytes = need_size(size)?;
                let value = sized_imm(*value, bytes, line)?;
                if bytes == 1 {
                    if rm == Rm::Reg(0) {
                        asm.out.push((code << 3) | 4);
                    } else {
                        asm.int(1, &[0x80], code, false, rm)?;
                    }
                    asm.imm(value, 1);
                } else if fits_i8(value) {
                    asm.int(bytes, &[0x83], code, false, rm)?;
                    asm.imm(value, 1);
                } else {
                    if rm == Rm::Reg(0) {
                        accumulator(asm, bytes, (code << 3) | 5);
                    } else {
                        asm.int(bytes, &[0x81], code, false, rm)?;
                    }
                    asm.imm(value, bytes.min(4));
                }
            }
            _ => return Err(unsupported()),
        }
        return Ok(());
    }
    if let Some(code) = shift_code(mnemonic) {
        let (rm, size) = int_rm(args.first().ok_or_else(unsupported)?).ok_or_else(unsupported)?;
        let bytes = need_size(size)?;
        match &args[1..] {
            [] | [Arg::Imm(1)] => asm.int(bytes, &[pick_op(bytes, 0xd0, 0xd1)], code, false, rm)?,
            [Arg::Imm(amount)] => {
                asm.int(bytes, &[pick_op(bytes, 0xc0, 0xc1)], code, false, rm)?;
                asm.out.push(*amount as u8);
            }
            [Arg::Reg(1, 1)] => asm.int(bytes, &[pick_op(bytes, 0xd2, 0xd3)], code, false, rm)?,
            _ => return Err(unsupported()),
        }
        return Ok(());
    }
    if let Some(cc) = mnemonic.strip_prefix("cmov").and_then(condition) {
        let [Arg::Reg(dst, bytes), src] = args else {
            return Err(unsupported());
        };
        let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
        return asm.int(*bytes, &[0x0f, 0x40 | cc], *dst, true, rm);
    }
    if let Some(cc) = mnemonic.strip_prefix("set").and_then(condition) {
        let [dst] = args else {
            return Err(unsupported());
        };
        let (rm, _) = int_rm(dst).ok_or_else(unsupported)?;
        return asm.int(1, &[0x0f, 0x90 | cc], 0, false, rm);
    }
    match (mnemonic, args) {
        ("prefetchnta" | "prefetcht0" | "prefetcht1" | "prefetcht2", [Arg::Mem(mem, None | Some(1))]) => {
            let hint = match mnemonic {
                "prefetchnta" => 0,
                "prefetcht0" => 1,
                "prefetcht1" => 2,
                _ => 3,
            };
            asm.int(1, &[0x0f, 0x18], hint, false, Rm::Mem(*mem))?;
        }
        ("mov", [dst, Arg::Reg(src, bytes)]) => {
            let (rm, _) = int_rm(dst).ok_or_else(unsupported)?;
            asm.int(*bytes, &[pick_op(*bytes, 0x88, 0x89)], *src, true, rm)?;
        }
        ("mov", [Arg::Reg(dst, bytes), Arg::Mem(mem, _)]) => {
            asm.int(*bytes, &[pick_op(*bytes, 0x8a, 0x8b)], *dst, true, Rm::Mem(*mem))?;
        }
        ("mov" | "movabs", [Arg::Reg(dst, bytes), Arg::Imm(value)]) => {
            let value = if *bytes == 8 { *value } else { sized_imm(*value, *bytes, line)? };
            if *bytes == 8 && (mnemonic == "movabs" || i32::try_from(value).is_err()) {
                asm.out.push(0x48 | (dst >> 3));
                asm.out.push(0xb8 + (dst & 7));
                asm.imm(value, 8);
            } else if *bytes == 8 {
                asm.int(8, &[0xc7], 0, false, Rm::Reg(*dst))?;
                asm.imm(value, 4);
            } else {
                if *bytes == 2 {
                    asm.out.push(0x66);
                }
                if let Some(prefix) = rex_byte(false, 0, 0, *dst, *bytes == 1 && (4..8).contains(dst)) {
                    asm.out.push(prefix);
                }
                asm.out.push(pick_op(*bytes, 0xb0, 0xb8) + (dst & 7));
                asm.imm(value, *bytes);
            }
        }
        ("mov", [Arg::Mem(mem, size), Arg::Imm(value)]) => {
            let bytes = need_size(*size)?;
            let value = sized_imm(*value, bytes, line)?;
            asm.int(bytes, &[pick_op(bytes, 0xc6, 0xc7)], 0, false, Rm::Mem(*mem))?;
            asm.imm(value, bytes.min(4));
        }
        ("test", [dst, Arg::Reg(src, bytes)]) => {
            let (rm, _) = int_rm(dst).ok_or_else(unsupported)?;
            asm.int(*bytes, &[pick_op(*bytes, 0x84, 0x85)], *src, true, rm)?;
        }
        ("test", [dst, Arg::Imm(value)]) => {
            let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
            let bytes = need_size(size)?;
            let value = sized_imm(*value, bytes, line)?;
            if rm == Rm::Reg(0) {
                accumulator(asm, bytes, pick_op(bytes, 0xa8, 0xa9));
            } else {
                asm.int(bytes, &[pick_op(bytes, 0xf6, 0xf7)], 0, false, rm)?;
            }
            asm.imm(value, bytes.min(4));
        }
        ("xchg", [Arg::Reg(a, x), Arg::Reg(b, y)]) if x == y => {
            if *x != 1 && (*a == 0 || *b == 0) {
                let other = if *a == 0 { *b } else { *a };
                if *x == 2 {
                    asm.out.push(0x66);
                }
                if let Some(prefix) = rex_byte(*x == 8, 0, 0, other, false) {
                    asm.out.push(prefix);
                }
                asm.out.push(0x90 + (other & 7));
            } else {
                asm.int(*x, &[pick_op(*x, 0x86, 0x87)], *b, true, Rm::Reg(*a))?;
            }
        }
        ("xchg", [Arg::Mem(mem, _), Arg::Reg(reg, bytes)]) | ("xchg", [Arg::Reg(reg, bytes), Arg::Mem(mem, _)]) => {
            asm.int(*bytes, &[pick_op(*bytes, 0x86, 0x87)], *reg, true, Rm::Mem(*mem))?;
        }
        ("lea", [Arg::Reg(dst, bytes), Arg::Mem(mem, _)]) => asm.int(*bytes, &[0x8d], *dst, true, Rm::Mem(*mem))?,
        ("not" | "neg" | "mul" | "imul" | "div" | "idiv", [dst]) => {
            let code = match mnemonic {
                "not" => 2,
                "neg" => 3,
                "mul" => 4,
                "imul" => 5,
                "div" => 6,
                _ => 7,
            };
            let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
            let bytes = need_size(size)?;
            asm.int(bytes, &[pick_op(bytes, 0xf6, 0xf7)], code, false, rm)?;
        }
        ("inc" | "dec", [dst]) => {
            let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
            let bytes = need_size(size)?;
            asm.int(bytes, &[pick_op(bytes, 0xfe, 0xff)], u8::from(mnemonic == "dec"), false, rm)?;
        }
        ("imul", [Arg::Reg(dst, bytes), src]) => {
            let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
            asm.int(*bytes, &[0x0f, 0xaf], *dst, true, rm)?;
        }
        ("imul", [Arg::Reg(dst, bytes), src, Arg::Imm(value)]) => {
            let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
            let value = sized_imm(*value, *bytes, line)?;
            if fits_i8(value) {
                asm.int(*bytes, &[0x6b], *dst, true, rm)?;
                asm.imm(value, 1);
            } else {
                asm.int(*bytes, &[0x69], *dst, true, rm)?;
                asm.imm(value, (*bytes).min(4));
            }
        }
        ("shld" | "shrd", [dst, Arg::Reg(src, bytes), count]) => {
            let (rm, _) = int_rm(dst).ok_or_else(unsupported)?;
            let base = if mnemonic == "shld" { 0xa4 } else { 0xac };
            match count {
                Arg::Imm(amount) => {
                    asm.int(*bytes, &[0x0f, base], *src, true, rm)?;
                    asm.out.push(*amount as u8);
                }
                Arg::Reg(1, 1) => asm.int(*bytes, &[0x0f, base + 1], *src, true, rm)?,
                _ => return Err(unsupported()),
            }
        }
        ("movzx" | "movsx", [Arg::Reg(dst, bytes), src]) => {
            let (rm, size) = int_rm(src).ok_or_else(unsupported)?;
            let from = need_size(size)?;
            let base = if mnemonic == "movzx" { 0xb6 } else { 0xbe };
            let opcode = match from {
                1 => base,
                2 => base + 1,
                _ => return Err(unsupported()),
            };
            asm.legacy(Legacy {
                osize: *bytes == 2,
                mandatory: None,
                w: *bytes == 8,
                opcode: &[0x0f, opcode],
                reg: *dst,
                rm,
                force_rex: from == 1 && matches!(rm, Rm::Reg(number) if (4..8).contains(&number)),
            })?;
        }
        ("movsxd", [Arg::Reg(dst, 8), src]) => {
            let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
            asm.int(8, &[0x63], *dst, true, rm)?;
        }
        ("bt" | "bts" | "btr" | "btc", [dst, src]) => {
            let index = match mnemonic {
                "bt" => 0,
                "bts" => 1,
                "btr" => 2,
                _ => 3,
            };
            let (rm, size) = int_rm(dst).ok_or_else(unsupported)?;
            match src {
                Arg::Reg(bit, bytes) => asm.int(*bytes, &[0x0f, 0xa3 + index * 8], *bit, true, rm)?,
                Arg::Imm(bit) => {
                    asm.int(need_size(size)?, &[0x0f, 0xba], 4 + index, false, rm)?;
                    asm.out.push(*bit as u8);
                }
                _ => return Err(unsupported()),
            }
        }
        ("bsf" | "bsr" | "popcnt" | "lzcnt" | "tzcnt", [Arg::Reg(dst, bytes), src]) => {
            let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
            let (mandatory, opcode) = match mnemonic {
                "bsf" => (None, 0xbc),
                "bsr" => (None, 0xbd),
                "popcnt" => (Some(0xf3), 0xb8),
                "lzcnt" => (Some(0xf3), 0xbd),
                _ => (Some(0xf3), 0xbc),
            };
            asm.legacy(Legacy {
                osize: *bytes == 2,
                mandatory,
                w: *bytes == 8,
                opcode: &[0x0f, opcode],
                reg: *dst,
                rm,
                force_rex: false,
            })?;
        }
        ("adcx" | "adox", [Arg::Reg(dst, bytes), src]) if *bytes >= 4 => {
            let (rm, _) = int_rm(src).ok_or_else(unsupported)?;
            asm.legacy(Legacy {
                osize: false,
                mandatory: Some(if mnemonic == "adcx" { 0x66 } else { 0xf3 }),
                w: *bytes == 8,
                opcode: &[0x0f, 0x38, 0xf6],
                reg: *dst,
                rm,
                force_rex: false,
            })?;
        }
        ("crc32", [Arg::Reg(dst, bytes), src]) if *bytes >= 4 => {
            let (rm, size) = int_rm(src).ok_or_else(unsupported)?;
            let from = need_size(size)?;
            asm.legacy(Legacy {
                osize: from == 2,
                mandatory: Some(0xf2),
                w: from == 8,
                opcode: &[0x0f, 0x38, if from == 1 { 0xf0 } else { 0xf1 }],
                reg: *dst,
                rm,
                force_rex: from == 1 && matches!(rm, Rm::Reg(number) if (4..8).contains(&number)),
            })?;
        }
        ("bswap", [Arg::Reg(gpr, bytes)]) if *bytes >= 4 => {
            if let Some(prefix) = rex_byte(*bytes == 8, 0, 0, *gpr, false) {
                asm.out.push(prefix);
            }
            asm.out.extend_from_slice(&[0x0f, 0xc8 + (gpr & 7)]);
        }
        ("cmpxchg16b", [Arg::Mem(mem, size)]) if size.is_none() || *size == Some(16) => {
            asm.legacy(Legacy {
                osize: false,
                mandatory: None,
                w: true,
                opcode: &[0x0f, 0xc7],
                reg: 1,
                rm: Rm::Mem(*mem),
                force_rex: false,
            })?;
        }
        ("push", [Arg::Reg(gpr, 8)]) => asm.push(*gpr),
        ("pop", [Arg::Reg(gpr, 8)]) => asm.pop(*gpr),
        ("push", [Arg::Imm(value)]) => {
            if fits_i8(*value) {
                asm.out.push(0x6a);
                asm.imm(*value, 1);
            } else {
                asm.out.push(0x68);
                asm.imm(sized_imm(*value, 4, line)?, 4);
            }
        }
        ("call", [Arg::Reg(gpr, 8)]) => asm.legacy(Legacy {
            osize: false,
            mandatory: None,
            w: false,
            opcode: &[0xff],
            reg: 2,
            rm: Rm::Reg(*gpr),
            force_rex: false,
        })?,
        ("call", [Arg::Mem(mem, None | Some(8))]) => asm.legacy(Legacy {
            osize: false,
            mandatory: None,
            w: false,
            opcode: &[0xff],
            reg: 2,
            rm: Rm::Mem(*mem),
            force_rex: false,
        })?,
        ("jmp", [Arg::Reg(gpr, 8)]) => asm.legacy(Legacy {
            osize: false,
            mandatory: None,
            w: false,
            opcode: &[0xff],
            reg: 4,
            rm: Rm::Reg(*gpr),
            force_rex: false,
        })?,
        ("jmp", [Arg::Mem(mem, None | Some(8))]) => asm.legacy(Legacy {
            osize: false,
            mandatory: None,
            w: false,
            opcode: &[0xff],
            reg: 4,
            rm: Rm::Mem(*mem),
            force_rex: false,
        })?,
        _ => return Err(unsupported()),
    }
    Ok(())
}

fn jump(asm: &mut Asm, mnemonic: &str, rest: &str) -> Result<bool, AsmError> {
    let opcode: Vec<u8> = if mnemonic == "jmp" {
        vec![0xe9]
    } else if mnemonic == "call" {
        vec![0xe8]
    } else if let Some(cc) = mnemonic.strip_prefix('j').and_then(condition) {
        vec![0x0f, 0x80 | cc]
    } else {
        return Ok(false);
    };
    let label: String = rest.chars().filter(|c| !c.is_whitespace()).collect();
    if label.is_empty() {
        return Err(AsmError::Unsupported(format!("indirect {mnemonic} {rest}")));
    }
    let stripped = label.strip_prefix('*').unwrap_or(&label);
    let indirect = label.starts_with('*') || crate::gpr_by_name(&stripped.to_ascii_lowercase()).is_some() || stripped.contains('[');
    if indirect {
        if matches!(mnemonic, "call" | "jmp") {
            return Ok(false);
        }
        return Err(AsmError::Unsupported(format!("indirect {mnemonic} {rest}")));
    }
    let start = asm.out.len();
    asm.out.extend_from_slice(&opcode);
    let at = asm.out.len();
    asm.out.extend_from_slice(&[0; 4]);
    asm.fixups.push(Fixup { at, start, label });
    Ok(true)
}

fn instruction(asm: &mut Asm, line: &str) -> Result<(), AsmError> {
    let mut line = line.trim();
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
    if line.is_empty() {
        return Ok(());
    }
    if line.starts_with(".cfi_") {
        return Ok(());
    }
    if line.starts_with('.') {
        return Err(AsmError::Unsupported(format!("directive {line}")));
    }
    let split = |text: &str| -> (String, String) {
        match text.split_once(char::is_whitespace) {
            Some((head, tail)) => (head.to_ascii_lowercase(), tail.trim().to_string()),
            None => (text.to_ascii_lowercase(), String::new()),
        }
    };
    asm.pending_prefix = None;
    let (mut mnemonic, mut rest) = split(line);
    let prefix = if matches!(mnemonic.as_str(), "rep" | "repz" | "repe" | "repnz" | "repne" | "lock") {
        let byte = match mnemonic.as_str() {
            "lock" => 0xf0,
            "repnz" | "repne" => 0xf2,
            _ => 0xf3,
        };
        (mnemonic, rest) = split(&rest);
        Some(byte)
    } else {
        None
    };
    if let Some(bytes) = fixed(&mnemonic) {
        if !rest.is_empty() {
            return Err(AsmError::Syntax(format!("{mnemonic} takes no operands")));
        }
        if let Some(byte) = prefix {
            asm.out.push(byte);
        }
        asm.out.extend_from_slice(bytes);
        return Ok(());
    }
    if mnemonic == "movsd" && rest.is_empty() {
        if let Some(byte) = prefix {
            asm.out.push(byte);
        }
        asm.out.push(0xa5);
        return Ok(());
    }
    if jump(asm, &mnemonic, &rest)? {
        return Ok(());
    }
    let rest_args = if matches!(mnemonic.as_str(), "call" | "jmp") {
        rest.trim_start().strip_prefix('*').map_or(rest.as_str(), str::trim_start)
    } else {
        rest.as_str()
    };
    let mut symbols = std::mem::take(&mut asm.symbols);
    let parsed: Result<Vec<(Arg, Decor)>, AsmError> = split_args(rest_args).iter().map(|arg| parse_arg(arg, &mut symbols)).collect();
    asm.symbols = symbols;
    let pairs = parsed?;
    let args: Vec<Arg> = pairs.iter().map(|(arg, _)| *arg).collect();
    let decors: Vec<Decor> = pairs.iter().map(|(_, decor)| *decor).collect();
    asm.pending_prefix = prefix;
    let done = vector(asm, &mnemonic, &args, &decors, line)? || bmi(asm, &mnemonic, &args, line)?;
    if !done {
        integer(asm, &mnemonic, &args, line)?;
    }
    if let Some(byte) = asm.pending_prefix.take() {
        asm.out.push(byte);
    }
    if let Some((at, symbol, disp)) = asm.pending.take() {
        let symbol = asm.symbols[usize::from(symbol)].clone();
        let addend = i64::from(disp) - (asm.out.len() - at) as i64;
        asm.relocs.push(Reloc {
            offset: at,
            symbol,
            addend,
            kind: RelocKind::X86Pc32,
        });
    }
    Ok(())
}

fn att_mem_to_intel(arg: &str) -> Result<Option<String>, AsmError> {
    let (seg, rest) = if let Some(after) = arg.strip_prefix('%') {
        if let Some((prefix, tail)) = after.split_once(':') {
            let lower = prefix.trim().to_ascii_lowercase();
            if segment_prefix(&lower).is_some() {
                (Some(lower), tail.trim())
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        }
    } else if arg.contains('(') {
        (None, arg)
    } else {
        return Ok(None);
    };
    if let Some(open) = rest.find('(') {
        let close = rest
            .rfind(')')
            .ok_or_else(|| AsmError::Syntax(format!("unclosed '(' in '{arg}'")))?;
        let trailing = rest[close + 1..].trim();
        let (trailing_left, _) = strip_braces(trailing)?;
        if !trailing_left.is_empty() {
            return Err(AsmError::Syntax(format!("trailing tokens in '{arg}'")));
        }
        let brace_suffix = trailing.replace("{%", "{");
        let disp = rest[..open].trim();
        let inner = rest[open + 1..close].trim();
        let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
        if parts.is_empty() || parts.len() > 3 {
            return Err(AsmError::Unsupported(format!("AT&T memory operand {arg}")));
        }
        let mut expr = Vec::new();
        if !parts[0].is_empty() {
            let base = parts[0]
                .strip_prefix('%')
                .ok_or_else(|| AsmError::Syntax(format!("expected register in '{arg}'")))?;
            expr.push(base.to_string());
        }
        if parts.len() >= 2 && !parts[1].is_empty() {
            let index = parts[1]
                .strip_prefix('%')
                .ok_or_else(|| AsmError::Syntax(format!("expected index register in '{arg}'")))?;
            let scale = parts.get(2).copied().filter(|s| !s.is_empty()).unwrap_or("1");
            expr.push(format!("{index}*{scale}"));
        }
        if !disp.is_empty() {
            expr.push(disp.to_string());
        }
        if expr.is_empty() {
            return Err(AsmError::Syntax(format!("empty memory operand '{arg}'")));
        }
        let bracketed = format!("[{}]{brace_suffix}", expr.join(" + "));
        return Ok(Some(match seg {
            Some(s) => format!("{s}:{bracketed}"),
            None => bracketed,
        }));
    }
    Ok(seg.map(|s| format!("{s}:{rest}")))
}

fn att_strip_suffix(mnemonic: &str) -> (&str, Option<&'static str>) {
    let bytes = mnemonic.as_bytes();
    if bytes.len() < 3 {
        return (mnemonic, None);
    }
    let last = bytes[bytes.len() - 1];
    let ptr = match last {
        b'b' => "byte ptr ",
        b'w' => "word ptr ",
        b'l' => "dword ptr ",
        b'q' => "qword ptr ",
        _ => return (mnemonic, None),
    };
    let base = &mnemonic[..bytes.len() - 1];
    if matches!(
        base,
        "mov"
            | "add"
            | "sub"
            | "adc"
            | "sbb"
            | "and"
            | "or"
            | "xor"
            | "cmp"
            | "test"
            | "inc"
            | "dec"
            | "neg"
            | "not"
            | "xchg"
            | "cmpxchg"
            | "lea"
            | "shl"
            | "shr"
            | "sar"
            | "rol"
            | "ror"
            | "imul"
            | "mul"
            | "div"
            | "idiv"
            | "popcnt"
            | "lzcnt"
            | "tzcnt"
            | "bsf"
            | "bsr"
            | "bt"
            | "bts"
            | "btr"
            | "btc"
            | "push"
            | "pop"
    ) {
        (base, Some(ptr))
    } else if matches!(last, b'q' | b'l')
        && !EVEX_TABLE.iter().any(|e| e.name == mnemonic)
        && !TABLE
            .iter()
            .any(|e| e.name == mnemonic || mnemonic.strip_prefix('v') == Some(e.name))
    {
        (base, None)
    } else {
        (mnemonic, None)
    }
}

fn att_to_intel(line: &str) -> Result<String, AsmError> {
    let line = line.trim();
    if line.is_empty() || line.ends_with(':') {
        return Ok(line.to_string());
    }
    let (mut first, mut rest) = match line.split_once(char::is_whitespace) {
        Some((mnemonic, rest)) => (mnemonic, rest.trim()),
        None => return Ok(line.to_string()),
    };
    let mut prefix = "";
    if matches!(first, "lock" | "rep" | "repz" | "repe" | "repnz" | "repne") {
        prefix = first;
        match rest.split_once(char::is_whitespace) {
            Some((mnemonic, tail)) => {
                first = mnemonic;
                rest = tail.trim();
            }
            None => return Ok(line.to_string()),
        }
    }
    let (mnemonic, mem_ptr) = att_strip_suffix(first);
    let mut args: Vec<String> = Vec::new();
    for arg in split_args(rest) {
        let raw = arg.trim();
        let arg = if matches!(mnemonic, "call" | "jmp") {
            raw.strip_prefix('*').map_or(raw, str::trim_start)
        } else {
            raw
        };
        if let Some(imm) = arg.strip_prefix('$') {
            args.push(imm.to_string());
        } else if let Some(mem) = att_mem_to_intel(arg)? {
            if let Some(ptr) = mem_ptr {
                args.push(format!("{ptr}{mem}"));
            } else {
                args.push(mem);
            }
        } else if let Some(reg) = arg.strip_prefix('%') {
            args.push(reg.replace("{%", "{"));
        } else {
            args.push(arg.to_string());
        }
    }
    args.reverse();
    if prefix.is_empty() {
        Ok(format!("{mnemonic} {}", args.join(", ")))
    } else {
        Ok(format!("{prefix} {mnemonic} {}", args.join(", ")))
    }
}

fn resolve(labels: &[(String, usize)], fixup: &Fixup) -> Option<usize> {
    let label = fixup.label.as_str();
    let numeric = |name: &str| !name.is_empty() && name.chars().all(|c| c.is_ascii_digit());
    if let Some(name) = label.strip_suffix(['b', 'B']).filter(|name| numeric(name)) {
        return labels
            .iter()
            .rev()
            .find(|(other, at)| other == name && *at <= fixup.start)
            .map(|(_, at)| *at);
    }
    if let Some(name) = label.strip_suffix(['f', 'F']).filter(|name| numeric(name)) {
        return labels
            .iter()
            .find(|(other, at)| other == name && *at > fixup.start)
            .map(|(_, at)| *at);
    }
    labels.iter().find(|(other, _)| other == label).map(|(_, at)| *at)
}

pub fn assemble_text(text: &str, att_syntax: bool) -> Result<Vec<u8>, AsmError> {
    let (code, relocs) = assemble(text, att_syntax, &[])?;
    assert!(relocs.is_empty());
    Ok(code)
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

pub fn assemble(text: &str, att_syntax: bool, symbols: &[String]) -> Result<(Vec<u8>, Vec<Reloc>), AsmError> {
    let lines = crate::expand::expand(text, true)?;
    let mut asm = Asm::new();
    asm.symbols = symbols.to_vec();
    for raw in &lines {
        let line = if att_syntax { att_to_intel(raw)? } else { raw.trim().to_string() };
        instruction(&mut asm, &line)?;
        if asm.out.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("block too large".to_string()));
        }
    }
    finish_x86(asm, false)
}

pub fn assemble_global(text: &str, mut att_syntax: bool, symbols: &[String], macho: bool) -> Result<crate::GlobalAsm, AsmError> {
    let lines = crate::expand::expand(text, true)?;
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
        if let Some(effect) = crate::expand::parse_global_directive(&mut directives, rest, false, macho)? {
            match effect {
                crate::expand::DirectiveEffect::None => {}
                crate::expand::DirectiveEffect::SyntaxAtt(att) => att_syntax = att,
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
                        asm.out.resize(asm.out.len() + (bytes - rem), 0x90);
                    }
                }
            }
        } else if !sections.in_text() {
            return Err(AsmError::Unsupported(format!("instruction in data section {rest}")));
        } else {
            let line = if att_syntax { att_to_intel(rest)? } else { rest.to_string() };
            instruction(&mut asm, &line)?;
        }
        if asm.out.len() > CODE_BYTES_MAX {
            return Err(AsmError::Unsupported("block too large".to_string()));
        }
    }
    let labels_copy = asm.labels.clone();
    let datas = sections.finish(&directives, &labels_copy)?;
    let (code, relocs) = finish_x86(asm, true)?;
    let defined = crate::expand::build_global_symbols(&labels_copy, &directives, code.len());
    Ok(crate::GlobalAsm {
        code,
        relocs,
        symbols: defined,
        datas,
    })
}

fn finish_x86(asm: Asm, allow_extern_jumps: bool) -> Result<(Vec<u8>, Vec<Reloc>), AsmError> {
    let Asm {
        mut out,
        labels,
        fixups,
        symbols,
        mut relocs,
        pending,
        pending_prefix: _,
    } = asm;
    assert!(pending.is_none());
    for fixup in &fixups {
        let Some(target) = resolve(&labels, fixup) else {
            if symbols.contains(&fixup.label) || (allow_extern_jumps && !is_numeric_local_ref(&fixup.label)) {
                relocs.push(Reloc {
                    offset: fixup.at,
                    symbol: fixup.label.clone(),
                    addend: -4,
                    kind: RelocKind::X86Plt32,
                });
                continue;
            }
            return Err(AsmError::Unsupported(format!("jump to {}", fixup.label)));
        };
        assert!(fixup.at + 4 <= out.len());
        let relative = target as i64 - (fixup.at as i64 + 4);
        let relative = i32::try_from(relative).map_err(|_| AsmError::Unsupported("jump too far".to_string()))?;
        out[fixup.at..fixup.at + 4].copy_from_slice(&relative.to_le_bytes());
    }
    let mut final_relocs = Vec::with_capacity(relocs.len());
    for reloc in relocs {
        if reloc.kind == RelocKind::X86Pc32 {
            let probe = Fixup {
                at: reloc.offset,
                start: reloc.offset,
                label: reloc.symbol.clone(),
            };
            if let Some(target) = resolve(&labels, &probe) {
                assert!(reloc.offset + 4 <= out.len());
                let relative = target as i64 - reloc.offset as i64 + reloc.addend;
                let relative = i32::try_from(relative).map_err(|_| AsmError::Unsupported("rip target too far".to_string()))?;
                out[reloc.offset..reloc.offset + 4].copy_from_slice(&relative.to_le_bytes());
                continue;
            }
            if is_numeric_local_ref(&reloc.symbol) {
                return Err(AsmError::Unsupported(format!("rip reference to {}", reloc.symbol)));
            }
        }
        final_relocs.push(reloc);
    }
    Ok((out, final_relocs))
}

pub fn sample_forms() -> Vec<(&'static str, char, char, char)> {
    let both = [
        "movdqa",
        "movdqu",
        "movaps",
        "movups",
        "movapd",
        "movupd",
        "movsldup",
        "movshdup",
        "movddup",
        "sqrtps",
        "sqrtpd",
        "andps",
        "andpd",
        "andnps",
        "andnpd",
        "orps",
        "orpd",
        "xorps",
        "xorpd",
        "addps",
        "addpd",
        "mulps",
        "mulpd",
        "subps",
        "subpd",
        "minps",
        "minpd",
        "divps",
        "divpd",
        "maxps",
        "maxpd",
        "unpcklps",
        "unpckhps",
        "unpcklpd",
        "unpckhpd",
        "shufps",
        "shufpd",
        "cmpps",
        "cmppd",
        "cvtdq2ps",
        "cvtps2dq",
        "cvttps2dq",
        "roundps",
        "roundpd",
        "blendps",
        "blendpd",
        "dpps",
        "pclmulqdq",
        "mpsadbw",
        "vpblendd",
        "vpsrlvd",
        "vpsrlvq",
        "vpsravd",
        "vpsllvd",
        "vpsllvq",
    ];
    let narrow_packed = ["pmovzx", "pmovsx", "pextr", "pinsr", "pmovmsk"];
    let shift_by_xmm = ["psrlw", "psrld", "psrlq", "psraw", "psrad", "psllw", "pslld", "psllq"];
    let wide_only = ["vperm2i128", "vperm2f128", "vpermq", "vpermpd", "vpermd", "vpermps"];
    let skipped = [
        "movhpd",
        "movlpd",
        "movhps",
        "movlps",
        "movhlps",
        "movlhps",
        "movss",
        "movsd",
        "cvtpd2ps",
        "cvttpd2dq",
        "vinserti128",
        "vinsertf128",
    ];
    let mut forms = Vec::new();
    for entry in TABLE {
        let form = match entry.form {
            Form::Rm => 'r',
            Form::RmI => 'i',
            Form::ShImm(_) => 's',
            Form::Mr => 'm',
            _ => continue,
        };
        if skipped.contains(&entry.name) || (entry.name.starts_with('v') && !matches!(entry.vex, Only | OnlyTwo)) {
            continue;
        }
        if matches!(entry.vex, OnlyTwo) && !wide_only.contains(&entry.name) {
            continue;
        }
        let vex = match entry.vex {
            No => 'n',
            Nds => 'd',
            Two => 't',
            Only => 'o',
            OnlyTwo => 'p',
            Either => continue,
        };
        let packed = entry.name.starts_with('p')
            && !narrow_packed.iter().any(|prefix| entry.name.starts_with(prefix))
            && !(form == 'r' && shift_by_xmm.contains(&entry.name));
        let width = if wide_only.contains(&entry.name) {
            'y'
        } else if packed || both.contains(&entry.name) {
            'b'
        } else {
            'x'
        };
        forms.push((entry.name, form, vex, width));
    }
    forms
}
