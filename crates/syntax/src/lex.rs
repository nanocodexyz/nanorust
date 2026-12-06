use crate::token::{Edition, T, keyword};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LexError {
    pub offset: u32,
    pub what: &'static str,
}

#[derive(Default)]
pub struct Tokens {
    pub kind: Vec<T>,
    pub start: Vec<u32>,
    pub end: Vec<u32>,
    pub errors: Vec<LexError>,
}

pub const SOURCE_BYTES_MAX: usize = u32::MAX as usize - 1;

const C_OTHER: u8 = 0;
const C_SPACE: u8 = 1;
const C_IDENT: u8 = 2;
const C_DIGIT: u8 = 3;
const C_PUNCT: u8 = 4;
const C_SLASH: u8 = 5;
const C_QUOTE: u8 = 6;
const C_DQUOTE: u8 = 7;
const C_PREFIX: u8 = 8;
const C_HIGH: u8 = 9;

const fn classes() -> [u8; 256] {
    let mut table = [C_OTHER; 256];
    let mut byte = 0;
    while byte < 256 {
        let c = byte as u8;
        table[byte] = if c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0b || c == 0x0c {
            C_SPACE
        } else if c == b'b' || c == b'c' || c == b'r' {
            C_PREFIX
        } else if c.is_ascii_alphabetic() || c == b'_' {
            C_IDENT
        } else if c.is_ascii_digit() {
            C_DIGIT
        } else if c == b'/' {
            C_SLASH
        } else if c == b'\'' {
            C_QUOTE
        } else if c == b'"' {
            C_DQUOTE
        } else if c >= 0x80 {
            C_HIGH
        } else if punct(c) as u8 != T::Unknown as u8 {
            C_PUNCT
        } else {
            C_OTHER
        };
        byte += 1;
    }
    table
}

const CLASS: [u8; 256] = classes();

const fn ident_continue_table() -> [bool; 256] {
    let mut table = [false; 256];
    let mut byte = 0;
    while byte < 128 {
        let c = byte as u8;
        table[byte] = c.is_ascii_alphanumeric() || c == b'_';
        byte += 1;
    }
    table
}

const IDENT_CONTINUE: [bool; 256] = ident_continue_table();

const fn punct(c: u8) -> T {
    match c {
        b';' => T::Semi,
        b',' => T::Comma,
        b'.' => T::Dot,
        b'(' => T::OpenParen,
        b')' => T::CloseParen,
        b'{' => T::OpenBrace,
        b'}' => T::CloseBrace,
        b'[' => T::OpenBracket,
        b']' => T::CloseBracket,
        b'@' => T::At,
        b'#' => T::Pound,
        b'~' => T::Tilde,
        b'?' => T::Question,
        b':' => T::Colon,
        b'$' => T::Dollar,
        b'=' => T::Eq,
        b'!' => T::Bang,
        b'<' => T::Lt,
        b'>' => T::Gt,
        b'-' => T::Minus,
        b'&' => T::And,
        b'|' => T::Or,
        b'+' => T::Plus,
        b'*' => T::Star,
        b'/' => T::Slash,
        b'^' => T::Caret,
        b'%' => T::Percent,
        _ => T::Unknown,
    }
}

const fn punct_table() -> [T; 256] {
    let mut table = [T::Unknown; 256];
    let mut byte = 0;
    while byte < 128 {
        table[byte] = punct(byte as u8);
        byte += 1;
    }
    table
}

const PUNCT: [T; 256] = punct_table();

fn decode(src: &[u8], at: usize) -> (char, usize) {
    let lead = src[at];
    let width = if lead < 0xe0 {
        2
    } else if lead < 0xf0 {
        3
    } else {
        4
    };
    let end = (at + width).min(src.len());
    let text = std::str::from_utf8(&src[at..end]).ok();
    match text.and_then(|text| text.chars().next()) {
        Some(c) => (c, c.len_utf8()),
        None => (char::REPLACEMENT_CHARACTER, 1),
    }
}

fn is_unicode_space(c: char) -> bool {
    matches!(c, '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}')
}

fn is_id_start_char(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn is_id_continue_char(c: char) -> bool {
    c == '_' || c.is_alphanumeric() || matches!(c, '\u{200c}' | '\u{200d}') || is_mark(c)
}

fn is_mark(c: char) -> bool {
    matches!(c as u32, 0x0300..=0x036f | 0x0483..=0x0489 | 0x0591..=0x05bd | 0x0610..=0x061a | 0x064b..=0x065f | 0x0900..=0x0903 | 0x093a..=0x094f | 0x1ab0..=0x1aff | 0x1dc0..=0x1dff | 0x20d0..=0x20ff | 0xfe00..=0xfe0f | 0xfe20..=0xfe2f)
}

struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    edition: Edition,
}

impl<'a> Lexer<'a> {
    fn byte(&self, at: usize) -> u8 {
        if at < self.src.len() { self.src[at] } else { 0 }
    }

    fn at_id_start(&self, at: usize) -> bool {
        let b = self.byte(at);
        if b < 0x80 {
            b.is_ascii_alphabetic() || b == b'_'
        } else {
            at < self.src.len() && is_id_start_char(decode(self.src, at).0)
        }
    }

    fn eat_ident_rest(&mut self) {
        loop {
            let b = self.byte(self.pos);
            if IDENT_CONTINUE[b as usize] {
                self.pos += 1;
            } else if b >= 0x80 && self.pos < self.src.len() {
                let (c, width) = decode(self.src, self.pos);
                if is_id_continue_char(c) {
                    self.pos += width;
                } else {
                    return;
                }
            } else {
                return;
            }
        }
    }

    fn eat_suffix(&mut self) {
        if self.at_id_start(self.pos) {
            self.pos += if self.byte(self.pos) < 0x80 {
                1
            } else {
                decode(self.src, self.pos).1
            };
            self.eat_ident_rest();
        }
    }

    fn eat_quoted(&mut self, quote: u8, errors: &mut Vec<LexError>, start: usize) -> bool {
        let src = self.src;
        let mut at = self.pos;
        while at < src.len() {
            let b = src[at];
            if b == quote {
                self.pos = at + 1;
                return true;
            }
            if b == b'\\' {
                at += 2;
            } else {
                at += 1;
            }
        }
        self.pos = src.len();
        errors.push(LexError {
            offset: start as u32,
            what: "unterminated quoted literal",
        });
        false
    }

    fn eat_raw(&mut self, errors: &mut Vec<LexError>, start: usize) -> bool {
        let mut hashes = 0usize;
        while self.byte(self.pos) == b'#' {
            hashes += 1;
            self.pos += 1;
        }
        if self.byte(self.pos) != b'"' {
            errors.push(LexError {
                offset: start as u32,
                what: "raw string without opening quote",
            });
            return false;
        }
        self.pos += 1;
        let src = self.src;
        let mut at = self.pos;
        while at < src.len() {
            if src[at] == b'"' {
                let mut count = 0;
                while count < hashes && at + 1 + count < src.len() && src[at + 1 + count] == b'#' {
                    count += 1;
                }
                if count == hashes {
                    self.pos = at + 1 + hashes;
                    return true;
                }
            }
            at += 1;
        }
        self.pos = src.len();
        errors.push(LexError {
            offset: start as u32,
            what: "unterminated raw string",
        });
        false
    }

    fn eat_decimal(&mut self) -> bool {
        let mut any = false;
        loop {
            let b = self.byte(self.pos);
            if b.is_ascii_digit() {
                any = true;
                self.pos += 1;
            } else if b == b'_' {
                self.pos += 1;
            } else {
                return any;
            }
        }
    }

    fn eat_hex(&mut self) -> bool {
        let mut any = false;
        loop {
            let b = self.byte(self.pos);
            if b.is_ascii_hexdigit() {
                any = true;
                self.pos += 1;
            } else if b == b'_' {
                self.pos += 1;
            } else {
                return any;
            }
        }
    }

    fn eat_exponent(&mut self) -> bool {
        let b = self.byte(self.pos);
        if b == b'-' || b == b'+' {
            self.pos += 1;
        }
        self.eat_decimal()
    }

    fn number(&mut self, field: bool, errors: &mut Vec<LexError>, start: usize) -> T {
        let first = self.byte(self.pos);
        self.pos += 1;
        if field {
            self.eat_decimal();
            self.eat_suffix();
            return T::Int;
        }
        if first == b'0' {
            match self.byte(self.pos) {
                b'b' | b'o' => {
                    self.pos += 1;
                    if !self.eat_decimal() {
                        errors.push(LexError {
                            offset: start as u32,
                            what: "no digits after base prefix",
                        });
                    }
                    self.eat_suffix();
                    return T::Int;
                }
                b'x' => {
                    self.pos += 1;
                    if !self.eat_hex() {
                        errors.push(LexError {
                            offset: start as u32,
                            what: "no digits after base prefix",
                        });
                    }
                    self.eat_suffix();
                    return T::Int;
                }
                _ => {}
            }
        }
        self.eat_decimal();
        match self.byte(self.pos) {
            b'.' if self.byte(self.pos + 1) != b'.' && !self.at_id_start(self.pos + 1) => {
                self.pos += 1;
                if self.byte(self.pos).is_ascii_digit() {
                    self.eat_decimal();
                    if matches!(self.byte(self.pos), b'e' | b'E') {
                        self.pos += 1;
                        if !self.eat_exponent() {
                            errors.push(LexError {
                                offset: start as u32,
                                what: "empty exponent",
                            });
                        }
                    }
                    self.eat_suffix();
                }
                T::Float
            }
            b'e' | b'E' => {
                self.pos += 1;
                if !self.eat_exponent() {
                    errors.push(LexError {
                        offset: start as u32,
                        what: "empty exponent",
                    });
                }
                self.eat_suffix();
                T::Float
            }
            _ => {
                self.eat_suffix();
                T::Int
            }
        }
    }

    fn block_comment(&mut self, errors: &mut Vec<LexError>, start: usize) {
        let src = self.src;
        let mut depth = 1u32;
        let mut at = self.pos + 2;
        while at < src.len() {
            let b = src[at];
            if b == b'*' && at + 1 < src.len() && src[at + 1] == b'/' {
                depth -= 1;
                at += 2;
                if depth == 0 {
                    self.pos = at;
                    return;
                }
            } else if b == b'/' && at + 1 < src.len() && src[at + 1] == b'*' {
                depth += 1;
                at += 2;
            } else {
                at += 1;
            }
        }
        self.pos = src.len();
        errors.push(LexError {
            offset: start as u32,
            what: "unterminated block comment",
        });
    }

    fn line_end(&self, from: usize) -> usize {
        match self.src[from..].iter().position(|&b| b == b'\n') {
            Some(offset) => from + offset,
            None => self.src.len(),
        }
    }
}

pub fn lex(source: &str, edition: Edition, out: &mut Tokens) {
    let src = source.as_bytes();
    assert!(src.len() <= SOURCE_BYTES_MAX);
    out.kind.clear();
    out.start.clear();
    out.end.clear();
    out.errors.clear();
    let estimate = src.len() / 5 + 16;
    out.kind.reserve(estimate);
    out.start.reserve(estimate);
    out.end.reserve(estimate);
    let mut lx = Lexer { src, pos: 0, edition };
    if src.starts_with("\u{feff}".as_bytes()) {
        lx.pos = 3;
    }
    if src[lx.pos..].starts_with(b"#!") {
        let rest = &src[lx.pos + 2..];
        let first = rest.iter().position(|b| !b.is_ascii_whitespace()).map(|at| rest[at]);
        if first != Some(b'[') {
            lx.pos = lx.line_end(lx.pos);
        }
    }
    let errors = &mut out.errors;
    let kinds = &mut out.kind;
    let starts = &mut out.start;
    let ends = &mut out.end;
    while lx.pos < src.len() {
        let start = lx.pos;
        let b = src[start];
        let kind = match CLASS[b as usize] {
            C_SPACE => {
                lx.pos += 1;
                while lx.pos < src.len() && CLASS[src[lx.pos] as usize] == C_SPACE {
                    lx.pos += 1;
                }
                continue;
            }
            C_PUNCT => {
                lx.pos += 1;
                PUNCT[b as usize]
            }
            C_IDENT => {
                lx.pos += 1;
                lx.eat_ident_rest();
                let text = &src[start..lx.pos];
                if text.len() <= 8 { keyword(text, lx.edition) } else { T::Ident }
            }
            C_PREFIX => prefixed(&mut lx, errors, start),
            C_DIGIT => {
                let count = kinds.len();
                let field = count > 0
                    && kinds[count - 1] == T::Dot
                    && !(count > 1 && kinds[count - 2] == T::Dot && ends[count - 2] == starts[count - 1]);
                lx.number(field, errors, start)
            }
            C_SLASH => match lx.byte(start + 1) {
                b'/' => {
                    let end = lx.line_end(start);
                    lx.pos = end;
                    let third = lx.byte(start + 2);
                    if third == b'/' && lx.byte(start + 3) != b'/' && start + 2 < end {
                        T::DocOuterLine
                    } else if third == b'!' && start + 2 < end {
                        T::DocInnerLine
                    } else {
                        continue;
                    }
                }
                b'*' => {
                    lx.block_comment(errors, start);
                    let third = lx.byte(start + 2);
                    let fourth = lx.byte(start + 3);
                    if third == b'*' && fourth != b'*' && fourth != b'/' && lx.pos - start >= 5 {
                        T::DocOuterBlock
                    } else if third == b'!' && lx.pos - start >= 4 {
                        T::DocInnerBlock
                    } else {
                        continue;
                    }
                }
                _ => {
                    lx.pos += 1;
                    T::Slash
                }
            },
            C_QUOTE => quote(&mut lx, errors, start),
            C_DQUOTE => {
                lx.pos += 1;
                lx.eat_quoted(b'"', errors, start);
                lx.eat_suffix();
                T::Str
            }
            C_HIGH => {
                let (c, width) = decode(src, start);
                lx.pos += width;
                if is_unicode_space(c) {
                    continue;
                }
                if is_id_start_char(c) {
                    lx.eat_ident_rest();
                    T::Ident
                } else {
                    errors.push(LexError {
                        offset: start as u32,
                        what: "unknown character",
                    });
                    T::Unknown
                }
            }
            _ => {
                lx.pos += 1;
                errors.push(LexError {
                    offset: start as u32,
                    what: "unknown character",
                });
                T::Unknown
            }
        };
        kinds.push(kind);
        starts.push(start as u32);
        ends.push(lx.pos as u32);
    }
    kinds.push(T::Eof);
    starts.push(src.len() as u32);
    ends.push(src.len() as u32);
}

fn prefixed(lx: &mut Lexer, errors: &mut Vec<LexError>, start: usize) -> T {
    let b = lx.byte(start);
    let next = lx.byte(start + 1);
    match (b, next) {
        (b'b', b'"') => {
            lx.pos = start + 2;
            lx.eat_quoted(b'"', errors, start);
            lx.eat_suffix();
            return T::ByteStr;
        }
        (b'b', b'\'') => {
            lx.pos = start + 2;
            lx.eat_quoted(b'\'', errors, start);
            lx.eat_suffix();
            return T::Byte;
        }
        (b'c', b'"') if lx.edition >= Edition::E2021 => {
            lx.pos = start + 2;
            lx.eat_quoted(b'"', errors, start);
            lx.eat_suffix();
            return T::CStr;
        }
        (b'r', b'"') | (b'r', b'#') => {
            if next == b'#' && lx.at_id_start(start + 2) && lx.byte(start + 2) != b'#' {
                lx.pos = start + 2;
                lx.pos += if lx.byte(lx.pos) < 0x80 { 1 } else { decode(lx.src, lx.pos).1 };
                lx.eat_ident_rest();
                return T::RawIdent;
            }
            lx.pos = start + 1;
            lx.eat_raw(errors, start);
            lx.eat_suffix();
            return T::RawStr;
        }
        (b'b', b'r') | (b'c', b'r') if matches!(lx.byte(start + 2), b'"' | b'#') && (b == b'b' || lx.edition >= Edition::E2021) => {
            lx.pos = start + 2;
            lx.eat_raw(errors, start);
            lx.eat_suffix();
            return if b == b'b' { T::RawByteStr } else { T::RawCStr };
        }
        _ => {}
    }
    lx.pos = start + 1;
    lx.eat_ident_rest();
    let text = &lx.src[start..lx.pos];
    if text.len() <= 8 { keyword(text, lx.edition) } else { T::Ident }
}

fn quote(lx: &mut Lexer, errors: &mut Vec<LexError>, start: usize) -> T {
    let first = lx.byte(start + 1);
    let second = lx.byte(start + 2);
    if first == b'r' && second == b'#' && lx.edition >= Edition::E2021 && lx.at_id_start(start + 3) {
        lx.pos = start + 3;
        lx.eat_ident_rest();
        return T::RawLifetime;
    }
    let can_be_lifetime = if first < 0x80 {
        second != b'\'' && (first.is_ascii_alphabetic() || first == b'_' || first.is_ascii_digit())
    } else {
        let (c, width) = decode(lx.src, start + 1);
        lx.byte(start + 1 + width) != b'\'' && is_id_start_char(c)
    };
    if can_be_lifetime {
        lx.pos = start + 1;
        lx.pos += if first < 0x80 { 1 } else { decode(lx.src, lx.pos).1 };
        lx.eat_ident_rest();
        if lx.byte(lx.pos) == b'\'' {
            lx.pos += 1;
            lx.eat_suffix();
            return T::Char;
        }
        return T::Lifetime;
    }
    lx.pos = start + 1;
    lx.eat_quoted(b'\'', errors, start);
    lx.eat_suffix();
    T::Char
}

pub fn line_starts(source: &str, out: &mut Vec<u32>) {
    out.clear();
    out.push(0);
    for (at, &b) in source.as_bytes().iter().enumerate() {
        if b == b'\n' {
            out.push(at as u32 + 1);
        }
    }
}
