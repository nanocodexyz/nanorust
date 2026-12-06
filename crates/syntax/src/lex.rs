use crate::token::{Edition, KEYWORD_BYTES_MAX, T, keyword_packed, pack};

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

const SPACES: u64 = 0x2020_2020_2020_2020;
const LOW_BITS: u64 = 0x0101_0101_0101_0101;
const HIGH_BITS: u64 = 0x8080_8080_8080_8080;

#[inline]
fn word_at(src: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(src[at..at + 8].try_into().expect("8 bytes"))
}

#[inline]
fn zero_bytes(word: u64) -> u64 {
    word.wrapping_sub(LOW_BITS) & !word & HIGH_BITS
}

fn find_byte(src: &[u8], from: usize, byte: u8) -> usize {
    let pattern = LOW_BITS * byte as u64;
    let mut at = from;
    while at + 8 <= src.len() {
        let hits = zero_bytes(word_at(src, at) ^ pattern);
        if hits != 0 {
            return at + (hits.trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    while at < src.len() && src[at] != byte {
        at += 1;
    }
    at
}

fn find_either(src: &[u8], from: usize, first: u8, second: u8) -> usize {
    let pattern_first = LOW_BITS * first as u64;
    let pattern_second = LOW_BITS * second as u64;
    let mut at = from;
    while at + 8 <= src.len() {
        let word = word_at(src, at);
        let hits = zero_bytes(word ^ pattern_first) | zero_bytes(word ^ pattern_second);
        if hits != 0 {
            return at + (hits.trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    while at < src.len() && src[at] != first && src[at] != second {
        at += 1;
    }
    at
}

#[inline]
fn skip_spaces(src: &[u8], mut at: usize) -> usize {
    while at < src.len() {
        let b = src[at];
        if b == b' ' && at + 8 <= src.len() {
            let word = word_at(src, at) ^ SPACES;
            if word == 0 {
                at += 8;
            } else {
                at += (word.trailing_zeros() / 8) as usize;
            }
            continue;
        }
        if CLASS[b as usize] != C_SPACE {
            break;
        }
        at += 1;
    }
    at
}

#[inline]
fn ident_kind(src: &[u8], start: usize, end: usize, edition: Edition) -> T {
    let length = end - start;
    if length > KEYWORD_BYTES_MAX {
        return T::Ident;
    }
    let key = if start + 8 <= src.len() {
        let word = word_at(src, start);
        if length == 8 { word } else { word & ((1u64 << (8 * length)) - 1) }
    } else {
        pack(&src[start..end])
    };
    keyword_packed(key, edition)
}

pub const BLOCK_SLACK_BYTES: usize = 96;

const fn fast_table() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut byte = 0;
    while byte < 128 {
        let c = byte as u8;
        if c.is_ascii_alphabetic() || c == b'_' {
            table[byte] = 2;
        } else if c.is_ascii_digit() {
            table[byte] = 3;
        } else if punct(c) as u8 != T::Unknown as u8 && c != b'/' && c != b'\'' && c != b'"' {
            table[byte] = 1;
        }
        byte += 1;
    }
    table
}

const FAST: [u8; 256] = fast_table();

const fn after_ident_table() -> [bool; 256] {
    let mut table = [false; 256];
    let mut byte = 0;
    while byte < 256 {
        table[byte] = byte >= 0x80 || byte == b'"' as usize || byte == b'\'' as usize || byte == b'#' as usize;
        byte += 1;
    }
    table
}

const AFTER_IDENT_SPECIAL: [bool; 256] = after_ident_table();

#[inline]
fn plain_integer(word: u64, run: usize, after: u8) -> bool {
    if run > 8 || after == b'.' || AFTER_IDENT_SPECIAL[after as usize] {
        return false;
    }
    let mask = u64::MAX >> (64 - 8 * run);
    let lower = (word | (LOW_BITS * 0x20)) & mask;
    let exponent = zero_bytes(lower ^ (LOW_BITS * b'e' as u64)) & HIGH_BITS & mask;
    let base_prefix = run > 1 && (word & 0xff) as u8 == b'0' && matches!((word >> 8) as u8, b'x' | b'b' | b'o');
    exponent == 0 && !base_prefix
}

#[inline]
fn masks64(src: &[u8], at: usize) -> (u64, u64) {
    let mut ident = 0u64;
    let mut space = 0u64;
    for quarter in 0..4 {
        let (ident_part, space_part) = masks16(src, at + 16 * quarter);
        ident |= (ident_part as u64) << (16 * quarter);
        space |= (space_part as u64) << (16 * quarter);
    }
    (ident, space)
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn masks16(src: &[u8], at: usize) -> (u32, u32) {
    use std::arch::x86_64::*;
    assert!(at + 16 <= src.len());
    unsafe {
        let block = _mm_loadu_si128(src.as_ptr().add(at) as *const __m128i);
        let lower = _mm_or_si128(block, _mm_set1_epi8(0x20));
        let letter = _mm_and_si128(
            _mm_cmpgt_epi8(lower, _mm_set1_epi8(b'a' as i8 - 1)),
            _mm_cmplt_epi8(lower, _mm_set1_epi8(b'z' as i8 + 1)),
        );
        let digit = _mm_and_si128(
            _mm_cmpgt_epi8(block, _mm_set1_epi8(b'0' as i8 - 1)),
            _mm_cmplt_epi8(block, _mm_set1_epi8(b'9' as i8 + 1)),
        );
        let underscore = _mm_cmpeq_epi8(block, _mm_set1_epi8(b'_' as i8));
        let ident = _mm_or_si128(_mm_or_si128(letter, digit), underscore);
        let control = _mm_and_si128(_mm_cmpgt_epi8(block, _mm_set1_epi8(8)), _mm_cmplt_epi8(block, _mm_set1_epi8(14)));
        let space = _mm_or_si128(_mm_cmpeq_epi8(block, _mm_set1_epi8(b' ' as i8)), control);
        (_mm_movemask_epi8(ident) as u32, _mm_movemask_epi8(space) as u32)
    }
}

#[cfg(not(target_arch = "x86_64"))]
#[inline]
fn masks16(src: &[u8], at: usize) -> (u32, u32) {
    let mut ident = 0u32;
    let mut space = 0u32;
    for offset in 0..16 {
        let b = src[at + offset];
        ident |= (IDENT_CONTINUE[b as usize] as u32) << offset;
        space |= ((CLASS[b as usize] == C_SPACE) as u32) << offset;
    }
    (ident, space)
}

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
        loop {
            at = find_either(src, at, quote, b'\\');
            if at >= src.len() {
                break;
            }
            if src[at] == quote {
                self.pos = at + 1;
                return true;
            }
            at += 2;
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
        find_byte(self.src, from, b'\n')
    }
}

struct Columns {
    kinds: *mut T,
    starts: *mut u32,
    ends: *mut u32,
    capacity: usize,
}

fn blocks(src: &[u8], pos: usize, limit: usize, count: usize, columns: &Columns, edition: Edition) -> (usize, usize) {
    blocks_with(src, pos, limit, count, columns, edition, masks64)
}

#[inline(always)]
fn blocks_with(
    src: &[u8],
    mut pos: usize,
    limit: usize,
    mut count: usize,
    columns: &Columns,
    edition: Edition,
    masks: impl Fn(&[u8], usize) -> (u64, u64),
) -> (usize, usize) {
    let (kinds, starts_out, ends_out) = (columns.kinds, columns.starts, columns.ends);
    'blocks: while pos < limit {
        let (ident, space) = masks(src, pos);
        assert!(pos + BLOCK_SLACK_BYTES <= src.len() && count + 64 < columns.capacity);
        let block = unsafe { src.as_ptr().add(pos) };
        let mut starts = (ident & !(ident << 1)) | (!ident & !space);
        let ends = ident & !(ident >> 1);
        while starts != 0 {
            let offset = starts.trailing_zeros() as usize;
            starts &= starts - 1;
            let start = pos + offset;
            let (b, after, word, length) = unsafe {
                let at = block.add(offset);
                let b = *at;
                let length = if FAST[b as usize] >= 2 {
                    (ends >> offset).trailing_zeros() as usize + 1
                } else {
                    1
                };
                (b, *at.add(length), u64::from_le((at as *const u64).read_unaligned()), length)
            };
            let fast = FAST[b as usize];
            let plain = match fast {
                1 => true,
                2 => offset + length < 64 && !AFTER_IDENT_SPECIAL[after as usize],
                3 => offset + length < 64 && plain_integer(word, length, after),
                _ => false,
            };
            if !plain {
                pos = start;
                break 'blocks;
            }
            let kind = match fast {
                2 => {
                    if length > KEYWORD_BYTES_MAX {
                        T::Ident
                    } else {
                        keyword_packed(word & (u64::MAX >> (64 - 8 * length)), edition)
                    }
                }
                3 => T::Int,
                _ => PUNCT[b as usize],
            };
            unsafe {
                kinds.add(count).write(kind);
                starts_out.add(count).write(start as u32);
                ends_out.add(count).write((start + length) as u32);
            }
            count += 1;
        }
        pos += 64;
    }
    (pos, count)
}

pub const INVISIBLE_OPEN: char = '\u{2e28}';
pub const INVISIBLE_CLOSE: char = '\u{2e29}';

pub fn lex(source: &str, edition: Edition, out: &mut Tokens) {
    lex_with(source, edition, false, out);
}

pub fn lex_with(source: &str, edition: Edition, invisible: bool, out: &mut Tokens) {
    let src = source.as_bytes();
    assert!(src.len() <= SOURCE_BYTES_MAX);
    out.kind.clear();
    out.start.clear();
    out.end.clear();
    out.errors.clear();
    let capacity = src.len() + 2;
    out.kind.reserve(capacity);
    out.start.reserve(capacity);
    out.end.reserve(capacity);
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
    let kinds = out.kind.as_mut_ptr();
    let starts_out = out.start.as_mut_ptr();
    let ends_out = out.end.as_mut_ptr();
    let mut count = 0usize;
    let edition = lx.edition;
    let block_limit = src.len().saturating_sub(BLOCK_SLACK_BYTES);
    while lx.pos < src.len() {
        let mut pos = lx.pos;
        if pos < block_limit {
            let columns = Columns {
                kinds,
                starts: starts_out,
                ends: ends_out,
                capacity,
            };
            (pos, count) = blocks(src, pos, block_limit, count, &columns, edition);
        }
        lx.pos = pos;
        if pos >= src.len() {
            break;
        }
        let start = pos;
        let b = src[start];
        let kind = match CLASS[b as usize] {
            C_SPACE => {
                lx.pos = skip_spaces(src, start + 1);
                continue;
            }
            C_PUNCT => {
                lx.pos += 1;
                PUNCT[b as usize]
            }
            C_IDENT => {
                lx.pos += 1;
                lx.eat_ident_rest();
                ident_kind(src, start, lx.pos, lx.edition)
            }
            C_PREFIX => prefixed(&mut lx, errors, start),
            C_DIGIT => {
                let field = unsafe {
                    count > 0
                        && *kinds.add(count - 1) == T::Dot
                        && !(count > 1 && *kinds.add(count - 2) == T::Dot && *ends_out.add(count - 2) == *starts_out.add(count - 1))
                };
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
                if invisible && c == INVISIBLE_OPEN {
                    T::OpenParen
                } else if invisible && c == INVISIBLE_CLOSE {
                    T::CloseParen
                } else if is_id_start_char(c) {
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
        assert!(count + 1 < capacity);
        unsafe {
            kinds.add(count).write(kind);
            starts_out.add(count).write(start as u32);
            ends_out.add(count).write(lx.pos as u32);
        }
        count += 1;
    }
    assert!(count < capacity);
    unsafe {
        kinds.add(count).write(T::Eof);
        starts_out.add(count).write(src.len() as u32);
        ends_out.add(count).write(src.len() as u32);
        out.kind.set_len(count + 1);
        out.start.set_len(count + 1);
        out.end.set_len(count + 1);
    }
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
    ident_kind(lx.src, start, lx.pos, lx.edition)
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
