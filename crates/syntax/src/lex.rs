use crate::hash::Hasher;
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

const LOW_BITS: u64 = 0x0101_0101_0101_0101;
const HIGH_BITS: u64 = 0x8080_8080_8080_8080;

const fn len_masks() -> [u64; 65] {
    let mut table = [0u64; 65];
    table[1] = 0x0000_0000_0000_00ff;
    table[2] = 0x0000_0000_0000_ffff;
    table[3] = 0x0000_0000_00ff_ffff;
    table[4] = 0x0000_0000_ffff_ffff;
    table[5] = 0x0000_00ff_ffff_ffff;
    table[6] = 0x0000_ffff_ffff_ffff;
    table[7] = 0x00ff_ffff_ffff_ffff;
    table[8] = 0xffff_ffff_ffff_ffff;
    table
}

static LEN_MASK: [u64; 65] = len_masks();

#[inline(always)]
fn word_at(src: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(src[at..at + 8].try_into().expect("8 bytes"))
}

#[inline(always)]
fn zero_bytes(word: u64) -> u64 {
    word.wrapping_sub(LOW_BITS) & !word & HIGH_BITS
}

#[inline(always)]
fn swar_eq_byte(word: u64, byte: u8) -> u64 {
    let x = word ^ (LOW_BITS * byte as u64);
    let nz = ((x & !HIGH_BITS) + (LOW_BITS * 0x7f)) | x;
    !nz & HIGH_BITS
}

#[inline(always)]
fn find_byte_swar(src: &[u8], from: usize, byte: u8) -> usize {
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

#[inline(always)]
fn find_either_swar(src: &[u8], from: usize, first: u8, second: u8) -> usize {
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

#[inline(always)]
fn swar_ident_hi(word: u64) -> u64 {
    let ascii = word & !HIGH_BITS;
    let lower = ascii | (LOW_BITS * 0x20);
    let letter = (lower + LOW_BITS * 0x1f) & !(lower + LOW_BITS * 0x05);
    let digit = (ascii + LOW_BITS * 0x50) & !(ascii + LOW_BITS * 0x46);
    let under = swar_eq_byte(word, b'_');
    (letter | digit | under) & !word & HIGH_BITS
}

#[inline(always)]
fn swar_space_hi(word: u64) -> u64 {
    let ascii = word & !HIGH_BITS;
    let ctrl = (ascii + LOW_BITS * 0x77) & !(ascii + LOW_BITS * 0x72);
    let sp = swar_eq_byte(word, b' ');
    (ctrl | sp) & !word & HIGH_BITS
}

#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
fn swar_pack8(hi: u64) -> u32 {
    (hi.wrapping_mul(0x0002_0408_1020_4081) >> 56) as u32
}

#[inline(always)]
fn eat_ident_swar(src: &[u8], mut at: usize) -> usize {
    let len = src.len();
    while at + 8 <= len {
        let non_ident = !swar_ident_hi(word_at(src, at)) & HIGH_BITS;
        if non_ident != 0 {
            return at + (non_ident.trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    while at < len && IDENT_CONTINUE[src[at] as usize] {
        at += 1;
    }
    at
}

#[inline(always)]
fn skip_spaces_swar(src: &[u8], mut at: usize) -> usize {
    let len = src.len();
    while at + 8 <= len {
        let non_space = !swar_space_hi(word_at(src, at)) & HIGH_BITS;
        if non_space != 0 {
            return at + (non_space.trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    while at < len && CLASS[src[at] as usize] == C_SPACE {
        at += 1;
    }
    at
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn find_byte_avx2(src: &[u8], from: usize, byte: u8) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let mut at = from;
    let needle = _mm256_set1_epi8(byte as i8);
    while at + 32 <= len {
        let chunk = unsafe { _mm256_loadu_si256(ptr.add(at) as *const __m256i) };
        let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(chunk, needle)) as u32;
        if mask != 0 {
            return at + mask.trailing_zeros() as usize;
        }
        at += 32;
    }
    find_byte_swar(src, at, byte)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn find_either_avx2(src: &[u8], from: usize, first: u8, second: u8) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let mut at = from;
    let n1 = _mm256_set1_epi8(first as i8);
    let n2 = _mm256_set1_epi8(second as i8);
    while at + 32 <= len {
        let chunk = unsafe { _mm256_loadu_si256(ptr.add(at) as *const __m256i) };
        let eq = _mm256_or_si256(_mm256_cmpeq_epi8(chunk, n1), _mm256_cmpeq_epi8(chunk, n2));
        let mask = _mm256_movemask_epi8(eq) as u32;
        if mask != 0 {
            return at + mask.trailing_zeros() as usize;
        }
        at += 32;
    }
    find_either_swar(src, at, first, second)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn skip_spaces_avx2(src: &[u8], mut at: usize) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let sp = _mm256_set1_epi8(b' ' as i8);
    let c_off = _mm256_set1_epi8(0x77u8 as i8);
    let c_lim = _mm256_set1_epi8(-123i8);
    while at + 32 <= len {
        let chunk = unsafe { _mm256_loadu_si256(ptr.add(at) as *const __m256i) };
        let is_sp = _mm256_cmpeq_epi8(chunk, sp);
        let is_ctrl = _mm256_cmpgt_epi8(c_lim, _mm256_add_epi8(chunk, c_off));
        let mask = _mm256_movemask_epi8(_mm256_or_si256(is_sp, is_ctrl)) as u32;
        let not_sp = !mask;
        if not_sp != 0 {
            return at + not_sp.trailing_zeros() as usize;
        }
        at += 32;
    }
    skip_spaces_swar(src, at)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
#[inline]
unsafe fn find_byte_avx512(src: &[u8], from: usize, byte: u8) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let mut at = from;
    let needle = _mm512_set1_epi8(byte as i8);
    while at + 64 <= len {
        let chunk = unsafe { _mm512_loadu_si512(ptr.add(at) as *const __m512i) };
        let mask = _mm512_cmpeq_epi8_mask(chunk, needle);
        if mask != 0 {
            return at + mask.trailing_zeros() as usize;
        }
        at += 64;
    }
    find_byte_swar(src, at, byte)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
#[inline]
unsafe fn find_either_avx512(src: &[u8], from: usize, first: u8, second: u8) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let mut at = from;
    let n1 = _mm512_set1_epi8(first as i8);
    let n2 = _mm512_set1_epi8(second as i8);
    while at + 64 <= len {
        let chunk = unsafe { _mm512_loadu_si512(ptr.add(at) as *const __m512i) };
        let mask = _mm512_cmpeq_epi8_mask(chunk, n1) | _mm512_cmpeq_epi8_mask(chunk, n2);
        if mask != 0 {
            return at + mask.trailing_zeros() as usize;
        }
        at += 64;
    }
    find_either_swar(src, at, first, second)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
#[inline]
unsafe fn skip_spaces_avx512(src: &[u8], mut at: usize) -> usize {
    use std::arch::x86_64::*;
    let len = src.len();
    let ptr = src.as_ptr();
    let sp = _mm512_set1_epi8(b' ' as i8);
    let c_off = _mm512_set1_epi8(0x77u8 as i8);
    let c_lim = _mm512_set1_epi8(-123i8);
    while at + 64 <= len {
        let chunk = unsafe { _mm512_loadu_si512(ptr.add(at) as *const __m512i) };
        let mask = _mm512_cmpeq_epi8_mask(chunk, sp) | _mm512_cmpgt_epi8_mask(c_lim, _mm512_add_epi8(chunk, c_off));
        let not_sp = !mask;
        if not_sp != 0 {
            return at + not_sp.trailing_zeros() as usize;
        }
        at += 64;
    }
    skip_spaces_swar(src, at)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
#[inline]
unsafe fn masks64_avx512(src: &[u8], at: usize) -> (u64, u64) {
    use std::arch::x86_64::*;
    let block = unsafe { _mm512_loadu_si512(src.as_ptr().add(at) as *const __m512i) };
    let lower = _mm512_or_si512(block, _mm512_set1_epi8(0x20));
    let letter = _mm512_cmpgt_epi8_mask(_mm512_set1_epi8(-102), _mm512_add_epi8(lower, _mm512_set1_epi8(0x1f)));
    let digit = _mm512_cmpgt_epi8_mask(_mm512_set1_epi8(-118), _mm512_add_epi8(block, _mm512_set1_epi8(0x50)));
    let underscore = _mm512_cmpeq_epi8_mask(block, _mm512_set1_epi8(b'_' as i8));
    let ident = letter | digit | underscore;
    let control = _mm512_cmpgt_epi8_mask(_mm512_set1_epi8(-123), _mm512_add_epi8(block, _mm512_set1_epi8(0x77)));
    let space = _mm512_cmpeq_epi8_mask(block, _mm512_set1_epi8(b' ' as i8)) | control;
    (ident, space)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn masks32_avx2(src: &[u8], at: usize) -> (u32, u32) {
    use std::arch::x86_64::*;
    let block = unsafe { _mm256_loadu_si256(src.as_ptr().add(at) as *const __m256i) };
    let lower = _mm256_or_si256(block, _mm256_set1_epi8(0x20));
    let letter = _mm256_cmpgt_epi8(_mm256_set1_epi8(-102), _mm256_add_epi8(lower, _mm256_set1_epi8(0x1f)));
    let digit = _mm256_cmpgt_epi8(_mm256_set1_epi8(-118), _mm256_add_epi8(block, _mm256_set1_epi8(0x50)));
    let underscore = _mm256_cmpeq_epi8(block, _mm256_set1_epi8(b'_' as i8));
    let ident = _mm256_or_si256(_mm256_or_si256(letter, digit), underscore);
    let control = _mm256_cmpgt_epi8(_mm256_set1_epi8(-123), _mm256_add_epi8(block, _mm256_set1_epi8(0x77)));
    let space = _mm256_or_si256(_mm256_cmpeq_epi8(block, _mm256_set1_epi8(b' ' as i8)), control);
    (_mm256_movemask_epi8(ident) as u32, _mm256_movemask_epi8(space) as u32)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn masks64_avx2(src: &[u8], at: usize) -> (u64, u64) {
    let (i0, s0) = unsafe { masks32_avx2(src, at) };
    let (i1, s1) = unsafe { masks32_avx2(src, at + 32) };
    ((i0 as u64) | ((i1 as u64) << 32), (s0 as u64) | ((s1 as u64) << 32))
}

#[inline(always)]
fn ident_kind(src: &[u8], start: usize, end: usize, edition: Edition) -> T {
    let length = end - start;
    if length > KEYWORD_BYTES_MAX {
        return T::Ident;
    }
    if length == 1 {
        return if src[start] == b'_' { T::KwUnderscore } else { T::Ident };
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

const FK_SPECIAL: u8 = 0;
const FK_IDENT: u8 = 1;
const FK_DIGIT: u8 = 2;

const fn fast_kind_table() -> [u8; 256] {
    let mut table = [FK_SPECIAL; 256];
    let mut byte = 0;
    while byte < 128 {
        let c = byte as u8;
        if c.is_ascii_alphabetic() || c == b'_' {
            table[byte] = FK_IDENT;
        } else if c.is_ascii_digit() {
            table[byte] = FK_DIGIT;
        } else if punct(c) as u8 != T::Unknown as u8 && c != b'/' && c != b'\'' && c != b'"' {
            table[byte] = punct(c) as u8;
        }
        byte += 1;
    }
    table
}

const FAST_KIND: [u8; 256] = fast_kind_table();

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

#[inline(always)]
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
fn masks64_baseline(src: &[u8], at: usize) -> (u64, u64) {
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
        let letter = _mm_cmpgt_epi8(_mm_set1_epi8(-102), _mm_add_epi8(lower, _mm_set1_epi8(0x1f)));
        let digit = _mm_cmpgt_epi8(_mm_set1_epi8(-118), _mm_add_epi8(block, _mm_set1_epi8(0x50)));
        let underscore = _mm_cmpeq_epi8(block, _mm_set1_epi8(b'_' as i8));
        let ident = _mm_or_si128(_mm_or_si128(letter, digit), underscore);
        let control = _mm_cmpgt_epi8(_mm_set1_epi8(-123), _mm_add_epi8(block, _mm_set1_epi8(0x77)));
        let space = _mm_or_si128(_mm_cmpeq_epi8(block, _mm_set1_epi8(b' ' as i8)), control);
        (_mm_movemask_epi8(ident) as u32, _mm_movemask_epi8(space) as u32)
    }
}

#[cfg(not(target_arch = "x86_64"))]
#[inline]
fn masks16(src: &[u8], at: usize) -> (u32, u32) {
    let w0 = word_at(src, at);
    let w1 = word_at(src, at + 8);
    let ident = swar_pack8(swar_ident_hi(w0)) | (swar_pack8(swar_ident_hi(w1)) << 8);
    let space = swar_pack8(swar_space_hi(w0)) | (swar_pack8(swar_space_hi(w1)) << 8);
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
    #[inline(always)]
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
            self.pos = eat_ident_swar(self.src, self.pos);
            let b = self.byte(self.pos);
            if b >= 0x80 && self.pos < self.src.len() {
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

    #[inline(always)]
    fn eat_quoted(
        &mut self,
        quote: u8,
        errors: &mut Vec<LexError>,
        start: usize,
        find_either: impl Fn(&[u8], usize, u8, u8) -> usize,
    ) -> bool {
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

    #[inline(always)]
    fn eat_raw(&mut self, errors: &mut Vec<LexError>, start: usize, find_byte: impl Fn(&[u8], usize, u8) -> usize) -> bool {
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
            at = find_byte(src, at, b'"');
            if at >= src.len() {
                break;
            }
            let mut count = 0;
            while count < hashes && at + 1 + count < src.len() && src[at + 1 + count] == b'#' {
                count += 1;
            }
            if count == hashes {
                self.pos = at + 1 + hashes;
                return true;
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

    fn line_doc(&self, at: usize) -> Option<T> {
        match self.byte(at + 2) {
            b'!' => Some(T::DocInnerLine),
            b'/' if self.byte(at + 3) != b'/' => Some(T::DocOuterLine),
            _ => None,
        }
    }

    fn block_doc(&self, at: usize) -> Option<T> {
        match self.byte(at + 2) {
            b'!' => Some(T::DocInnerBlock),
            b'*' if !matches!(self.byte(at + 3), b'*' | b'/') => Some(T::DocOuterBlock),
            _ => None,
        }
    }

    #[inline(always)]
    fn block_comment(&mut self, errors: &mut Vec<LexError>, start: usize, find_either: impl Fn(&[u8], usize, u8, u8) -> usize) {
        let src = self.src;
        let mut depth = 1u32;
        let mut at = self.pos + 2;
        while at < src.len() {
            at = find_either(src, at, b'*', b'/');
            if at + 1 >= src.len() {
                break;
            }
            let b = src[at];
            if b == b'*' && src[at + 1] == b'/' {
                depth -= 1;
                at += 2;
                if depth == 0 {
                    self.pos = at;
                    return;
                }
            } else if b == b'/' && src[at + 1] == b'*' {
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
}

trait Scanner: Copy {
    unsafe fn masks64(self, src: &[u8], at: usize) -> (u64, u64);
    unsafe fn find_byte(self, src: &[u8], from: usize, byte: u8) -> usize;
    unsafe fn find_either(self, src: &[u8], from: usize, first: u8, second: u8) -> usize;
    unsafe fn skip_spaces(self, src: &[u8], at: usize) -> usize;
}

#[derive(Clone, Copy)]
struct BaselineScanner;

impl Scanner for BaselineScanner {
    #[inline(always)]
    unsafe fn masks64(self, src: &[u8], at: usize) -> (u64, u64) {
        masks64_baseline(src, at)
    }

    #[inline(always)]
    unsafe fn find_byte(self, src: &[u8], from: usize, byte: u8) -> usize {
        find_byte_swar(src, from, byte)
    }

    #[inline(always)]
    unsafe fn find_either(self, src: &[u8], from: usize, first: u8, second: u8) -> usize {
        find_either_swar(src, from, first, second)
    }

    #[inline(always)]
    unsafe fn skip_spaces(self, src: &[u8], at: usize) -> usize {
        skip_spaces_swar(src, at)
    }
}

#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
struct Avx2Scanner;

#[cfg(target_arch = "x86_64")]
impl Scanner for Avx2Scanner {
    #[inline(always)]
    unsafe fn masks64(self, src: &[u8], at: usize) -> (u64, u64) {
        unsafe { masks64_avx2(src, at) }
    }

    #[inline(always)]
    unsafe fn find_byte(self, src: &[u8], from: usize, byte: u8) -> usize {
        unsafe { find_byte_avx2(src, from, byte) }
    }

    #[inline(always)]
    unsafe fn find_either(self, src: &[u8], from: usize, first: u8, second: u8) -> usize {
        unsafe { find_either_avx2(src, from, first, second) }
    }

    #[inline(always)]
    unsafe fn skip_spaces(self, src: &[u8], at: usize) -> usize {
        unsafe { skip_spaces_avx2(src, at) }
    }
}

#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
struct Avx512Scanner;

#[cfg(target_arch = "x86_64")]
impl Scanner for Avx512Scanner {
    #[inline(always)]
    unsafe fn masks64(self, src: &[u8], at: usize) -> (u64, u64) {
        unsafe { masks64_avx512(src, at) }
    }

    #[inline(always)]
    unsafe fn find_byte(self, src: &[u8], from: usize, byte: u8) -> usize {
        unsafe { find_byte_avx512(src, from, byte) }
    }

    #[inline(always)]
    unsafe fn find_either(self, src: &[u8], from: usize, first: u8, second: u8) -> usize {
        unsafe { find_either_avx512(src, from, first, second) }
    }

    #[inline(always)]
    unsafe fn skip_spaces(self, src: &[u8], at: usize) -> usize {
        unsafe { skip_spaces_avx512(src, at) }
    }
}

trait TokenSink {
    fn ensure(&mut self, need: usize);
    fn prev_is_field_dot(&self) -> bool;
    unsafe fn write_unchecked(&mut self, kind: T, start: u32, end: u32);
}

struct VecSink<'a> {
    out: &'a mut Tokens,
    kinds: *mut T,
    starts: *mut u32,
    ends: *mut u32,
    count: usize,
    capacity: usize,
}

impl<'a> VecSink<'a> {
    fn new(out: &'a mut Tokens, src_len: usize) -> Self {
        out.kind.clear();
        out.start.clear();
        out.end.clear();
        out.errors.clear();
        let initial = (src_len / 3 + 128).min(src_len + 2);
        if out.kind.capacity() < initial {
            out.kind.reserve(initial);
        }
        if out.start.capacity() < initial {
            out.start.reserve(initial);
        }
        if out.end.capacity() < initial {
            out.end.reserve(initial);
        }
        let capacity = out.kind.capacity().min(out.start.capacity()).min(out.end.capacity());
        VecSink {
            kinds: out.kind.as_mut_ptr(),
            starts: out.start.as_mut_ptr(),
            ends: out.end.as_mut_ptr(),
            out,
            count: 0,
            capacity,
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, need: usize) {
        let target = (self.capacity.max(128) * 2).max(self.count + need + 64);
        unsafe {
            self.out.kind.set_len(self.count);
            self.out.start.set_len(self.count);
            self.out.end.set_len(self.count);
        }
        self.out.kind.reserve(target - self.count);
        self.out.start.reserve(target - self.count);
        self.out.end.reserve(target - self.count);
        self.kinds = self.out.kind.as_mut_ptr();
        self.starts = self.out.start.as_mut_ptr();
        self.ends = self.out.end.as_mut_ptr();
        self.capacity = self.out.kind.capacity().min(self.out.start.capacity()).min(self.out.end.capacity());
    }

    fn finish(mut self, end_pos: u32) {
        self.ensure(2);
        unsafe {
            self.write_unchecked(T::Eof, end_pos, end_pos);
            self.out.kind.set_len(self.count);
            self.out.start.set_len(self.count);
            self.out.end.set_len(self.count);
        }
    }
}

impl<'a> TokenSink for VecSink<'a> {
    #[inline(always)]
    fn ensure(&mut self, need: usize) {
        if self.count + need > self.capacity {
            self.grow(need);
        }
    }

    #[inline(always)]
    fn prev_is_field_dot(&self) -> bool {
        let count = self.count;
        unsafe {
            count > 0
                && *self.kinds.add(count - 1) == T::Dot
                && !(count > 1 && *self.kinds.add(count - 2) == T::Dot && *self.ends.add(count - 2) == *self.starts.add(count - 1))
        }
    }

    #[inline(always)]
    unsafe fn write_unchecked(&mut self, kind: T, start: u32, end: u32) {
        let c = self.count;
        unsafe {
            self.kinds.add(c).write(kind);
            self.starts.add(c).write(start);
            self.ends.add(c).write(end);
        }
        self.count = c + 1;
    }
}

struct HashSink<'a> {
    src: &'a [u8],
    hasher: Hasher,
    prev_kind: T,
    prev_end: u32,
    prev2_kind: T,
    prev2_end: u32,
    prev_start: u32,
    total: usize,
}

impl<'a> HashSink<'a> {
    fn new(src: &'a [u8]) -> Self {
        HashSink {
            src,
            hasher: Hasher::new(),
            prev_kind: T::Eof,
            prev_end: 0,
            prev2_kind: T::Eof,
            prev2_end: 0,
            prev_start: 0,
            total: 0,
        }
    }
}

impl<'a> TokenSink for HashSink<'a> {
    #[inline(always)]
    fn ensure(&mut self, _need: usize) {}

    #[inline(always)]
    fn prev_is_field_dot(&self) -> bool {
        self.total > 0 && self.prev_kind == T::Dot && !(self.total > 1 && self.prev2_kind == T::Dot && self.prev2_end == self.prev_start)
    }

    #[inline(always)]
    unsafe fn write_unchecked(&mut self, kind: T, start: u32, end: u32) {
        self.prev2_kind = self.prev_kind;
        self.prev2_end = self.prev_end;
        self.prev_kind = kind;
        self.prev_start = start;
        self.prev_end = end;
        self.total += 1;
        if !kind.is_doc() {
            let len = (end - start) as usize;
            let header = (kind as u64) | ((len as u64) << 8);
            self.hasher.word(header);
            if len <= 8 && (start as usize) + 8 <= self.src.len() {
                let raw = unsafe { u64::from_le((self.src.as_ptr().add(start as usize) as *const u64).read_unaligned()) };
                let masked = if len == 8 { raw } else { raw & ((1u64 << (8 * len)) - 1) };
                self.hasher.word(masked);
            } else {
                self.hasher.bytes(&self.src[start as usize..end as usize]);
            }
        }
    }
}

#[inline(always)]
unsafe fn blocks_with<S: TokenSink, C: Scanner>(
    src: &[u8],
    mut pos: usize,
    limit: usize,
    sink: &mut S,
    edition: Edition,
    scanner: C,
) -> usize {
    assert!(limit + BLOCK_SLACK_BYTES <= src.len());
    'blocks: while pos < limit {
        sink.ensure(66);
        let (ident, space) = unsafe { scanner.masks64(src, pos) };
        let block = unsafe { src.as_ptr().add(pos) };
        let mut starts = (ident & !(ident << 1)) | (!ident & !space);
        let ends = ident & !(ident >> 1);
        while starts != 0 {
            let offset = starts.trailing_zeros() as usize;
            starts &= starts - 1;
            let start = pos + offset;
            let at = unsafe { block.add(offset) };
            let b = unsafe { *at };
            let fk = FAST_KIND[b as usize];
            if fk >= 3 {
                unsafe {
                    sink.write_unchecked(std::mem::transmute::<u8, T>(fk), start as u32, (start + 1) as u32);
                }
                continue;
            }
            if fk == FK_IDENT {
                let length = (ends >> offset).trailing_zeros() as usize + 1;
                let after = unsafe { *at.add(length) };
                if !AFTER_IDENT_SPECIAL[after as usize] {
                    if offset + length < 64 || !IDENT_CONTINUE[after as usize] {
                        let mask = unsafe { *LEN_MASK.get_unchecked(length) };
                        let word = unsafe { u64::from_le((at as *const u64).read_unaligned()) };
                        let kind = keyword_packed(word & mask, edition);
                        unsafe {
                            sink.write_unchecked(kind, start as u32, (start + length) as u32);
                        }
                        continue;
                    }
                    let end = eat_ident_swar(src, start + length);
                    let tail = if end < src.len() { src[end] } else { 0 };
                    if !AFTER_IDENT_SPECIAL[tail as usize] {
                        let kind = ident_kind(src, start, end, edition);
                        unsafe {
                            sink.write_unchecked(kind, start as u32, end as u32);
                        }
                        pos = end;
                        continue 'blocks;
                    }
                }
                return start;
            }
            if fk == FK_DIGIT {
                let length = (ends >> offset).trailing_zeros() as usize + 1;
                let after = unsafe { *at.add(length) };
                if offset + length < 64 && after != b'.' && !AFTER_IDENT_SPECIAL[after as usize] {
                    if length == 1 {
                        unsafe {
                            sink.write_unchecked(T::Int, start as u32, (start + 1) as u32);
                        }
                        continue;
                    }
                    if length <= 8 {
                        let word = unsafe { u64::from_le((at as *const u64).read_unaligned()) };
                        if plain_integer(word, length, after) {
                            unsafe {
                                sink.write_unchecked(T::Int, start as u32, (start + length) as u32);
                            }
                            continue;
                        }
                    }
                    if length >= 3 && b == b'0' && unsafe { *at.add(1) } == b'x' && unsafe { *at.add(2) }.is_ascii_hexdigit() {
                        unsafe {
                            sink.write_unchecked(T::Int, start as u32, (start + length) as u32);
                        }
                        continue;
                    }
                }
                return start;
            }
            if b == b'/' {
                let next = unsafe { *at.add(1) };
                if next == b'/' {
                    let nl = unsafe { scanner.find_byte(src, start + 2, b'\n') };
                    let third = unsafe { *at.add(2) };
                    if third == b'/' && unsafe { *at.add(3) } != b'/' && start + 2 < nl {
                        unsafe {
                            sink.write_unchecked(T::DocOuterLine, start as u32, nl as u32);
                        }
                    } else if third == b'!' && start + 2 < nl {
                        unsafe {
                            sink.write_unchecked(T::DocInnerLine, start as u32, nl as u32);
                        }
                    }
                    if nl < pos + 64 {
                        let next_off = nl - pos + 1;
                        starts = if next_off < 64 { starts & (!0u64 << next_off) } else { 0 };
                        continue;
                    }
                    pos = if nl < src.len() { nl + 1 } else { nl };
                    continue 'blocks;
                } else if next != b'*' {
                    unsafe {
                        sink.write_unchecked(T::Slash, start as u32, (start + 1) as u32);
                    }
                    continue;
                }
            } else if b == b'"' {
                let hit = unsafe { scanner.find_either(src, start + 1, b'"', b'\\') };
                if hit < src.len() && src[hit] == b'"' {
                    let end = hit + 1;
                    let after = if end < src.len() { src[end] } else { 0 };
                    if after < 0x80 && !IDENT_CONTINUE[after as usize] {
                        unsafe {
                            sink.write_unchecked(T::Str, start as u32, end as u32);
                        }
                        if end < pos + 64 {
                            starts &= !0u64 << (end - pos);
                            continue;
                        }
                        pos = end;
                        continue 'blocks;
                    }
                }
            } else if b == b'\'' {
                let first = unsafe { *at.add(1) };
                let second = unsafe { *at.add(2) };
                if second == b'\'' && first < 0x80 && first != b'\\' && first != b'\'' {
                    let after = unsafe { *at.add(3) };
                    if after < 0x80 && !IDENT_CONTINUE[after as usize] {
                        let end = start + 3;
                        unsafe {
                            sink.write_unchecked(T::Char, start as u32, end as u32);
                        }
                        if end < pos + 64 {
                            starts &= !0u64 << (end - pos);
                            continue;
                        }
                        pos = end;
                        continue 'blocks;
                    }
                } else if second != b'\'' && FAST_KIND[first as usize] == FK_IDENT && offset + 1 < 64 {
                    let ident_len = (ends >> (offset + 1)).trailing_zeros() as usize + 1;
                    if offset + 1 + ident_len < 64 {
                        let after = unsafe { *at.add(1 + ident_len) };
                        if !AFTER_IDENT_SPECIAL[after as usize] {
                            let end = start + 1 + ident_len;
                            unsafe {
                                sink.write_unchecked(T::Lifetime, start as u32, end as u32);
                            }
                            starts &= !0u64 << (end - pos);
                            continue;
                        }
                    }
                }
            }
            return start;
        }
        pos += 64;
    }
    pos
}

pub const INVISIBLE_OPEN: char = '\u{2e28}';
pub const INVISIBLE_CLOSE: char = '\u{2e29}';

#[inline(always)]
unsafe fn lex_kernel<S: TokenSink, C: Scanner>(
    source: &str,
    edition: Edition,
    invisible: bool,
    sink: &mut S,
    errors: &mut Vec<LexError>,
    scanner: C,
) {
    let src = source.as_bytes();
    assert!(src.len() <= SOURCE_BYTES_MAX);
    let mut lx = Lexer { src, pos: 0, edition };
    if src.starts_with("\u{feff}".as_bytes()) {
        lx.pos = 3;
    }
    let find_byte = |s: &[u8], a: usize, b: u8| unsafe { scanner.find_byte(s, a, b) };
    let find_either = |s: &[u8], a: usize, b: u8, c: u8| unsafe { scanner.find_either(s, a, b, c) };
    if src[lx.pos..].starts_with(b"#!") {
        let start = lx.pos;
        lx.pos += 2;
        loop {
            let at = lx.pos;
            match lx.byte(at) {
                b'[' => {
                    lx.pos = start;
                    break;
                }
                b if CLASS[b as usize] == C_SPACE => lx.pos = unsafe { scanner.skip_spaces(src, at + 1) },
                b if b >= 0x80 && is_unicode_space(decode(src, at).0) => lx.pos += decode(src, at).1,
                b'/' if lx.byte(at + 1) == b'/' && lx.line_doc(at).is_none() => lx.pos = find_byte(src, at, b'\n'),
                b'/' if lx.byte(at + 1) == b'*' && lx.block_doc(at).is_none() => lx.block_comment(&mut Vec::new(), at, find_either),
                _ => {
                    lx.pos = find_byte(src, start, b'\n');
                    break;
                }
            }
        }
    }
    let block_limit = src.len().saturating_sub(BLOCK_SLACK_BYTES);
    while lx.pos < src.len() {
        let mut pos = lx.pos;
        if pos < block_limit {
            pos = unsafe { blocks_with(src, pos, block_limit, sink, edition, scanner) };
        }
        lx.pos = pos;
        if pos >= src.len() {
            break;
        }
        let start = pos;
        let b = src[start];
        let kind = match CLASS[b as usize] {
            C_SPACE => {
                lx.pos = unsafe { scanner.skip_spaces(src, start + 1) };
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
            C_PREFIX => prefixed(&mut lx, errors, start, find_byte, find_either),
            C_DIGIT => {
                let field = sink.prev_is_field_dot();
                lx.number(field, errors, start)
            }
            C_SLASH => match lx.byte(start + 1) {
                b'/' => {
                    lx.pos = find_byte(src, start, b'\n');
                    let Some(kind) = lx.line_doc(start) else { continue };
                    kind
                }
                b'*' => {
                    lx.block_comment(errors, start, find_either);
                    let Some(kind) = lx.block_doc(start) else { continue };
                    kind
                }
                _ => {
                    lx.pos += 1;
                    T::Slash
                }
            },
            C_QUOTE => quote(&mut lx, errors, start, find_either),
            C_DQUOTE => {
                lx.pos += 1;
                lx.eat_quoted(b'"', errors, start, find_either);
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
        sink.ensure(2);
        unsafe {
            sink.write_unchecked(kind, start as u32, lx.pos as u32);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw,bmi1,bmi2")]
unsafe fn lex_with_avx512(source: &str, edition: Edition, invisible: bool, out: &mut Tokens) {
    let mut errors = Vec::new();
    let mut sink = VecSink::new(out, source.len());
    unsafe { lex_kernel(source, edition, invisible, &mut sink, &mut errors, Avx512Scanner) };
    sink.finish(source.len() as u32);
    out.errors = errors;
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,bmi1,bmi2")]
unsafe fn lex_with_avx2(source: &str, edition: Edition, invisible: bool, out: &mut Tokens) {
    let mut errors = Vec::new();
    let mut sink = VecSink::new(out, source.len());
    unsafe { lex_kernel(source, edition, invisible, &mut sink, &mut errors, Avx2Scanner) };
    sink.finish(source.len() as u32);
    out.errors = errors;
}

fn lex_with_baseline(source: &str, edition: Edition, invisible: bool, out: &mut Tokens) {
    let mut errors = Vec::new();
    let mut sink = VecSink::new(out, source.len());
    unsafe { lex_kernel(source, edition, invisible, &mut sink, &mut errors, BaselineScanner) };
    sink.finish(source.len() as u32);
    out.errors = errors;
}

pub fn lex(source: &str, edition: Edition, out: &mut Tokens) {
    lex_with(source, edition, false, out);
}

pub fn lex_with(source: &str, edition: Edition, invisible: bool, out: &mut Tokens) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("bmi1")
            && std::arch::is_x86_feature_detected!("bmi2")
        {
            unsafe { lex_with_avx512(source, edition, invisible, out) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("bmi1")
            && std::arch::is_x86_feature_detected!("bmi2")
        {
            unsafe { lex_with_avx2(source, edition, invisible, out) };
            return;
        }
    }
    lex_with_baseline(source, edition, invisible, out);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw,bmi1,bmi2")]
unsafe fn hash_neutral_avx512(source: &str, edition: Edition) -> u128 {
    let mut errors = Vec::new();
    let mut sink = HashSink::new(source.as_bytes());
    unsafe { lex_kernel(source, edition, false, &mut sink, &mut errors, Avx512Scanner) };
    sink.hasher.word(errors.len() as u64);
    sink.hasher.finish()
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,bmi1,bmi2")]
unsafe fn hash_neutral_avx2(source: &str, edition: Edition) -> u128 {
    let mut errors = Vec::new();
    let mut sink = HashSink::new(source.as_bytes());
    unsafe { lex_kernel(source, edition, false, &mut sink, &mut errors, Avx2Scanner) };
    sink.hasher.word(errors.len() as u64);
    sink.hasher.finish()
}

pub fn hash_neutral(source: &str, edition: Edition) -> u128 {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("bmi1")
            && std::arch::is_x86_feature_detected!("bmi2")
        {
            return unsafe { hash_neutral_avx512(source, edition) };
        }
        if std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("bmi1")
            && std::arch::is_x86_feature_detected!("bmi2")
        {
            return unsafe { hash_neutral_avx2(source, edition) };
        }
    }
    let mut errors = Vec::new();
    let mut sink = HashSink::new(source.as_bytes());
    unsafe { lex_kernel(source, edition, false, &mut sink, &mut errors, BaselineScanner) };
    sink.hasher.word(errors.len() as u64);
    sink.hasher.finish()
}

#[inline(always)]
fn prefixed(
    lx: &mut Lexer,
    errors: &mut Vec<LexError>,
    start: usize,
    find_byte: impl Fn(&[u8], usize, u8) -> usize,
    find_either: impl Fn(&[u8], usize, u8, u8) -> usize,
) -> T {
    let b = lx.byte(start);
    let next = lx.byte(start + 1);
    match (b, next) {
        (b'b', b'"') => {
            lx.pos = start + 2;
            lx.eat_quoted(b'"', errors, start, find_either);
            lx.eat_suffix();
            return T::ByteStr;
        }
        (b'b', b'\'') => {
            lx.pos = start + 2;
            lx.eat_quoted(b'\'', errors, start, find_either);
            lx.eat_suffix();
            return T::Byte;
        }
        (b'c', b'"') if lx.edition >= Edition::E2021 => {
            lx.pos = start + 2;
            lx.eat_quoted(b'"', errors, start, find_either);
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
            lx.eat_raw(errors, start, find_byte);
            lx.eat_suffix();
            return T::RawStr;
        }
        (b'b', b'r') | (b'c', b'r') if matches!(lx.byte(start + 2), b'"' | b'#') && (b == b'b' || lx.edition >= Edition::E2021) => {
            lx.pos = start + 2;
            lx.eat_raw(errors, start, find_byte);
            lx.eat_suffix();
            return if b == b'b' { T::RawByteStr } else { T::RawCStr };
        }
        _ => {}
    }
    lx.pos = start + 1;
    lx.eat_ident_rest();
    ident_kind(lx.src, start, lx.pos, lx.edition)
}

#[inline(always)]
fn quote(lx: &mut Lexer, errors: &mut Vec<LexError>, start: usize, find_either: impl Fn(&[u8], usize, u8, u8) -> usize) -> T {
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
    lx.eat_quoted(b'\'', errors, start, find_either);
    lx.eat_suffix();
    T::Char
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw,bmi1")]
unsafe fn line_starts_avx512(bytes: &[u8], out: &mut Vec<u32>) {
    use std::arch::x86_64::*;
    let needle = _mm512_set1_epi8(b'\n' as i8);
    let mut at = 0usize;
    let ptr = bytes.as_ptr();
    while at + 64 <= bytes.len() {
        let chunk = unsafe { _mm512_loadu_si512(ptr.add(at) as *const __m512i) };
        let mut mask = _mm512_cmpeq_epi8_mask(chunk, needle);
        while mask != 0 {
            let bit = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            out.push((at + bit + 1) as u32);
        }
        at += 64;
    }
    while at < bytes.len() {
        if bytes[at] == b'\n' {
            out.push((at + 1) as u32);
        }
        at += 1;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,bmi1")]
unsafe fn line_starts_avx2(bytes: &[u8], out: &mut Vec<u32>) {
    use std::arch::x86_64::*;
    let needle = _mm256_set1_epi8(b'\n' as i8);
    let mut at = 0usize;
    let ptr = bytes.as_ptr();
    while at + 32 <= bytes.len() {
        let chunk = unsafe { _mm256_loadu_si256(ptr.add(at) as *const __m256i) };
        let mut mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(chunk, needle)) as u32;
        while mask != 0 {
            let bit = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            out.push((at + bit + 1) as u32);
        }
        at += 32;
    }
    while at < bytes.len() {
        if bytes[at] == b'\n' {
            out.push((at + 1) as u32);
        }
        at += 1;
    }
}

pub fn line_starts(source: &str, out: &mut Vec<u32>) {
    out.clear();
    out.push(0);
    let bytes = source.as_bytes();
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512bw") && std::arch::is_x86_feature_detected!("bmi1") {
            unsafe { line_starts_avx512(bytes, out) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("bmi1") {
            unsafe { line_starts_avx2(bytes, out) };
            return;
        }
    }
    let mut at = 0;
    while at < bytes.len() {
        let nl = find_byte_swar(bytes, at, b'\n');
        if nl >= bytes.len() {
            break;
        }
        out.push((nl + 1) as u32);
        at = nl + 1;
    }
}
