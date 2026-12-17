#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum T {
    Eof,
    Ident,
    RawIdent,
    Lifetime,
    RawLifetime,
    Int,
    Float,
    Char,
    Byte,
    Str,
    ByteStr,
    CStr,
    RawStr,
    RawByteStr,
    RawCStr,
    DocOuterLine,
    DocInnerLine,
    DocOuterBlock,
    DocInnerBlock,
    Semi,
    Comma,
    Dot,
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    OpenBracket,
    CloseBracket,
    At,
    Pound,
    Tilde,
    Question,
    Colon,
    Dollar,
    Eq,
    Bang,
    Lt,
    Gt,
    Minus,
    And,
    Or,
    Plus,
    Star,
    Slash,
    Caret,
    Percent,
    Unknown,
    KwAs,
    KwBreak,
    KwConst,
    KwContinue,
    KwCrate,
    KwElse,
    KwEnum,
    KwExtern,
    KwFalse,
    KwFn,
    KwFor,
    KwIf,
    KwImpl,
    KwIn,
    KwLet,
    KwLoop,
    KwMatch,
    KwMod,
    KwMove,
    KwMut,
    KwPub,
    KwRef,
    KwReturn,
    KwSelfValue,
    KwSelfType,
    KwStatic,
    KwStruct,
    KwSuper,
    KwTrait,
    KwTrue,
    KwType,
    KwUnsafe,
    KwUse,
    KwWhere,
    KwWhile,
    KwAsync,
    KwAwait,
    KwDyn,
    KwAbstract,
    KwBecome,
    KwBox,
    KwDo,
    KwFinal,
    KwMacro,
    KwOverride,
    KwPriv,
    KwTypeof,
    KwUnsized,
    KwVirtual,
    KwYield,
    KwTry,
    KwGen,
    KwUnderscore,
}

pub const KINDS_COUNT: usize = T::KwUnderscore as usize + 1;

impl T {
    pub fn from_u8(byte: u8) -> T {
        assert!((byte as usize) < KINDS_COUNT);
        unsafe { std::mem::transmute::<u8, T>(byte) }
    }

    pub fn is_keyword(self) -> bool {
        self >= T::KwAs
    }

    pub fn is_literal(self) -> bool {
        self >= T::Int && self <= T::RawCStr
    }

    pub fn is_doc(self) -> bool {
        self >= T::DocOuterLine && self <= T::DocInnerBlock
    }

    pub fn is_punct(self) -> bool {
        self >= T::Semi && self <= T::Percent
    }

    pub fn is_open(self) -> bool {
        matches!(self, T::OpenParen | T::OpenBrace | T::OpenBracket)
    }

    pub fn is_close(self) -> bool {
        matches!(self, T::CloseParen | T::CloseBrace | T::CloseBracket)
    }

    pub fn is_ident_like(self) -> bool {
        self == T::Ident || self == T::RawIdent || self.is_keyword()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Edition {
    E2015,
    E2018,
    E2021,
    E2024,
}

impl Edition {
    pub fn parse(text: &str) -> Option<Edition> {
        match text {
            "2015" => Some(Edition::E2015),
            "2018" => Some(Edition::E2018),
            "2021" => Some(Edition::E2021),
            "2024" => Some(Edition::E2024),
            _ => None,
        }
    }
}

pub const KEYWORD_MULTIPLIER: u64 = 0x936f_45b1_a145_8bff;
pub const KEYWORD_SLOTS: usize = 128;
pub const KEYWORD_BYTES_MAX: usize = 8;

const KEYWORDS: [(&[u8], T, Edition); 53] = [
    (b"as", T::KwAs, Edition::E2015),
    (b"break", T::KwBreak, Edition::E2015),
    (b"const", T::KwConst, Edition::E2015),
    (b"continue", T::KwContinue, Edition::E2015),
    (b"crate", T::KwCrate, Edition::E2015),
    (b"else", T::KwElse, Edition::E2015),
    (b"enum", T::KwEnum, Edition::E2015),
    (b"extern", T::KwExtern, Edition::E2015),
    (b"false", T::KwFalse, Edition::E2015),
    (b"fn", T::KwFn, Edition::E2015),
    (b"for", T::KwFor, Edition::E2015),
    (b"if", T::KwIf, Edition::E2015),
    (b"impl", T::KwImpl, Edition::E2015),
    (b"in", T::KwIn, Edition::E2015),
    (b"let", T::KwLet, Edition::E2015),
    (b"loop", T::KwLoop, Edition::E2015),
    (b"match", T::KwMatch, Edition::E2015),
    (b"mod", T::KwMod, Edition::E2015),
    (b"move", T::KwMove, Edition::E2015),
    (b"mut", T::KwMut, Edition::E2015),
    (b"pub", T::KwPub, Edition::E2015),
    (b"ref", T::KwRef, Edition::E2015),
    (b"return", T::KwReturn, Edition::E2015),
    (b"self", T::KwSelfValue, Edition::E2015),
    (b"Self", T::KwSelfType, Edition::E2015),
    (b"static", T::KwStatic, Edition::E2015),
    (b"struct", T::KwStruct, Edition::E2015),
    (b"super", T::KwSuper, Edition::E2015),
    (b"trait", T::KwTrait, Edition::E2015),
    (b"true", T::KwTrue, Edition::E2015),
    (b"type", T::KwType, Edition::E2015),
    (b"unsafe", T::KwUnsafe, Edition::E2015),
    (b"use", T::KwUse, Edition::E2015),
    (b"where", T::KwWhere, Edition::E2015),
    (b"while", T::KwWhile, Edition::E2015),
    (b"abstract", T::KwAbstract, Edition::E2015),
    (b"become", T::KwBecome, Edition::E2015),
    (b"box", T::KwBox, Edition::E2015),
    (b"do", T::KwDo, Edition::E2015),
    (b"final", T::KwFinal, Edition::E2015),
    (b"macro", T::KwMacro, Edition::E2015),
    (b"override", T::KwOverride, Edition::E2015),
    (b"priv", T::KwPriv, Edition::E2015),
    (b"typeof", T::KwTypeof, Edition::E2015),
    (b"unsized", T::KwUnsized, Edition::E2015),
    (b"virtual", T::KwVirtual, Edition::E2015),
    (b"yield", T::KwYield, Edition::E2015),
    (b"_", T::KwUnderscore, Edition::E2015),
    (b"async", T::KwAsync, Edition::E2018),
    (b"await", T::KwAwait, Edition::E2018),
    (b"dyn", T::KwDyn, Edition::E2018),
    (b"try", T::KwTry, Edition::E2018),
    (b"gen", T::KwGen, Edition::E2024),
];

pub const fn pack(text: &[u8]) -> u64 {
    assert!(text.len() <= KEYWORD_BYTES_MAX);
    let mut key = 0u64;
    let mut at = 0;
    while at < text.len() {
        key |= (text[at] as u64) << (8 * at);
        at += 1;
    }
    key
}

const fn slot(key: u64) -> usize {
    (key.wrapping_mul(KEYWORD_MULTIPLIER) >> 57) as usize
}

pub const TOKEN_MULTIPLIER: u64 = 0x33dd_bd46_0821_d8db;
pub const TOKEN_SLOTS: usize = 256;

const FAST_PUNCTS: [(u8, T); 26] = [
    (b';', T::Semi),
    (b',', T::Comma),
    (b'.', T::Dot),
    (b'(', T::OpenParen),
    (b')', T::CloseParen),
    (b'{', T::OpenBrace),
    (b'}', T::CloseBrace),
    (b'[', T::OpenBracket),
    (b']', T::CloseBracket),
    (b'@', T::At),
    (b'#', T::Pound),
    (b'~', T::Tilde),
    (b'?', T::Question),
    (b':', T::Colon),
    (b'$', T::Dollar),
    (b'=', T::Eq),
    (b'!', T::Bang),
    (b'<', T::Lt),
    (b'>', T::Gt),
    (b'-', T::Minus),
    (b'&', T::And),
    (b'|', T::Or),
    (b'+', T::Plus),
    (b'*', T::Star),
    (b'^', T::Caret),
    (b'%', T::Percent),
];

const fn token_slot(key: u64) -> usize {
    (key.wrapping_mul(TOKEN_MULTIPLIER) >> 56) as usize
}

#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct KeywordEntry {
    key: u64,
    kind: u8,
    since: u8,
}

const fn keyword_table() -> [KeywordEntry; KEYWORD_SLOTS] {
    let mut table = [KeywordEntry {
        key: u64::MAX,
        kind: T::Ident as u8,
        since: Edition::E2015 as u8,
    }; KEYWORD_SLOTS];
    let mut at = 0;
    while at < KEYWORDS.len() {
        let (text, kind, edition) = KEYWORDS[at];
        let key = pack(text);
        let index = slot(key);
        assert!(table[index].key == u64::MAX);
        table[index] = KeywordEntry {
            key,
            kind: kind as u8,
            since: edition as u8,
        };
        at += 1;
    }
    table
}

const fn token_table() -> [KeywordEntry; TOKEN_SLOTS] {
    let mut table = [KeywordEntry {
        key: u64::MAX,
        kind: T::Ident as u8,
        since: Edition::E2015 as u8,
    }; TOKEN_SLOTS];
    let mut at = 0;
    while at < KEYWORDS.len() {
        let (text, kind, edition) = KEYWORDS[at];
        let key = pack(text);
        let index = token_slot(key);
        assert!(table[index].key == u64::MAX);
        table[index] = KeywordEntry {
            key,
            kind: kind as u8,
            since: edition as u8,
        };
        at += 1;
    }
    let mut p = 0;
    while p < FAST_PUNCTS.len() {
        let (byte, kind) = FAST_PUNCTS[p];
        let key = byte as u64;
        let index = token_slot(key);
        assert!(table[index].key == u64::MAX);
        table[index] = KeywordEntry {
            key,
            kind: kind as u8,
            since: Edition::E2015 as u8,
        };
        p += 1;
    }
    table
}

static KEYWORD_TABLE: [KeywordEntry; KEYWORD_SLOTS] = keyword_table();
static TOKEN_TABLE: [KeywordEntry; TOKEN_SLOTS] = token_table();

#[inline(always)]
pub fn keyword_packed(key: u64, edition: Edition) -> T {
    let entry = unsafe { *KEYWORD_TABLE.get_unchecked(slot(key)) };
    let hit = (entry.key == key) & ((edition as u8) >= entry.since);
    let byte = if hit { entry.kind } else { T::Ident as u8 };
    unsafe { std::mem::transmute::<u8, T>(byte) }
}

#[inline(always)]
pub fn token_packed(key: u64, edition: Edition) -> T {
    let entry = unsafe { *TOKEN_TABLE.get_unchecked(token_slot(key)) };
    let hit = (entry.key == key) & ((edition as u8) >= entry.since);
    let byte = if hit { entry.kind } else { T::Ident as u8 };
    unsafe { std::mem::transmute::<u8, T>(byte) }
}
