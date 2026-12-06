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

pub fn keyword(text: &[u8], edition: Edition) -> T {
    match text {
        b"as" => T::KwAs,
        b"break" => T::KwBreak,
        b"const" => T::KwConst,
        b"continue" => T::KwContinue,
        b"crate" => T::KwCrate,
        b"else" => T::KwElse,
        b"enum" => T::KwEnum,
        b"extern" => T::KwExtern,
        b"false" => T::KwFalse,
        b"fn" => T::KwFn,
        b"for" => T::KwFor,
        b"if" => T::KwIf,
        b"impl" => T::KwImpl,
        b"in" => T::KwIn,
        b"let" => T::KwLet,
        b"loop" => T::KwLoop,
        b"match" => T::KwMatch,
        b"mod" => T::KwMod,
        b"move" => T::KwMove,
        b"mut" => T::KwMut,
        b"pub" => T::KwPub,
        b"ref" => T::KwRef,
        b"return" => T::KwReturn,
        b"self" => T::KwSelfValue,
        b"Self" => T::KwSelfType,
        b"static" => T::KwStatic,
        b"struct" => T::KwStruct,
        b"super" => T::KwSuper,
        b"trait" => T::KwTrait,
        b"true" => T::KwTrue,
        b"type" => T::KwType,
        b"unsafe" => T::KwUnsafe,
        b"use" => T::KwUse,
        b"where" => T::KwWhere,
        b"while" => T::KwWhile,
        b"abstract" => T::KwAbstract,
        b"become" => T::KwBecome,
        b"box" => T::KwBox,
        b"do" => T::KwDo,
        b"final" => T::KwFinal,
        b"macro" => T::KwMacro,
        b"override" => T::KwOverride,
        b"priv" => T::KwPriv,
        b"typeof" => T::KwTypeof,
        b"unsized" => T::KwUnsized,
        b"virtual" => T::KwVirtual,
        b"yield" => T::KwYield,
        b"_" => T::KwUnderscore,
        b"async" if edition >= Edition::E2018 => T::KwAsync,
        b"await" if edition >= Edition::E2018 => T::KwAwait,
        b"dyn" if edition >= Edition::E2018 => T::KwDyn,
        b"try" if edition >= Edition::E2018 => T::KwTry,
        b"gen" if edition >= Edition::E2024 => T::KwGen,
        _ => T::Ident,
    }
}
