use std::fmt;

pub const GPR_COUNT: usize = 16;
pub const XMM_COUNT: usize = 16;
pub const ZMM_COUNT: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Gpr {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

pub const GPRS: [Gpr; GPR_COUNT] = [
    Gpr::Rax,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::Rbx,
    Gpr::Rsp,
    Gpr::Rbp,
    Gpr::Rsi,
    Gpr::Rdi,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
];

impl Gpr {
    pub fn number(self) -> u8 {
        self as u8
    }

    pub fn from_number(number: u8) -> Gpr {
        assert!((number as usize) < GPR_COUNT);
        GPRS[number as usize]
    }

    pub fn low(self) -> u8 {
        self.number() & 7
    }

    pub fn high(self) -> u8 {
        self.number() >> 3
    }

    pub fn name(self, width: Width) -> &'static str {
        const NAMES_64: [&str; GPR_COUNT] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
        ];
        const NAMES_32: [&str; GPR_COUNT] = [
            "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
        ];
        const NAMES_16: [&str; GPR_COUNT] = [
            "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
        ];
        const NAMES_8: [&str; GPR_COUNT] = [
            "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
        ];
        let index = self.number() as usize;
        match width {
            Width::W8 => NAMES_8[index],
            Width::W16 => NAMES_16[index],
            Width::W32 => NAMES_32[index],
            Width::W64 => NAMES_64[index],
        }
    }

    pub fn needs_rex_as_byte(self) -> bool {
        matches!(self, Gpr::Rsp | Gpr::Rbp | Gpr::Rsi | Gpr::Rdi)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Xmm(u8);

impl Xmm {
    pub fn new(number: u8) -> Xmm {
        assert!((number as usize) < ZMM_COUNT);
        Xmm(number)
    }

    pub fn number(self) -> u8 {
        self.0
    }
}

impl fmt::Display for Xmm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "xmm{}", self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
}

pub const WIDTHS: [Width; 4] = [Width::W8, Width::W16, Width::W32, Width::W64];

impl Width {
    pub fn bytes(self) -> u32 {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W64 => 8,
        }
    }

    pub fn bits(self) -> u32 {
        self.bytes() * 8
    }

    pub fn pointer_name(self) -> &'static str {
        match self {
            Width::W8 => "byte ptr",
            Width::W16 => "word ptr",
            Width::W32 => "dword ptr",
            Width::W64 => "qword ptr",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Precision {
    F32,
    F64,
}

impl Precision {
    pub fn width(self) -> Width {
        match self {
            Precision::F32 => Width::W32,
            Precision::F64 => Width::W64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cond {
    O,
    No,
    B,
    Ae,
    E,
    Ne,
    Be,
    A,
    S,
    Ns,
    P,
    Np,
    L,
    Ge,
    Le,
    G,
}

pub const CONDS: [Cond; 16] = [
    Cond::O,
    Cond::No,
    Cond::B,
    Cond::Ae,
    Cond::E,
    Cond::Ne,
    Cond::Be,
    Cond::A,
    Cond::S,
    Cond::Ns,
    Cond::P,
    Cond::Np,
    Cond::L,
    Cond::Ge,
    Cond::Le,
    Cond::G,
];

impl Cond {
    pub fn code(self) -> u8 {
        self as u8
    }

    pub fn invert(self) -> Cond {
        CONDS[(self.code() ^ 1) as usize]
    }

    pub fn swap_operands(self) -> Cond {
        match self {
            Cond::B => Cond::A,
            Cond::Ae => Cond::Be,
            Cond::Be => Cond::Ae,
            Cond::A => Cond::B,
            Cond::L => Cond::G,
            Cond::Ge => Cond::Le,
            Cond::Le => Cond::Ge,
            Cond::G => Cond::L,
            other => other,
        }
    }

    pub fn suffix(self) -> &'static str {
        const SUFFIXES: [&str; 16] = [
            "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
        ];
        SUFFIXES[self.code() as usize]
    }
}
