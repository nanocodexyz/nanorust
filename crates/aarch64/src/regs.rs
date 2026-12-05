#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Reg(u8);

const REG_ZR: u8 = 31;
const REG_SP: u8 = 32;
const REG_VECTOR_BASE: u8 = 64;
pub const VECTOR_REGISTER_COUNT: u8 = 32;
pub const GPR_COUNT: u8 = 31;

impl Reg {
    pub const ZR: Reg = Reg(REG_ZR);
    pub const SP: Reg = Reg(REG_SP);
    pub const FP: Reg = Reg(29);
    pub const LR: Reg = Reg(30);

    pub fn x(number: u8) -> Reg {
        assert!(number < GPR_COUNT);
        Reg(number)
    }

    pub fn v(number: u8) -> Reg {
        assert!(number < VECTOR_REGISTER_COUNT);
        Reg(REG_VECTOR_BASE + number)
    }

    pub fn is_gpr(self) -> bool {
        self.0 < GPR_COUNT
    }

    pub fn is_zr(self) -> bool {
        self.0 == REG_ZR
    }

    pub fn is_sp(self) -> bool {
        self.0 == REG_SP
    }

    pub fn is_vector(self) -> bool {
        self.0 >= REG_VECTOR_BASE
    }

    pub fn number(self) -> u8 {
        if self.is_vector() {
            self.0 - REG_VECTOR_BASE
        } else if self.0 >= REG_ZR {
            31
        } else {
            self.0
        }
    }

    pub fn gpr_name(self, size: Size) -> String {
        assert!(!self.is_vector());
        match (self.0, size) {
            (REG_ZR, Size::X) => "xzr".to_string(),
            (REG_ZR, Size::W) => "wzr".to_string(),
            (REG_SP, Size::X) => "sp".to_string(),
            (REG_SP, Size::W) => "wsp".to_string(),
            (number, Size::X) => format!("x{number}"),
            (number, Size::W) => format!("w{number}"),
        }
    }

    pub fn vector_name(self, prefix: char) -> String {
        assert!(self.is_vector());
        format!("{prefix}{}", self.number())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Size {
    W,
    X,
}

impl Size {
    pub fn sf(self) -> u32 {
        match self {
            Size::W => 0,
            Size::X => 1,
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            Size::W => 32,
            Size::X => 64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Fp {
    H,
    S,
    D,
}

impl Fp {
    pub fn ftype(self) -> u32 {
        match self {
            Fp::S => 0,
            Fp::D => 1,
            Fp::H => 3,
        }
    }

    pub fn prefix(self) -> char {
        match self {
            Fp::H => 'h',
            Fp::S => 's',
            Fp::D => 'd',
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cond {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
}

pub const CONDS: [Cond; 15] = [
    Cond::Eq,
    Cond::Ne,
    Cond::Hs,
    Cond::Lo,
    Cond::Mi,
    Cond::Pl,
    Cond::Vs,
    Cond::Vc,
    Cond::Hi,
    Cond::Ls,
    Cond::Ge,
    Cond::Lt,
    Cond::Gt,
    Cond::Le,
    Cond::Al,
];

impl Cond {
    pub fn bits(self) -> u32 {
        self as u32
    }

    pub fn invert(self) -> Cond {
        assert!(self != Cond::Al);
        CONDS[(self as usize) ^ 1]
    }

    pub fn name(self) -> &'static str {
        match self {
            Cond::Eq => "eq",
            Cond::Ne => "ne",
            Cond::Hs => "hs",
            Cond::Lo => "lo",
            Cond::Mi => "mi",
            Cond::Pl => "pl",
            Cond::Vs => "vs",
            Cond::Vc => "vc",
            Cond::Hi => "hi",
            Cond::Ls => "ls",
            Cond::Ge => "ge",
            Cond::Lt => "lt",
            Cond::Gt => "gt",
            Cond::Le => "le",
            Cond::Al => "al",
        }
    }
}
