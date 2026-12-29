use crate::encode::EncodeError;
use crate::regs::Reg;
use crate::sample::Rng;

type Encoded = Result<u32, EncodeError>;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Elem {
    B,
    H,
    S,
    D,
}

impl Elem {
    pub fn size(self) -> u32 {
        self as u32
    }

    pub fn bits(self) -> u32 {
        8 << self.size()
    }

    pub fn lanes(self) -> u32 {
        128 / self.bits()
    }

    pub fn name(self) -> char {
        match self {
            Elem::B => 'b',
            Elem::H => 'h',
            Elem::S => 's',
            Elem::D => 'd',
        }
    }

    fn imm5(self, index: u8) -> Encoded {
        if u32::from(index) >= self.lanes() {
            return Err(EncodeError::ImmediateOutOfRange {
                what: "lane index",
                value: i64::from(index),
            });
        }
        let low = 1u32 << self.size();
        Ok((u32::from(index) << (self.size() + 1)) | low)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Arr {
    pub elem: Elem,
    pub q: bool,
}

pub const ARRANGEMENTS: [Arr; 7] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4, Arr::D2];

impl Arr {
    pub const B16: Arr = Arr { elem: Elem::B, q: true };
    pub const H8: Arr = Arr { elem: Elem::H, q: true };
    pub const S4: Arr = Arr { elem: Elem::S, q: true };
    pub const D2: Arr = Arr { elem: Elem::D, q: true };
    pub const B8: Arr = Arr { elem: Elem::B, q: false };
    pub const H4: Arr = Arr { elem: Elem::H, q: false };
    pub const S2: Arr = Arr { elem: Elem::S, q: false };

    pub fn full(elem: Elem) -> Arr {
        Arr { elem, q: true }
    }

    fn q(self) -> u32 {
        let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64NeonQBit);
        u32::from(self.q && !planted) << 30
    }

    fn count(self) -> u32 {
        if self.q { self.elem.lanes() } else { self.elem.lanes() / 2 }
    }

    pub fn name(self) -> String {
        format!("{}{}", self.count(), self.elem.name())
    }

    fn wide(self) -> Arr {
        let elem = match self.elem {
            Elem::B => Elem::H,
            Elem::H => Elem::S,
            _ => Elem::D,
        };
        Arr { elem, q: true }
    }

    fn check(self, ok: bool, what: &'static str) -> Result<(), EncodeError> {
        if ok { Ok(()) } else { Err(EncodeError::BadOperands { what }) }
    }

    fn not_1d(self) -> Result<(), EncodeError> {
        self.check(self.q || self.elem != Elem::D, "a 1d arrangement")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op3 {
    Add,
    Sub,
    Mul,
    Smax,
    Smin,
    Umax,
    Umin,
    Cmeq,
    Cmgt,
    Cmge,
    Cmhi,
    Cmhs,
    Urhadd,
    Sqadd,
    Uqadd,
    Sqsub,
    Uqsub,
    Sshl,
    Ushl,
    Addp,
    And,
    Bic,
    Orr,
    Orn,
    Eor,
    Bsl,
    Bit,
    Bif,
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
    Fmax,
    Fmin,
    Fmaxnm,
    Fminnm,
    Fmaxp,
    Fminp,
    Fmaxnmp,
    Fminnmp,
    Fcmeq,
    Fcmge,
    Fcmgt,
    Uzp1,
    Trn1,
    Zip1,
    Uzp2,
    Trn2,
    Zip2,
    Smull,
    Umull,
    Tbl,
    Umaxp,
    Smaxp,
    Uminp,
    Sminp,
    Uabd,
    Sabd,
    Uhadd,
    Shadd,
    Sqdmulh,
    Faddp,
    Fabd,
    Fmulx,
    Frecps,
    Frsqrts,
    Facge,
    Facgt,
    FmulxScalar,
    FrecpsScalar,
    FrsqrtsScalar,
    Sqshl,
    Uqshl,
    Srshl,
    Urshl,
    Sqrshl,
    Uqrshl,
    Shsub,
    Uhsub,
    Sqdmull,
    Raddhn,
    Rsubhn,
}

pub const OPS3: [Op3; 82] = [
    Op3::Add,
    Op3::Sub,
    Op3::Mul,
    Op3::Smax,
    Op3::Smin,
    Op3::Umax,
    Op3::Umin,
    Op3::Cmeq,
    Op3::Cmgt,
    Op3::Cmge,
    Op3::Cmhi,
    Op3::Cmhs,
    Op3::Urhadd,
    Op3::Sqadd,
    Op3::Uqadd,
    Op3::Sqsub,
    Op3::Uqsub,
    Op3::Sshl,
    Op3::Ushl,
    Op3::Addp,
    Op3::And,
    Op3::Bic,
    Op3::Orr,
    Op3::Orn,
    Op3::Eor,
    Op3::Bsl,
    Op3::Bit,
    Op3::Bif,
    Op3::Fadd,
    Op3::Fsub,
    Op3::Fmul,
    Op3::Fdiv,
    Op3::Fmax,
    Op3::Fmin,
    Op3::Fmaxnm,
    Op3::Fminnm,
    Op3::Fmaxp,
    Op3::Fminp,
    Op3::Fmaxnmp,
    Op3::Fminnmp,
    Op3::Fcmeq,
    Op3::Fcmge,
    Op3::Fcmgt,
    Op3::Uzp1,
    Op3::Trn1,
    Op3::Zip1,
    Op3::Uzp2,
    Op3::Trn2,
    Op3::Zip2,
    Op3::Smull,
    Op3::Umull,
    Op3::Tbl,
    Op3::Umaxp,
    Op3::Smaxp,
    Op3::Uminp,
    Op3::Sminp,
    Op3::Uabd,
    Op3::Sabd,
    Op3::Uhadd,
    Op3::Shadd,
    Op3::Sqdmulh,
    Op3::Faddp,
    Op3::Fabd,
    Op3::Fmulx,
    Op3::Frecps,
    Op3::Frsqrts,
    Op3::Facge,
    Op3::Facgt,
    Op3::FmulxScalar,
    Op3::FrecpsScalar,
    Op3::FrsqrtsScalar,
    Op3::Sqshl,
    Op3::Uqshl,
    Op3::Srshl,
    Op3::Urshl,
    Op3::Sqrshl,
    Op3::Uqrshl,
    Op3::Shsub,
    Op3::Uhsub,
    Op3::Sqdmull,
    Op3::Raddhn,
    Op3::Rsubhn,
];

enum Class3 {
    Same { u: u32, opcode: u32 },
    Logic { u: u32, size: u32 },
    Float { u: u32, high: u32, opcode: u32 },
    ScalarFloat { high: u32, opcode: u32 },
    Permute { opcode: u32 },
    Long { u: u32, opcode: u32 },
    Narrow { opcode: u32 },
    Table,
}

impl Op3 {
    pub fn name(self) -> &'static str {
        match self {
            Op3::Add => "add",
            Op3::Sub => "sub",
            Op3::Mul => "mul",
            Op3::Smax => "smax",
            Op3::Smin => "smin",
            Op3::Umax => "umax",
            Op3::Umin => "umin",
            Op3::Cmeq => "cmeq",
            Op3::Cmgt => "cmgt",
            Op3::Cmge => "cmge",
            Op3::Cmhi => "cmhi",
            Op3::Cmhs => "cmhs",
            Op3::Urhadd => "urhadd",
            Op3::Sqadd => "sqadd",
            Op3::Uqadd => "uqadd",
            Op3::Sqsub => "sqsub",
            Op3::Uqsub => "uqsub",
            Op3::Sshl => "sshl",
            Op3::Ushl => "ushl",
            Op3::Addp => "addp",
            Op3::And => "and",
            Op3::Bic => "bic",
            Op3::Orr => "orr",
            Op3::Orn => "orn",
            Op3::Eor => "eor",
            Op3::Bsl => "bsl",
            Op3::Bit => "bit",
            Op3::Bif => "bif",
            Op3::Fadd => "fadd",
            Op3::Fsub => "fsub",
            Op3::Fmul => "fmul",
            Op3::Fdiv => "fdiv",
            Op3::Fmax => "fmax",
            Op3::Fmin => "fmin",
            Op3::Fmaxnm => "fmaxnm",
            Op3::Fminnm => "fminnm",
            Op3::Fmaxp => "fmaxp",
            Op3::Fminp => "fminp",
            Op3::Fmaxnmp => "fmaxnmp",
            Op3::Fminnmp => "fminnmp",
            Op3::Fcmeq => "fcmeq",
            Op3::Fcmge => "fcmge",
            Op3::Fcmgt => "fcmgt",
            Op3::Uzp1 => "uzp1",
            Op3::Trn1 => "trn1",
            Op3::Zip1 => "zip1",
            Op3::Uzp2 => "uzp2",
            Op3::Trn2 => "trn2",
            Op3::Zip2 => "zip2",
            Op3::Smull => "smull",
            Op3::Umull => "umull",
            Op3::Tbl => "tbl",
            Op3::Umaxp => "umaxp",
            Op3::Smaxp => "smaxp",
            Op3::Uminp => "uminp",
            Op3::Sminp => "sminp",
            Op3::Uabd => "uabd",
            Op3::Sabd => "sabd",
            Op3::Uhadd => "uhadd",
            Op3::Shadd => "shadd",
            Op3::Sqdmulh => "sqdmulh",
            Op3::Faddp => "faddp",
            Op3::Fabd => "fabd",
            Op3::Fmulx | Op3::FmulxScalar => "fmulx",
            Op3::Frecps | Op3::FrecpsScalar => "frecps",
            Op3::Frsqrts | Op3::FrsqrtsScalar => "frsqrts",
            Op3::Facge => "facge",
            Op3::Facgt => "facgt",
            Op3::Sqshl => "sqshl",
            Op3::Uqshl => "uqshl",
            Op3::Srshl => "srshl",
            Op3::Urshl => "urshl",
            Op3::Sqrshl => "sqrshl",
            Op3::Uqrshl => "uqrshl",
            Op3::Shsub => "shsub",
            Op3::Uhsub => "uhsub",
            Op3::Sqdmull => "sqdmull",
            Op3::Raddhn => "raddhn",
            Op3::Rsubhn => "rsubhn",
        }
    }

    fn class(self) -> Class3 {
        let same = |u, opcode| Class3::Same { u, opcode };
        let logic = |u, size| Class3::Logic { u, size };
        let float = |u, high, opcode| Class3::Float { u, high, opcode };
        match self {
            Op3::Add => same(0, 0b10000),
            Op3::Sub => same(1, 0b10000),
            Op3::Mul => same(0, 0b10011),
            Op3::Smax => same(0, 0b01100),
            Op3::Smin => same(0, 0b01101),
            Op3::Umax => same(1, 0b01100),
            Op3::Umin => same(1, 0b01101),
            Op3::Cmeq => same(1, 0b10001),
            Op3::Cmgt => same(0, 0b00110),
            Op3::Cmge => same(0, 0b00111),
            Op3::Cmhi => same(1, 0b00110),
            Op3::Cmhs => same(1, 0b00111),
            Op3::Urhadd => same(1, 0b00010),
            Op3::Sqadd => same(0, 0b00001),
            Op3::Uqadd => same(1, 0b00001),
            Op3::Sqsub => same(0, 0b00101),
            Op3::Uqsub => same(1, 0b00101),
            Op3::Sshl => same(0, 0b01000),
            Op3::Ushl => same(1, 0b01000),
            Op3::Addp => same(0, 0b10111),
            Op3::And => logic(0, 0),
            Op3::Bic => logic(0, 1),
            Op3::Orr => logic(0, 2),
            Op3::Orn => logic(0, 3),
            Op3::Eor => logic(1, 0),
            Op3::Bsl => logic(1, 1),
            Op3::Bit => logic(1, 2),
            Op3::Bif => logic(1, 3),
            Op3::Fadd => float(0, 0, 0b11010),
            Op3::Fsub => float(0, 1, 0b11010),
            Op3::Fmul => float(1, 0, 0b11011),
            Op3::Fdiv => float(1, 0, 0b11111),
            Op3::Fmax => float(0, 0, 0b11110),
            Op3::Fmin => float(0, 1, 0b11110),
            Op3::Fmaxnm => float(0, 0, 0b11000),
            Op3::Fminnm => float(0, 1, 0b11000),
            Op3::Fmaxp => float(1, 0, 0b11110),
            Op3::Fminp => float(1, 1, 0b11110),
            Op3::Fmaxnmp => float(1, 0, 0b11000),
            Op3::Fminnmp => float(1, 1, 0b11000),
            Op3::Fcmeq => float(0, 0, 0b11100),
            Op3::Fcmge => float(1, 0, 0b11100),
            Op3::Fcmgt => float(1, 1, 0b11100),
            Op3::Uzp1 => Class3::Permute { opcode: 0b001 },
            Op3::Trn1 => Class3::Permute { opcode: 0b010 },
            Op3::Zip1 => Class3::Permute { opcode: 0b011 },
            Op3::Uzp2 => Class3::Permute { opcode: 0b101 },
            Op3::Trn2 => Class3::Permute { opcode: 0b110 },
            Op3::Zip2 => Class3::Permute { opcode: 0b111 },
            Op3::Smull => Class3::Long { u: 0, opcode: 0b1100 },
            Op3::Umull => Class3::Long { u: 1, opcode: 0b1100 },
            Op3::Sqdmull => Class3::Long { u: 0, opcode: 0b1101 },
            Op3::Raddhn => Class3::Narrow { opcode: 0b0100 },
            Op3::Rsubhn => Class3::Narrow { opcode: 0b0110 },
            Op3::Tbl => Class3::Table,
            Op3::Umaxp => same(1, 0b10100),
            Op3::Smaxp => same(0, 0b10100),
            Op3::Uminp => same(1, 0b10101),
            Op3::Sminp => same(0, 0b10101),
            Op3::Uabd => same(1, 0b01110),
            Op3::Sabd => same(0, 0b01110),
            Op3::Uhadd => same(1, 0b00000),
            Op3::Shadd => same(0, 0b00000),
            Op3::Sqdmulh => same(0, 0b10110),
            Op3::Faddp => float(1, 0, 0b11010),
            Op3::Fabd => float(1, 1, 0b11010),
            Op3::Fmulx => float(0, 0, 0b11011),
            Op3::Frecps => float(0, 0, 0b11111),
            Op3::Frsqrts => float(0, 1, 0b11111),
            Op3::Facge => float(1, 0, 0b11101),
            Op3::Facgt => float(1, 1, 0b11101),
            Op3::FmulxScalar => Class3::ScalarFloat { high: 0, opcode: 0b11011 },
            Op3::FrecpsScalar => Class3::ScalarFloat { high: 0, opcode: 0b11111 },
            Op3::FrsqrtsScalar => Class3::ScalarFloat { high: 1, opcode: 0b11111 },
            Op3::Sqshl => same(0, 0b01001),
            Op3::Uqshl => same(1, 0b01001),
            Op3::Srshl => same(0, 0b01010),
            Op3::Urshl => same(1, 0b01010),
            Op3::Sqrshl => same(0, 0b01011),
            Op3::Uqrshl => same(1, 0b01011),
            Op3::Shsub => same(0, 0b00100),
            Op3::Uhsub => same(1, 0b00100),
        }
    }

    pub fn arrangements(self) -> &'static [Arr] {
        const NO_D: [Arr; 6] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4];
        const HS_ONLY: [Arr; 4] = [Arr::H4, Arr::H8, Arr::S2, Arr::S4];
        const BYTES: [Arr; 2] = [Arr::B8, Arr::B16];
        const FLOATS: [Arr; 3] = [Arr::S2, Arr::S4, Arr::D2];
        const SCALAR_FLOATS: [Arr; 2] = [Arr::S2, Arr::D2];
        match self.class() {
            Class3::Same { .. } => match self {
                Op3::Mul
                | Op3::Smax
                | Op3::Smin
                | Op3::Umax
                | Op3::Umin
                | Op3::Urhadd
                | Op3::Umaxp
                | Op3::Smaxp
                | Op3::Uminp
                | Op3::Sminp
                | Op3::Uabd
                | Op3::Sabd
                | Op3::Uhadd
                | Op3::Shadd
                | Op3::Shsub
                | Op3::Uhsub => &NO_D,
                Op3::Sqdmulh => &HS_ONLY,
                _ => &ARRANGEMENTS,
            },
            Class3::Logic { .. } | Class3::Table => &BYTES,
            Class3::Float { .. } => &FLOATS,
            Class3::ScalarFloat { .. } => &SCALAR_FLOATS,
            Class3::Permute { .. } => &ARRANGEMENTS,
            Class3::Long { .. } => match self {
                Op3::Sqdmull => &HS_ONLY,
                _ => &NO_D,
            },
            Class3::Narrow { .. } => &NO_D,
        }
    }

    pub fn encode(self, arr: Arr, rd: Reg, rn: Reg, rm: Reg) -> Encoded {
        arr.check(self.arrangements().contains(&arr), "arrangement for this vector operation")?;
        let regs = (vr(rm, "second source")? << 16) | (vr(rn, "first source")? << 5) | vr(rd, "destination")?;
        let size = arr.elem.size() << 22;
        Ok(regs
            | match self.class() {
                Class3::Same { u, opcode } => arr.q() | 0x0e20_0400 | (u << 29) | size | (opcode << 11),
                Class3::Logic { u, size } => arr.q() | 0x0e20_1c00 | (u << 29) | (size << 22),
                Class3::Float { u, high, opcode } => {
                    let sz = u32::from(arr.elem == Elem::D);
                    arr.q() | 0x0e20_0400 | (u << 29) | (high << 23) | (sz << 22) | (opcode << 11)
                }
                Class3::ScalarFloat { high, opcode } => {
                    let sz = u32::from(arr.elem == Elem::D);
                    0x5e20_0400 | (high << 23) | (sz << 22) | (opcode << 11)
                }
                Class3::Permute { opcode } => arr.q() | 0x0e00_0800 | size | (opcode << 12),
                Class3::Long { u, opcode } => arr.q() | 0x0e20_0000 | (u << 29) | size | (opcode << 12),
                Class3::Narrow { opcode } => arr.q() | 0x2e20_0000 | size | (opcode << 12),
                Class3::Table => arr.q() | 0x0e00_0000,
            })
    }

    pub fn text(self, arr: Arr, rd: Reg, rn: Reg, rm: Reg) -> String {
        let (d, n, m) = (rd.vector_name('v'), rn.vector_name('v'), rm.vector_name('v'));
        let a = arr.name();
        match self.class() {
            Class3::Long { .. } => {
                let suffix = if arr.q { "2" } else { "" };
                format!("{}{suffix} {d}.{}, {n}.{a}, {m}.{a}", self.name(), arr.wide().name())
            }
            Class3::Narrow { .. } => {
                let suffix = if arr.q { "2" } else { "" };
                let w = arr.wide().name();
                format!("{}{suffix} {d}.{a}, {n}.{w}, {m}.{w}", self.name())
            }
            Class3::ScalarFloat { .. } => {
                let p = if arr.elem == Elem::D { 'd' } else { 's' };
                format!(
                    "{} {}, {}, {}",
                    self.name(),
                    rd.vector_name(p),
                    rn.vector_name(p),
                    rm.vector_name(p)
                )
            }
            Class3::Table => format!("tbl {d}.{a}, {{ {n}.16b }}, {m}.{a}"),
            _ => format!("{} {d}.{a}, {n}.{a}, {m}.{a}", self.name()),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op2 {
    Not,
    Neg,
    CmltZero,
    Xtn,
    Sqxtn,
    Sqxtun,
    Addv,
    AddpScalar,
    Umaxv,
    Smaxv,
    Uminv,
    Sminv,
    Uaddlv,
    Saddlv,
    Rbit,
    Clz,
    Uqxtn,
    Fsqrt,
    Uaddlp,
    Saddlp,
    Fmaxnmv,
    Fminnmv,
    Fmaxv,
    Fminv,
    Frintn,
    Fcvtns,
    Fcvtnu,
    Fcvtps,
    Fcvtpu,
    Fcvtms,
    Fcvtmu,
    Fcvtzs,
    Fcvtzu,
    Fcvtas,
    Fcvtau,
    Frecpe,
    Frsqrte,
    FrecpeScalar,
    FrsqrteScalar,
    Ushll0,
    Sshll0,
    FaddpScalar,
    Frinti,
    Sqabs,
    Sqneg,
    Cls,
    Fcvtxn,
}

pub const OPS2: [Op2; 47] = [
    Op2::Not,
    Op2::Neg,
    Op2::CmltZero,
    Op2::Xtn,
    Op2::Sqxtn,
    Op2::Sqxtun,
    Op2::Addv,
    Op2::AddpScalar,
    Op2::Umaxv,
    Op2::Smaxv,
    Op2::Uminv,
    Op2::Sminv,
    Op2::Uaddlv,
    Op2::Saddlv,
    Op2::Rbit,
    Op2::Clz,
    Op2::Uqxtn,
    Op2::Fsqrt,
    Op2::Uaddlp,
    Op2::Saddlp,
    Op2::Fmaxnmv,
    Op2::Fminnmv,
    Op2::Fmaxv,
    Op2::Fminv,
    Op2::Frintn,
    Op2::Fcvtns,
    Op2::Fcvtnu,
    Op2::Fcvtps,
    Op2::Fcvtpu,
    Op2::Fcvtms,
    Op2::Fcvtmu,
    Op2::Fcvtzs,
    Op2::Fcvtzu,
    Op2::Fcvtas,
    Op2::Fcvtau,
    Op2::Frecpe,
    Op2::Frsqrte,
    Op2::FrecpeScalar,
    Op2::FrsqrteScalar,
    Op2::Ushll0,
    Op2::Sshll0,
    Op2::FaddpScalar,
    Op2::Frinti,
    Op2::Sqabs,
    Op2::Sqneg,
    Op2::Cls,
    Op2::Fcvtxn,
];

impl Op2 {
    pub fn arrangements(self) -> &'static [Arr] {
        const NARROW: [Arr; 6] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4];
        const ACROSS: [Arr; 5] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S4];
        const ACROSS_NO_B8: [Arr; 4] = [Arr::B16, Arr::H4, Arr::H8, Arr::S4];
        const BYTES: [Arr; 2] = [Arr::B8, Arr::B16];
        const PAIR: [Arr; 1] = [Arr::D2];
        const NO_D: [Arr; 6] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4];
        const FLOATS: [Arr; 3] = [Arr::S2, Arr::S4, Arr::D2];
        const SCALAR_FLOATS: [Arr; 2] = [Arr::S2, Arr::D2];
        const F32X4: [Arr; 1] = [Arr::S4];
        const WIDEN: [Arr; 3] = [Arr::B8, Arr::H4, Arr::S2];
        const F32X2: [Arr; 1] = [Arr::S2];
        match self {
            Op2::Not | Op2::Rbit => &BYTES,
            Op2::Neg | Op2::CmltZero | Op2::Sqabs | Op2::Sqneg => &ARRANGEMENTS,
            Op2::Xtn | Op2::Sqxtn | Op2::Sqxtun | Op2::Uqxtn => &NARROW,
            Op2::Addv => &ACROSS,
            Op2::AddpScalar => &PAIR,
            Op2::Umaxv | Op2::Smaxv | Op2::Uminv | Op2::Sminv => &ACROSS_NO_B8,
            Op2::Uaddlv | Op2::Saddlv => &ACROSS,
            Op2::Clz | Op2::Cls | Op2::Uaddlp | Op2::Saddlp => &NO_D,
            Op2::Fcvtxn => &F32X2,
            Op2::Fsqrt
            | Op2::Frintn
            | Op2::Frinti
            | Op2::Fcvtns
            | Op2::Fcvtnu
            | Op2::Fcvtps
            | Op2::Fcvtpu
            | Op2::Fcvtms
            | Op2::Fcvtmu
            | Op2::Fcvtzs
            | Op2::Fcvtzu
            | Op2::Fcvtas
            | Op2::Fcvtau
            | Op2::Frecpe
            | Op2::Frsqrte => &FLOATS,
            Op2::FrecpeScalar | Op2::FrsqrteScalar | Op2::FaddpScalar => &SCALAR_FLOATS,
            Op2::Ushll0 | Op2::Sshll0 => &WIDEN,
            Op2::Fmaxnmv | Op2::Fminnmv | Op2::Fmaxv | Op2::Fminv => &F32X4,
        }
    }

    pub fn encode(self, arr: Arr, rd: Reg, rn: Reg) -> Encoded {
        arr.check(self.arrangements().contains(&arr), "arrangement for this vector operation")?;
        let regs = (vr(rn, "source")? << 5) | vr(rd, "destination")?;
        let size = arr.elem.size() << 22;
        let misc = |u: u32, opcode: u32| 0x0e20_0800 | (u << 29) | (opcode << 12);
        Ok(regs
            | match self {
                Op2::Not => arr.q() | misc(1, 0b00101),
                Op2::Neg => arr.q() | size | misc(1, 0b01011),
                Op2::CmltZero => arr.q() | size | misc(0, 0b01010),
                Op2::Xtn => arr.q() | size | misc(0, 0b10010),
                Op2::Sqxtn => arr.q() | size | misc(0, 0b10100),
                Op2::Sqxtun => arr.q() | size | misc(1, 0b10010),
                Op2::Uqxtn => arr.q() | size | misc(1, 0b10100),
                Op2::Addv => arr.q() | size | 0x0e31_b800,
                Op2::AddpScalar => 0x5ef1_b800,
                Op2::Umaxv => arr.q() | size | 0x2e30_a800,
                Op2::Smaxv => arr.q() | size | 0x0e30_a800,
                Op2::Uminv => arr.q() | size | 0x2e31_a800,
                Op2::Sminv => arr.q() | size | 0x0e31_a800,
                Op2::Uaddlv => arr.q() | size | 0x2e30_3800,
                Op2::Saddlv => arr.q() | size | 0x0e30_3800,
                Op2::Rbit => arr.q() | misc(1, 0b00101) | (1 << 22),
                Op2::Clz => arr.q() | size | misc(1, 0b00100),
                Op2::Fsqrt => {
                    let sz = u32::from(arr.elem == Elem::D);
                    arr.q() | (1 << 29) | (sz << 22) | 0x0ea1_f800
                }
                Op2::Uaddlp => arr.q() | size | 0x2e20_2800,
                Op2::Saddlp => arr.q() | size | 0x0e20_2800,
                Op2::Fmaxnmv => 0x6e30_c800,
                Op2::Fminnmv => 0x6eb0_c800,
                Op2::Fmaxv => 0x6e30_f800,
                Op2::Fminv => 0x6eb0_f800,
                Op2::Frintn => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0e21_8800,
                Op2::Fcvtns => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0e21_a800,
                Op2::Fcvtnu => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2e21_a800,
                Op2::Fcvtps => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0ea1_a800,
                Op2::Fcvtpu => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2ea1_a800,
                Op2::Fcvtms => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0e21_b800,
                Op2::Fcvtmu => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2e21_b800,
                Op2::Fcvtzs => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0ea1_b800,
                Op2::Fcvtzu => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2ea1_b800,
                Op2::Fcvtas => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0e21_c800,
                Op2::Fcvtau => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2e21_c800,
                Op2::Frecpe => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x0ea1_d800,
                Op2::Frsqrte => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2ea1_d800,
                Op2::FrecpeScalar => (u32::from(arr.elem == Elem::D) << 22) | 0x5ea1_d800,
                Op2::FrsqrteScalar => (u32::from(arr.elem == Elem::D) << 22) | 0x7ea1_d800,
                Op2::Ushll0 => {
                    let immh = match arr.elem {
                        Elem::B => 1u32,
                        Elem::H => 2u32,
                        _ => 4u32,
                    };
                    0x2f00_a400 | (immh << 19)
                }
                Op2::Sshll0 => {
                    let immh = match arr.elem {
                        Elem::B => 1u32,
                        Elem::H => 2u32,
                        _ => 4u32,
                    };
                    0x0f00_a400 | (immh << 19)
                }
                Op2::FaddpScalar => (u32::from(arr.elem == Elem::D) << 22) | 0x7e30_d800,
                Op2::Frinti => arr.q() | (u32::from(arr.elem == Elem::D) << 22) | 0x2ea1_9800,
                Op2::Sqabs => arr.q() | size | misc(0, 0b00111),
                Op2::Sqneg => arr.q() | size | misc(1, 0b00111),
                Op2::Cls => arr.q() | size | misc(0, 0b00100),
                Op2::Fcvtxn => 0x2e61_6800,
            })
    }

    pub fn text(self, arr: Arr, rd: Reg, rn: Reg) -> String {
        let (d, n) = (rd.vector_name('v'), rn.vector_name('v'));
        let a = arr.name();
        let narrow = |name: &str| {
            let suffix = if arr.q { "2" } else { "" };
            format!("{name}{suffix} {d}.{a}, {n}.{}", arr.wide().name())
        };
        match self {
            Op2::Not => format!("mvn {d}.{a}, {n}.{a}"),
            Op2::Neg => format!("neg {d}.{a}, {n}.{a}"),
            Op2::CmltZero => format!("cmlt {d}.{a}, {n}.{a}, #0"),
            Op2::Xtn => narrow("xtn"),
            Op2::Sqxtn => narrow("sqxtn"),
            Op2::Sqxtun => narrow("sqxtun"),
            Op2::Uqxtn => narrow("uqxtn"),
            Op2::Addv => format!("addv {}, {n}.{a}", rd.vector_name(arr.elem.name())),
            Op2::AddpScalar => format!("addp {}, {n}.2d", rd.vector_name('d')),
            Op2::Umaxv => format!("umaxv {}, {n}.{a}", rd.vector_name(arr.elem.name())),
            Op2::Smaxv => format!("smaxv {}, {n}.{a}", rd.vector_name(arr.elem.name())),
            Op2::Uminv => format!("uminv {}, {n}.{a}", rd.vector_name(arr.elem.name())),
            Op2::Sminv => format!("sminv {}, {n}.{a}", rd.vector_name(arr.elem.name())),
            Op2::Uaddlv => {
                let dest_elem = match arr.elem {
                    Elem::B => Elem::H,
                    Elem::H => Elem::S,
                    _ => Elem::D,
                };
                format!("uaddlv {}, {n}.{a}", rd.vector_name(dest_elem.name()))
            }
            Op2::Saddlv => {
                let dest_elem = match arr.elem {
                    Elem::B => Elem::H,
                    Elem::H => Elem::S,
                    _ => Elem::D,
                };
                format!("saddlv {}, {n}.{a}", rd.vector_name(dest_elem.name()))
            }
            Op2::Rbit => format!("rbit {d}.{a}, {n}.{a}"),
            Op2::Clz => format!("clz {d}.{a}, {n}.{a}"),
            Op2::Fsqrt => format!("fsqrt {d}.{a}, {n}.{a}"),
            Op2::Uaddlp => {
                let dst = Arr {
                    elem: arr.wide().elem,
                    q: arr.q,
                };
                format!("uaddlp {d}.{}, {n}.{a}", dst.name())
            }
            Op2::Saddlp => {
                let dst = Arr {
                    elem: arr.wide().elem,
                    q: arr.q,
                };
                format!("saddlp {d}.{}, {n}.{a}", dst.name())
            }
            Op2::Fmaxnmv => format!("fmaxnmv {}, {n}.4s", rd.vector_name('s')),
            Op2::Fminnmv => format!("fminnmv {}, {n}.4s", rd.vector_name('s')),
            Op2::Fmaxv => format!("fmaxv {}, {n}.4s", rd.vector_name('s')),
            Op2::Fminv => format!("fminv {}, {n}.4s", rd.vector_name('s')),
            Op2::Frintn => format!("frintn {d}.{a}, {n}.{a}"),
            Op2::Fcvtns => format!("fcvtns {d}.{a}, {n}.{a}"),
            Op2::Fcvtnu => format!("fcvtnu {d}.{a}, {n}.{a}"),
            Op2::Fcvtps => format!("fcvtps {d}.{a}, {n}.{a}"),
            Op2::Fcvtpu => format!("fcvtpu {d}.{a}, {n}.{a}"),
            Op2::Fcvtms => format!("fcvtms {d}.{a}, {n}.{a}"),
            Op2::Fcvtmu => format!("fcvtmu {d}.{a}, {n}.{a}"),
            Op2::Fcvtzs => format!("fcvtzs {d}.{a}, {n}.{a}"),
            Op2::Fcvtzu => format!("fcvtzu {d}.{a}, {n}.{a}"),
            Op2::Fcvtas => format!("fcvtas {d}.{a}, {n}.{a}"),
            Op2::Fcvtau => format!("fcvtau {d}.{a}, {n}.{a}"),
            Op2::Frecpe => format!("frecpe {d}.{a}, {n}.{a}"),
            Op2::Frsqrte => format!("frsqrte {d}.{a}, {n}.{a}"),
            Op2::FrecpeScalar => {
                let p = if arr.elem == Elem::D { 'd' } else { 's' };
                format!("frecpe {}, {}", rd.vector_name(p), rn.vector_name(p))
            }
            Op2::FrsqrteScalar => {
                let p = if arr.elem == Elem::D { 'd' } else { 's' };
                format!("frsqrte {}, {}", rd.vector_name(p), rn.vector_name(p))
            }
            Op2::Ushll0 => format!("ushll {d}.{}, {n}.{a}, #0", arr.wide().name()),
            Op2::Sshll0 => format!("sshll {d}.{}, {n}.{a}, #0", arr.wide().name()),
            Op2::FaddpScalar => {
                let p = if arr.elem == Elem::D { 'd' } else { 's' };
                format!("faddp {}, {n}.{a}", rd.vector_name(p))
            }
            Op2::Frinti => format!("frinti {d}.{a}, {n}.{a}"),
            Op2::Sqabs => format!("sqabs {d}.{a}, {n}.{a}"),
            Op2::Sqneg => format!("sqneg {d}.{a}, {n}.{a}"),
            Op2::Cls => format!("cls {d}.{a}, {n}.{a}"),
            Op2::Fcvtxn => format!("fcvtxn {d}.2s, {n}.2d"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ShiftOp {
    Shl,
    Ushr,
    Sshr,
    Rshrn,
    FcvtzsFixed,
    FcvtzuFixed,
    ScvtfFixed,
    UcvtfFixed,
    FcvtzsFixedScalar,
    FcvtzuFixedScalar,
    ScvtfFixedScalar,
    UcvtfFixedScalar,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Neon {
    Op3 {
        op: Op3,
        arr: Arr,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Op2 {
        op: Op2,
        arr: Arr,
        rd: Reg,
        rn: Reg,
    },
    Shift {
        op: ShiftOp,
        arr: Arr,
        rd: Reg,
        rn: Reg,
        amount: u8,
    },
    Ext {
        rd: Reg,
        rn: Reg,
        rm: Reg,
        index: u8,
    },
    Dup {
        arr: Arr,
        rd: Reg,
        rn: Reg,
    },
    Ld1r {
        arr: Arr,
        rd: Reg,
        rn: Reg,
    },
    DupElem {
        arr: Arr,
        rd: Reg,
        rn: Reg,
        index: u8,
    },
    DupScalar {
        elem: Elem,
        rd: Reg,
        rn: Reg,
        index: u8,
    },
    Umov {
        elem: Elem,
        rd: Reg,
        rn: Reg,
        index: u8,
    },
    InsGpr {
        elem: Elem,
        rd: Reg,
        index: u8,
        rn: Reg,
    },
    InsElem {
        elem: Elem,
        rd: Reg,
        index: u8,
        rn: Reg,
        from: u8,
    },
    Movi {
        rd: Reg,
        imm8: u8,
    },
    MoviB {
        rd: Reg,
        imm8: u8,
    },
    Aes {
        op: AesOp,
        rd: Reg,
        rn: Reg,
    },
    Sha {
        op: ShaOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    ShaTwo {
        op: ShaTwoOp,
        rd: Reg,
        rn: Reg,
    },
    Bcax {
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },
    Eor3 {
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },
    Rax1 {
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Xar {
        rd: Reg,
        rn: Reg,
        rm: Reg,
        imm6: u8,
    },
    Pmull {
        high: bool,
        wide: bool,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Crc32 {
        bytes: u8,
        castagnoli: bool,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Fmla {
        arr: Arr,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Mlal {
        unsigned: bool,
        arr: Arr,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    Shrn {
        arr: Arr,
        rd: Reg,
        rn: Reg,
        amount: u8,
    },
    Sli {
        arr: Arr,
        rd: Reg,
        rn: Reg,
        amount: u8,
    },
    Table {
        len: u8,
        tbx: bool,
        arr: Arr,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AesOp {
    Aese,
    Aesd,
    Aesmc,
    Aesimc,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ShaOp {
    Sha1c,
    Sha1p,
    Sha1m,
    Sha1su0,
    Sha256h,
    Sha256h2,
    Sha256su1,
    Sha512h,
    Sha512h2,
    Sha512su1,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ShaTwoOp {
    Sha1h,
    Sha1su1,
    Sha256su0,
    Sha512su0,
}

fn vr(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_vector() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

fn gz(reg: Reg, what: &'static str) -> Encoded {
    if reg.is_gpr() || reg.is_zr() {
        Ok(u32::from(reg.number()))
    } else {
        Err(EncodeError::BadRegister { what, reg })
    }
}

fn gpr_name(reg: Reg, elem: Elem) -> String {
    reg.gpr_name(if elem == Elem::D {
        crate::regs::Size::X
    } else {
        crate::regs::Size::W
    })
}

fn lane(reg: Reg, elem: Elem, index: u8) -> String {
    format!("{}.{}[{index}]", reg.vector_name('v'), elem.name())
}

fn out_of_range(what: &'static str, value: u32) -> Encoded {
    Err(EncodeError::ImmediateOutOfRange {
        what,
        value: i64::from(value),
    })
}

impl Neon {
    pub fn encode(self) -> Encoded {
        match self {
            Neon::Op3 { op, arr, rd, rn, rm } => op.encode(arr, rd, rn, rm),
            Neon::Op2 { op, arr, rd, rn } => op.encode(arr, rd, rn),
            Neon::Shift { op, arr, rd, rn, amount } => {
                arr.not_1d()?;
                let bits = arr.elem.bits();
                let amount = u32::from(amount);
                let regs = (vr(rn, "source")? << 5) | vr(rd, "destination")?;
                match op {
                    ShiftOp::Shl if amount < bits => {
                        let immhb = bits + amount;
                        Ok(0x0f00_0400 | arr.q() | (immhb << 16) | (0b01010 << 11) | regs)
                    }
                    ShiftOp::Ushr | ShiftOp::Sshr if amount != 0 && amount <= bits => {
                        let immhb = 2 * bits - amount;
                        let u = u32::from(op == ShiftOp::Ushr);
                        Ok(0x0f00_0400 | arr.q() | (u << 29) | (immhb << 16) | regs)
                    }
                    ShiftOp::Rshrn if matches!(arr, Arr::B8 | Arr::H4 | Arr::S2) && amount != 0 && amount <= bits => {
                        let immhb = 2 * bits - amount;
                        Ok(0x0f00_8c00 | (immhb << 16) | regs)
                    }
                    ShiftOp::FcvtzsFixed | ShiftOp::FcvtzuFixed | ShiftOp::ScvtfFixed | ShiftOp::UcvtfFixed
                        if matches!(arr, Arr::S2 | Arr::S4 | Arr::D2) && amount != 0 && amount <= bits =>
                    {
                        let immhb = 2 * bits - amount;
                        let base = match op {
                            ShiftOp::FcvtzsFixed => 0x0f00_fc00u32,
                            ShiftOp::FcvtzuFixed => 0x2f00_fc00u32,
                            ShiftOp::ScvtfFixed => 0x0f00_e400u32,
                            _ => 0x2f00_e400u32,
                        };
                        Ok(base | arr.q() | (immhb << 16) | regs)
                    }
                    ShiftOp::FcvtzsFixedScalar | ShiftOp::FcvtzuFixedScalar | ShiftOp::ScvtfFixedScalar | ShiftOp::UcvtfFixedScalar
                        if matches!(arr, Arr::S2 | Arr::D2) && amount != 0 && amount <= bits =>
                    {
                        let immhb = 2 * bits - amount;
                        let base = match op {
                            ShiftOp::FcvtzsFixedScalar => 0x5f00_fc00u32,
                            ShiftOp::FcvtzuFixedScalar => 0x7f00_fc00u32,
                            ShiftOp::ScvtfFixedScalar => 0x5f00_e400u32,
                            _ => 0x7f00_e400u32,
                        };
                        Ok(base | (immhb << 16) | regs)
                    }
                    _ => out_of_range("vector shift", amount),
                }
            }
            Neon::Ext { rd, rn, rm, index } => {
                if index >= 16 {
                    return out_of_range("ext index", u32::from(index));
                }
                Ok(0x6e00_0000
                    | (vr(rm, "second source")? << 16)
                    | (u32::from(index) << 11)
                    | (vr(rn, "first source")? << 5)
                    | vr(rd, "destination")?)
            }
            Neon::Dup { arr, rd, rn } => {
                arr.not_1d()?;
                Ok(0x0e00_0c00 | arr.q() | (arr.elem.imm5(0)? << 16) | (gz(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Ld1r { arr, rd, rn } => {
                let base = if rn.is_gpr() || rn.is_sp() {
                    Ok(u32::from(rn.number()))
                } else {
                    Err(EncodeError::BadRegister { what: "base", reg: rn })
                }?;
                Ok(0x0d40_c000 | arr.q() | (arr.elem.size() << 10) | (base << 5) | vr(rd, "destination")?)
            }
            Neon::DupElem { arr, rd, rn, index } => {
                arr.not_1d()?;
                Ok(0x0e00_0400 | arr.q() | (arr.elem.imm5(index)? << 16) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::DupScalar { elem, rd, rn, index } => {
                Ok(0x5e00_0400 | (elem.imm5(index)? << 16) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Umov { elem, rd, rn, index } => {
                let q = u32::from(elem == Elem::D) << 30;
                Ok(0x0e00_3c00 | q | (elem.imm5(index)? << 16) | (vr(rn, "source")? << 5) | gz(rd, "destination")?)
            }
            Neon::InsGpr { elem, rd, index, rn } => {
                Ok(0x4e00_1c00 | (elem.imm5(index)? << 16) | (gz(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::InsElem { elem, rd, index, rn, from } => {
                elem.imm5(from)?;
                let imm4 = u32::from(from) << elem.size();
                Ok(0x6e00_0400 | (elem.imm5(index)? << 16) | (imm4 << 11) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Aes { op, rd, rn } => {
                let opcode = match op {
                    AesOp::Aese => 0x4e28_4800,
                    AesOp::Aesd => 0x4e28_5800,
                    AesOp::Aesmc => 0x4e28_6800,
                    AesOp::Aesimc => 0x4e28_7800,
                };
                Ok(opcode | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Sha { op, rd, rn, rm } => {
                let opcode = match op {
                    ShaOp::Sha1c => 0x5e00_0000,
                    ShaOp::Sha1p => 0x5e00_1000,
                    ShaOp::Sha1m => 0x5e00_2000,
                    ShaOp::Sha1su0 => 0x5e00_3000,
                    ShaOp::Sha256h => 0x5e00_4000,
                    ShaOp::Sha256h2 => 0x5e00_5000,
                    ShaOp::Sha256su1 => 0x5e00_6000,
                    ShaOp::Sha512h => 0xce60_8000,
                    ShaOp::Sha512h2 => 0xce60_8400,
                    ShaOp::Sha512su1 => 0xce60_8800,
                };
                Ok(opcode | (vr(rm, "second source")? << 16) | (vr(rn, "first source")? << 5) | vr(rd, "destination")?)
            }
            Neon::ShaTwo { op, rd, rn } => {
                let opcode = match op {
                    ShaTwoOp::Sha1h => 0x5e28_0800,
                    ShaTwoOp::Sha1su1 => 0x5e28_1800,
                    ShaTwoOp::Sha256su0 => 0x5e28_2800,
                    ShaTwoOp::Sha512su0 => 0xcec0_8000,
                };
                Ok(opcode | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Bcax { rd, rn, rm, ra } => Ok(0xce20_0000
                | (vr(rm, "second source")? << 16)
                | (vr(ra, "third source")? << 10)
                | (vr(rn, "first source")? << 5)
                | vr(rd, "destination")?),
            Neon::Eor3 { rd, rn, rm, ra } => Ok(0xce00_0000
                | (vr(rm, "second source")? << 16)
                | (vr(ra, "third source")? << 10)
                | (vr(rn, "first source")? << 5)
                | vr(rd, "destination")?),
            Neon::Rax1 { rd, rn, rm } => {
                Ok(0xce60_8c00 | (vr(rm, "second source")? << 16) | (vr(rn, "first source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Xar { rd, rn, rm, imm6 } => {
                if imm6 >= 64 {
                    return out_of_range("xar rotate", u32::from(imm6));
                }
                let rotation = if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64XarRotation) {
                    (64 - u32::from(imm6)) & 63
                } else {
                    u32::from(imm6)
                };
                Ok(0xce80_0000
                    | (vr(rm, "second source")? << 16)
                    | (rotation << 10)
                    | (vr(rn, "first source")? << 5)
                    | vr(rd, "destination")?)
            }
            Neon::Pmull { high, wide, rd, rn, rm } => {
                let q = u32::from(high) << 30;
                let size = if wide { 3 << 22 } else { 0 };
                Ok(0x0e20_e000 | q | size | (vr(rm, "second source")? << 16) | (vr(rn, "first source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Crc32 {
                bytes,
                castagnoli,
                rd,
                rn,
                rm,
            } => {
                let size = match bytes {
                    1 => 0,
                    2 => 1,
                    4 => 2,
                    8 => 3,
                    other => return out_of_range("crc32 width", u32::from(other)),
                };
                let sf = u32::from(bytes == 8) << 31;
                Ok(0x1ac0_4000
                    | sf
                    | (gz(rm, "data")? << 16)
                    | (u32::from(castagnoli != nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64CrcPolynomial)) << 12)
                    | (size << 10)
                    | (gz(rn, "accumulator")? << 5)
                    | gz(rd, "destination")?)
            }
            Neon::Movi { rd, imm8 } => {
                let imm8 = u32::from(imm8);
                Ok(0x6f00_e400 | ((imm8 >> 5) << 16) | ((imm8 & 31) << 5) | vr(rd, "destination")?)
            }
            Neon::MoviB { rd, imm8 } => {
                let imm8 = u32::from(imm8);
                Ok(0x4f00_e400 | ((imm8 >> 5) << 16) | ((imm8 & 31) << 5) | vr(rd, "destination")?)
            }
            Neon::Fmla { arr, rd, rn, rm } => {
                let sz = u32::from(arr.elem == Elem::D);
                Ok(arr.q()
                    | (sz << 22)
                    | 0x0e20_cc00
                    | (vr(rm, "second source")? << 16)
                    | (vr(rn, "first source")? << 5)
                    | vr(rd, "destination")?)
            }
            Neon::Mlal { unsigned, arr, rd, rn, rm } => {
                arr.not_1d()?;
                let u = u32::from(unsigned);
                let size = arr.elem.size() << 22;
                Ok((u << 29)
                    | arr.q()
                    | size
                    | 0x0e20_8000
                    | (vr(rm, "second source")? << 16)
                    | (vr(rn, "first source")? << 5)
                    | vr(rd, "destination")?)
            }
            Neon::Shrn { arr, rd, rn, amount } => {
                arr.not_1d()?;
                let bits = arr.elem.bits();
                let amount = u32::from(amount);
                if amount == 0 || amount > bits {
                    return out_of_range("shrn shift", amount);
                }
                let immhb = 2 * bits - amount;
                Ok(0x0f00_8400 | arr.q() | (immhb << 16) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Sli { arr, rd, rn, amount } => {
                arr.not_1d()?;
                let bits = arr.elem.bits();
                let amount = u32::from(amount);
                if amount >= bits {
                    return out_of_range("sli shift", amount);
                }
                let immhb = bits + amount;
                Ok(0x2f00_5400 | arr.q() | (immhb << 16) | (vr(rn, "source")? << 5) | vr(rd, "destination")?)
            }
            Neon::Table { len, tbx, arr, rd, rn, rm } => {
                arr.check(matches!(arr, Arr::B8 | Arr::B16), "table arrangement")?;
                if !(1..=4).contains(&len) {
                    return out_of_range("table length", u32::from(len));
                }
                Ok(0x0e00_0000
                    | arr.q()
                    | (vr(rm, "index")? << 16)
                    | (u32::from(len - 1) << 13)
                    | (u32::from(tbx) << 12)
                    | (vr(rn, "table")? << 5)
                    | vr(rd, "destination")?)
            }
        }
    }

    pub fn text(self) -> String {
        match self {
            Neon::Op3 { op, arr, rd, rn, rm } => op.text(arr, rd, rn, rm),
            Neon::Op2 { op, arr, rd, rn } => op.text(arr, rd, rn),
            Neon::Shift { op, arr, rd, rn, amount } => match op {
                ShiftOp::Rshrn => format!(
                    "rshrn {}.{}, {}.{}, #{amount}",
                    rd.vector_name('v'),
                    arr.name(),
                    rn.vector_name('v'),
                    arr.wide().name()
                ),
                ShiftOp::FcvtzsFixedScalar | ShiftOp::FcvtzuFixedScalar | ShiftOp::ScvtfFixedScalar | ShiftOp::UcvtfFixedScalar => {
                    let name = match op {
                        ShiftOp::FcvtzsFixedScalar => "fcvtzs",
                        ShiftOp::FcvtzuFixedScalar => "fcvtzu",
                        ShiftOp::ScvtfFixedScalar => "scvtf",
                        _ => "ucvtf",
                    };
                    let p = if arr.elem == Elem::D { 'd' } else { 's' };
                    format!("{name} {}, {}, #{amount}", rd.vector_name(p), rn.vector_name(p))
                }
                _ => {
                    let name = match op {
                        ShiftOp::Shl => "shl",
                        ShiftOp::Ushr => "ushr",
                        ShiftOp::Sshr => "sshr",
                        ShiftOp::FcvtzsFixed => "fcvtzs",
                        ShiftOp::FcvtzuFixed => "fcvtzu",
                        ShiftOp::ScvtfFixed => "scvtf",
                        ShiftOp::UcvtfFixed => "ucvtf",
                        _ => unreachable!(),
                    };
                    let a = arr.name();
                    format!("{name} {}.{a}, {}.{a}, #{amount}", rd.vector_name('v'), rn.vector_name('v'))
                }
            },
            Neon::Ext { rd, rn, rm, index } => format!(
                "ext {}.16b, {}.16b, {}.16b, #{index}",
                rd.vector_name('v'),
                rn.vector_name('v'),
                rm.vector_name('v')
            ),
            Neon::Dup { arr, rd, rn } => format!("dup {}.{}, {}", rd.vector_name('v'), arr.name(), gpr_name(rn, arr.elem)),
            Neon::Ld1r { arr, rd, rn } => format!(
                "ld1r {{ {}.{} }}, [{}]",
                rd.vector_name('v'),
                arr.name(),
                if rn.is_sp() {
                    "sp".to_string()
                } else {
                    rn.gpr_name(crate::regs::Size::X)
                }
            ),
            Neon::DupElem { arr, rd, rn, index } => format!("dup {}.{}, {}", rd.vector_name('v'), arr.name(), lane(rn, arr.elem, index)),
            Neon::DupScalar { elem, rd, rn, index } => format!("mov {}, {}", rd.vector_name(elem.name()), lane(rn, elem, index)),
            Neon::Umov { elem, rd, rn, index } => format!("umov {}, {}", gpr_name(rd, elem), lane(rn, elem, index)),
            Neon::InsGpr { elem, rd, index, rn } => format!("mov {}, {}", lane(rd, elem, index), gpr_name(rn, elem)),
            Neon::InsElem { elem, rd, index, rn, from } => format!("mov {}, {}", lane(rd, elem, index), lane(rn, elem, from)),
            Neon::Aes { op, rd, rn } => {
                let name = match op {
                    AesOp::Aese => "aese",
                    AesOp::Aesd => "aesd",
                    AesOp::Aesmc => "aesmc",
                    AesOp::Aesimc => "aesimc",
                };
                format!("{name} {}.16b, {}.16b", rd.vector_name('v'), rn.vector_name('v'))
            }
            Neon::Sha { op, rd, rn, rm } => {
                let (name, arrangement, scalar) = match op {
                    ShaOp::Sha1c => ("sha1c", "4s", true),
                    ShaOp::Sha1p => ("sha1p", "4s", true),
                    ShaOp::Sha1m => ("sha1m", "4s", true),
                    ShaOp::Sha1su0 => ("sha1su0", "4s", false),
                    ShaOp::Sha256h => ("sha256h", "4s", true),
                    ShaOp::Sha256h2 => ("sha256h2", "4s", true),
                    ShaOp::Sha256su1 => ("sha256su1", "4s", false),
                    ShaOp::Sha512h => ("sha512h", "2d", true),
                    ShaOp::Sha512h2 => ("sha512h2", "2d", true),
                    ShaOp::Sha512su1 => ("sha512su1", "2d", false),
                };
                let middle = if matches!(op, ShaOp::Sha1c | ShaOp::Sha1p | ShaOp::Sha1m) {
                    's'
                } else {
                    'q'
                };
                if scalar {
                    format!(
                        "{name} {}, {}, {}.{arrangement}",
                        rd.vector_name('q'),
                        rn.vector_name(middle),
                        rm.vector_name('v')
                    )
                } else {
                    format!(
                        "{name} {}.{arrangement}, {}.{arrangement}, {}.{arrangement}",
                        rd.vector_name('v'),
                        rn.vector_name('v'),
                        rm.vector_name('v')
                    )
                }
            }
            Neon::ShaTwo { op, rd, rn } => {
                let (name, arrangement) = match op {
                    ShaTwoOp::Sha1h => return format!("sha1h {}, {}", rd.vector_name('s'), rn.vector_name('s')),
                    ShaTwoOp::Sha1su1 => ("sha1su1", "4s"),
                    ShaTwoOp::Sha256su0 => ("sha256su0", "4s"),
                    ShaTwoOp::Sha512su0 => ("sha512su0", "2d"),
                };
                format!(
                    "{name} {}.{arrangement}, {}.{arrangement}",
                    rd.vector_name('v'),
                    rn.vector_name('v')
                )
            }
            Neon::Bcax { rd, rn, rm, ra } => format!(
                "bcax {}.16b, {}.16b, {}.16b, {}.16b",
                rd.vector_name('v'),
                rn.vector_name('v'),
                rm.vector_name('v'),
                ra.vector_name('v')
            ),
            Neon::Eor3 { rd, rn, rm, ra } => format!(
                "eor3 {}.16b, {}.16b, {}.16b, {}.16b",
                rd.vector_name('v'),
                rn.vector_name('v'),
                rm.vector_name('v'),
                ra.vector_name('v')
            ),
            Neon::Rax1 { rd, rn, rm } => format!(
                "rax1 {}.2d, {}.2d, {}.2d",
                rd.vector_name('v'),
                rn.vector_name('v'),
                rm.vector_name('v')
            ),
            Neon::Xar { rd, rn, rm, imm6 } => format!(
                "xar {}.2d, {}.2d, {}.2d, #{imm6}",
                rd.vector_name('v'),
                rn.vector_name('v'),
                rm.vector_name('v')
            ),
            Neon::Pmull { high, wide, rd, rn, rm } => {
                let name = if high { "pmull2" } else { "pmull" };
                let (dest, source) = match (wide, high) {
                    (true, false) => ("1q", "1d"),
                    (true, true) => ("1q", "2d"),
                    (false, false) => ("8h", "8b"),
                    (false, true) => ("8h", "16b"),
                };
                format!(
                    "{name} {}.{dest}, {}.{source}, {}.{source}",
                    rd.vector_name('v'),
                    rn.vector_name('v'),
                    rm.vector_name('v')
                )
            }
            Neon::Crc32 {
                bytes,
                castagnoli,
                rd,
                rn,
                rm,
            } => {
                let suffix = match bytes {
                    1 => "b",
                    2 => "h",
                    4 => "w",
                    _ => "x",
                };
                let data = if bytes == 8 {
                    rm.gpr_name(crate::regs::Size::X)
                } else {
                    rm.gpr_name(crate::regs::Size::W)
                };
                format!(
                    "crc32{}{suffix} {}, {}, {data}",
                    if castagnoli { "c" } else { "" },
                    rd.gpr_name(crate::regs::Size::W),
                    rn.gpr_name(crate::regs::Size::W)
                )
            }
            Neon::Movi { rd, imm8 } => {
                let mut value = 0u64;
                for byte in 0..8 {
                    if imm8 & (1 << byte) != 0 {
                        value |= 0xff << (8 * byte);
                    }
                }
                format!("movi {}.2d, #{value:#x}", rd.vector_name('v'))
            }
            Neon::MoviB { rd, imm8 } => format!("movi {}.16b, #{imm8:#x}", rd.vector_name('v')),
            Neon::Fmla { arr, rd, rn, rm } => {
                let a = arr.name();
                format!(
                    "fmla {}.{a}, {}.{a}, {}.{a}",
                    rd.vector_name('v'),
                    rn.vector_name('v'),
                    rm.vector_name('v')
                )
            }
            Neon::Mlal { unsigned, arr, rd, rn, rm } => {
                let name = if unsigned { "umlal" } else { "smlal" };
                let suffix = if arr.q { "2" } else { "" };
                let wide = arr.wide().name();
                let a = arr.name();
                format!(
                    "{name}{suffix} {}.{wide}, {}.{a}, {}.{a}",
                    rd.vector_name('v'),
                    rn.vector_name('v'),
                    rm.vector_name('v')
                )
            }
            Neon::Shrn { arr, rd, rn, amount } => {
                let suffix = if arr.q { "2" } else { "" };
                format!(
                    "shrn{suffix} {}.{}, {}.{}, #{amount}",
                    rd.vector_name('v'),
                    arr.name(),
                    rn.vector_name('v'),
                    arr.wide().name()
                )
            }
            Neon::Sli { arr, rd, rn, amount } => {
                let a = arr.name();
                format!("sli {}.{a}, {}.{a}, #{amount}", rd.vector_name('v'), rn.vector_name('v'))
            }
            Neon::Table { len, tbx, arr, rd, rn, rm } => {
                let name = if tbx { "tbx" } else { "tbl" };
                let a = arr.name();
                let base = rn.number();
                let mut regs = String::new();
                for k in 0..len {
                    if k > 0 {
                        regs.push_str(", ");
                    }
                    let r = Reg::v((base + k) & 31);
                    regs.push_str(&format!("{}.16b", r.vector_name('v')));
                }
                format!("{name} {}.{a}, {{ {regs} }}, {}.{a}", rd.vector_name('v'), rm.vector_name('v'))
            }
        }
    }

    #[inline(always)]
    pub fn map_regs<F: FnMut(Reg) -> Reg>(self, f: &mut F) -> Neon {
        let mut g = |reg: Reg| if reg.is_zr() || reg.is_sp() { reg } else { f(reg) };
        match self {
            Neon::Op3 { op, arr, rd, rn, rm } => Neon::Op3 {
                op,
                arr,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Op2 { op, arr, rd, rn } => Neon::Op2 {
                op,
                arr,
                rd: g(rd),
                rn: g(rn),
            },
            Neon::Shift { op, arr, rd, rn, amount } => Neon::Shift {
                op,
                arr,
                rd: g(rd),
                rn: g(rn),
                amount,
            },
            Neon::Ext { rd, rn, rm, index } => Neon::Ext {
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
                index,
            },
            Neon::Dup { arr, rd, rn } => Neon::Dup { arr, rd: g(rd), rn: g(rn) },
            Neon::Ld1r { arr, rd, rn } => Neon::Ld1r { arr, rd: g(rd), rn: g(rn) },
            Neon::DupElem { arr, rd, rn, index } => Neon::DupElem {
                arr,
                rd: g(rd),
                rn: g(rn),
                index,
            },
            Neon::DupScalar { elem, rd, rn, index } => Neon::DupScalar {
                elem,
                rd: g(rd),
                rn: g(rn),
                index,
            },
            Neon::Umov { elem, rd, rn, index } => Neon::Umov {
                elem,
                rd: g(rd),
                rn: g(rn),
                index,
            },
            Neon::InsGpr { elem, rd, index, rn } => Neon::InsGpr {
                elem,
                rd: g(rd),
                index,
                rn: g(rn),
            },
            Neon::InsElem { elem, rd, index, rn, from } => Neon::InsElem {
                elem,
                rd: g(rd),
                index,
                rn: g(rn),
                from,
            },
            Neon::Movi { rd, imm8 } => Neon::Movi { rd: g(rd), imm8 },
            Neon::MoviB { rd, imm8 } => Neon::MoviB { rd: g(rd), imm8 },
            Neon::Aes { op, rd, rn } => Neon::Aes { op, rd: g(rd), rn: g(rn) },
            Neon::Sha { op, rd, rn, rm } => Neon::Sha {
                op,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::ShaTwo { op, rd, rn } => Neon::ShaTwo { op, rd: g(rd), rn: g(rn) },
            Neon::Bcax { rd, rn, rm, ra } => Neon::Bcax {
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
                ra: g(ra),
            },
            Neon::Eor3 { rd, rn, rm, ra } => Neon::Eor3 {
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
                ra: g(ra),
            },
            Neon::Rax1 { rd, rn, rm } => Neon::Rax1 {
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Xar { rd, rn, rm, imm6 } => Neon::Xar {
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
                imm6,
            },
            Neon::Pmull { high, wide, rd, rn, rm } => Neon::Pmull {
                high,
                wide,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Crc32 {
                bytes,
                castagnoli,
                rd,
                rn,
                rm,
            } => Neon::Crc32 {
                bytes,
                castagnoli,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Fmla { arr, rd, rn, rm } => Neon::Fmla {
                arr,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Mlal { unsigned, arr, rd, rn, rm } => Neon::Mlal {
                unsigned,
                arr,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
            Neon::Shrn { arr, rd, rn, amount } => Neon::Shrn {
                arr,
                rd: g(rd),
                rn: g(rn),
                amount,
            },
            Neon::Sli { arr, rd, rn, amount } => Neon::Sli {
                arr,
                rd: g(rd),
                rn: g(rn),
                amount,
            },
            Neon::Table { len, tbx, arr, rd, rn, rm } => Neon::Table {
                len,
                tbx,
                arr,
                rd: g(rd),
                rn: g(rn),
                rm: g(rm),
            },
        }
    }

    pub fn sample(rng: &mut Rng) -> Neon {
        let v = |rng: &mut Rng| Reg::v(rng.below(32) as u8);
        let g = |rng: &mut Rng| if rng.chance(1, 8) { Reg::ZR } else { Reg::x(rng.below(31) as u8) };
        let elem = |rng: &mut Rng| rng.pick(&[Elem::B, Elem::H, Elem::S, Elem::D]);
        let lanes = |rng: &mut Rng, elem: Elem| rng.below(u64::from(elem.lanes())) as u8;
        match rng.below(15) {
            10 => match rng.below(8) {
                0 => Neon::Aes {
                    op: rng.pick(&[AesOp::Aese, AesOp::Aesd, AesOp::Aesmc, AesOp::Aesimc]),
                    rd: v(rng),
                    rn: v(rng),
                },
                1 => Neon::Sha {
                    op: rng.pick(&[
                        ShaOp::Sha1c,
                        ShaOp::Sha1p,
                        ShaOp::Sha1m,
                        ShaOp::Sha1su0,
                        ShaOp::Sha256h,
                        ShaOp::Sha256h2,
                        ShaOp::Sha256su1,
                        ShaOp::Sha512h,
                        ShaOp::Sha512h2,
                        ShaOp::Sha512su1,
                    ]),
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                },
                2 => Neon::ShaTwo {
                    op: rng.pick(&[ShaTwoOp::Sha1h, ShaTwoOp::Sha1su1, ShaTwoOp::Sha256su0, ShaTwoOp::Sha512su0]),
                    rd: v(rng),
                    rn: v(rng),
                },
                3 => Neon::Bcax {
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                    ra: v(rng),
                },
                4 => Neon::Eor3 {
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                    ra: v(rng),
                },
                5 => Neon::Rax1 {
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                },
                6 => Neon::Xar {
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                    imm6: rng.below(64) as u8,
                },
                _ => Neon::Pmull {
                    high: rng.chance(1, 2),
                    wide: rng.chance(1, 2),
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                },
            },
            14 => Neon::Table {
                len: (1 + rng.below(4)) as u8,
                tbx: rng.chance(1, 2),
                arr: rng.pick(&[Arr::B8, Arr::B16]),
                rd: v(rng),
                rn: v(rng),
                rm: v(rng),
            },
            11 => Neon::Crc32 {
                bytes: rng.pick(&[1u8, 2, 4, 8]),
                castagnoli: rng.chance(1, 2),
                rd: g(rng),
                rn: g(rng),
                rm: g(rng),
            },
            0 | 1 => {
                let op = rng.pick(&OPS3);
                let arr = rng.pick(op.arrangements());
                Neon::Op3 {
                    op,
                    arr,
                    rd: v(rng),
                    rn: v(rng),
                    rm: v(rng),
                }
            }
            2 => {
                let op = rng.pick(&OPS2);
                let arr = rng.pick(op.arrangements());
                Neon::Op2 {
                    op,
                    arr,
                    rd: v(rng),
                    rn: v(rng),
                }
            }
            3 => {
                let op = rng.pick(&[
                    ShiftOp::Shl,
                    ShiftOp::Ushr,
                    ShiftOp::Sshr,
                    ShiftOp::Rshrn,
                    ShiftOp::FcvtzsFixed,
                    ShiftOp::FcvtzuFixed,
                    ShiftOp::ScvtfFixed,
                    ShiftOp::UcvtfFixed,
                    ShiftOp::FcvtzsFixedScalar,
                    ShiftOp::FcvtzuFixedScalar,
                    ShiftOp::ScvtfFixedScalar,
                    ShiftOp::UcvtfFixedScalar,
                ]);
                let arr = match op {
                    ShiftOp::Rshrn => rng.pick(&[Arr::B8, Arr::H4, Arr::S2]),
                    ShiftOp::FcvtzsFixed | ShiftOp::FcvtzuFixed | ShiftOp::ScvtfFixed | ShiftOp::UcvtfFixed => {
                        rng.pick(&[Arr::S2, Arr::S4, Arr::D2])
                    }
                    ShiftOp::FcvtzsFixedScalar | ShiftOp::FcvtzuFixedScalar | ShiftOp::ScvtfFixedScalar | ShiftOp::UcvtfFixedScalar => {
                        rng.pick(&[Arr::S2, Arr::D2])
                    }
                    _ => rng.pick(&ARRANGEMENTS),
                };
                let bits = u64::from(arr.elem.bits());
                let amount = if op == ShiftOp::Shl { rng.below(bits) } else { 1 + rng.below(bits) } as u8;
                Neon::Shift {
                    op,
                    arr,
                    rd: v(rng),
                    rn: v(rng),
                    amount,
                }
            }
            4 => Neon::Ext {
                rd: v(rng),
                rn: v(rng),
                rm: v(rng),
                index: rng.below(16) as u8,
            },
            5 => {
                let arr = rng.pick(&ARRANGEMENTS);
                if rng.chance(1, 2) {
                    Neon::Dup {
                        arr,
                        rd: v(rng),
                        rn: g(rng),
                    }
                } else {
                    let index = lanes(rng, arr.elem);
                    Neon::DupElem {
                        arr,
                        rd: v(rng),
                        rn: v(rng),
                        index,
                    }
                }
            }
            6 => {
                let elem = elem(rng);
                let index = lanes(rng, elem);
                Neon::DupScalar {
                    elem,
                    rd: v(rng),
                    rn: v(rng),
                    index,
                }
            }
            7 => {
                let elem = elem(rng);
                let index = lanes(rng, elem);
                if rng.chance(1, 2) {
                    Neon::Umov {
                        elem,
                        rd: g(rng),
                        rn: v(rng),
                        index,
                    }
                } else {
                    Neon::InsGpr {
                        elem,
                        rd: v(rng),
                        index,
                        rn: g(rng),
                    }
                }
            }
            8 => {
                let elem = elem(rng);
                let index = lanes(rng, elem);
                let from = lanes(rng, elem);
                Neon::InsElem {
                    elem,
                    rd: v(rng),
                    index,
                    rn: v(rng),
                    from,
                }
            }
            12 => Neon::MoviB {
                rd: v(rng),
                imm8: rng.next_u64() as u8,
            },
            _ => Neon::Movi {
                rd: v(rng),
                imm8: rng.next_u64() as u8,
            },
        }
    }
}
