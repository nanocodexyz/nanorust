use crate::regs::{Cond, Gpr, Precision, Width, Xmm};
use nanorust_index::Idx;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Label(pub u32);

impl Idx for Label {
    #[inline]
    fn new(index: usize) -> Label {
        Label(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol(pub u32);

impl Idx for Symbol {
    #[inline]
    fn new(index: usize) -> Symbol {
        Symbol(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Scale {
    S1,
    S2,
    S4,
    S8,
}

impl Scale {
    pub fn bits(self) -> u8 {
        self as u8
    }

    pub fn factor(self) -> u32 {
        1 << (self as u32)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SymbolAccess {
    Direct,
    Got,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mem {
    Base { base: Gpr, index: Option<(Gpr, Scale)>, disp: i32 },
    Symbol { symbol: Symbol, addend: i32, access: SymbolAccess },
    Label { label: Label, addend: i32 },
}

impl Mem {
    pub fn base(base: Gpr, disp: i32) -> Mem {
        Mem::Base { base, index: None, disp }
    }

    pub fn indexed(base: Gpr, index: Gpr, scale: Scale, disp: i32) -> Mem {
        assert!(index != Gpr::Rsp, "rsp cannot be an index register");
        Mem::Base {
            base,
            index: Some((index, scale)),
            disp,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BitImmOp {
    Bts,
    Btr,
    Btc,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AluOp {
    Add,
    Or,
    Adc,
    Sbb,
    And,
    Sub,
    Xor,
    Cmp,
}

pub const ALU_OPS: [AluOp; 8] = [
    AluOp::Add,
    AluOp::Or,
    AluOp::Adc,
    AluOp::Sbb,
    AluOp::And,
    AluOp::Sub,
    AluOp::Xor,
    AluOp::Cmp,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ShiftOp {
    Rol,
    Ror,
    Shl,
    Shr,
    Sar,
}

pub const SHIFT_OPS: [ShiftOp; 5] = [ShiftOp::Rol, ShiftOp::Ror, ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum UnaryOp {
    Not,
    Neg,
    Mul,
    Imul,
    Div,
    Idiv,
}

pub const UNARY_OPS: [UnaryOp; 6] = [UnaryOp::Not, UnaryOp::Neg, UnaryOp::Mul, UnaryOp::Imul, UnaryOp::Div, UnaryOp::Idiv];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BitCountOp {
    Bsf,
    Bsr,
    Tzcnt,
    Lzcnt,
    Popcnt,
}

pub const BIT_COUNT_OPS: [BitCountOp; 5] = [
    BitCountOp::Bsf,
    BitCountOp::Bsr,
    BitCountOp::Tzcnt,
    BitCountOp::Lzcnt,
    BitCountOp::Popcnt,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexFmaKind {
    Fmadd213,
    Fmsub213,
    Fnmadd213,
    Fnmsub213,
    Fmadd231,
    Fmsub231,
    Fnmadd231,
    Fnmsub231,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexVarShiftOp {
    SllD,
    SrlD,
    SraD,
    SllQ,
    SrlQ,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexBroadcastOp {
    B,
    W,
    D,
    Q,
}

pub const VEX_BROADCAST_OPS: [VexBroadcastOp; 4] = [VexBroadcastOp::B, VexBroadcastOp::W, VexBroadcastOp::D, VexBroadcastOp::Q];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexPackedOp {
    Vpand,
    Vpor,
    Vpxor,
    Vpandn,
    Vpcmpeqb,
    Vpcmpeqw,
    Vpcmpeqd,
    Vpcmpeqq,
    Vpcmpgtb,
    Vpcmpgtw,
    Vpcmpgtd,
    Vpcmpgtq,
    Vpshufb,
    Vpaddb,
    Vpaddw,
    Vpaddd,
    Vpaddq,
    Vpsubb,
    Vpsubw,
    Vpsubd,
    Vpsubq,
    Vpaddsb,
    Vpaddsw,
    Vpaddusb,
    Vpaddusw,
    Vpsubsb,
    Vpsubsw,
    Vpsubusb,
    Vpsubusw,
    Vpmullw,
    Vpmulld,
    Vpmulhw,
    Vpmulhuw,
    Vpmuludq,
    Vpminsb,
    Vpmaxsb,
    Vpminub,
    Vpmaxub,
    Vpminsw,
    Vpmaxsw,
    Vpminuw,
    Vpmaxuw,
    Vpminsd,
    Vpmaxsd,
    Vpminud,
    Vpmaxud,
    Vpavgb,
    Vpavgw,
    Vpacksswb,
    Vpackssdw,
    Vpackuswb,
    Vpackusdw,
    Vpunpcklbw,
    Vpunpcklwd,
    Vpunpckldq,
    Vpunpcklqdq,
    Vpunpckhbw,
    Vpunpckhwd,
    Vpunpckhdq,
    Vpunpckhqdq,
    Vpmaddwd,
    Vpmaddubsw,
    Vpsadbw,
    Vpsllw,
    Vpslld,
    Vpsllq,
    Vpsrlw,
    Vpsrld,
    Vpsrlq,
    Vpsraw,
    Vpsrad,
    Vaddps,
    Vaddpd,
    Vsubps,
    Vsubpd,
    Vmulps,
    Vmulpd,
    Vdivps,
    Vdivpd,
    Vminps,
    Vminpd,
    Vmaxps,
    Vmaxpd,
}

impl VexPackedOp {
    pub fn is_xmm_count(self) -> bool {
        matches!(
            self,
            VexPackedOp::Vpsllw
                | VexPackedOp::Vpslld
                | VexPackedOp::Vpsllq
                | VexPackedOp::Vpsrlw
                | VexPackedOp::Vpsrld
                | VexPackedOp::Vpsrlq
                | VexPackedOp::Vpsraw
                | VexPackedOp::Vpsrad
        )
    }

    pub fn encoding(self) -> (u8, u8, u8) {
        match self {
            VexPackedOp::Vpand => (1, 1, 0xdb),
            VexPackedOp::Vpor => (1, 1, 0xeb),
            VexPackedOp::Vpxor => (1, 1, 0xef),
            VexPackedOp::Vpandn => (1, 1, 0xdf),
            VexPackedOp::Vpcmpeqb => (1, 1, 0x74),
            VexPackedOp::Vpcmpeqw => (1, 1, 0x75),
            VexPackedOp::Vpcmpeqd => (1, 1, 0x76),
            VexPackedOp::Vpcmpeqq => (2, 1, 0x29),
            VexPackedOp::Vpcmpgtb => (1, 1, 0x64),
            VexPackedOp::Vpcmpgtw => (1, 1, 0x65),
            VexPackedOp::Vpcmpgtd => (1, 1, 0x66),
            VexPackedOp::Vpcmpgtq => (2, 1, 0x37),
            VexPackedOp::Vpshufb => (2, 1, 0x00),
            VexPackedOp::Vpaddb => (1, 1, 0xfc),
            VexPackedOp::Vpaddw => (1, 1, 0xfd),
            VexPackedOp::Vpaddd => (1, 1, 0xfe),
            VexPackedOp::Vpaddq => (1, 1, 0xd4),
            VexPackedOp::Vpsubb => (1, 1, 0xf8),
            VexPackedOp::Vpsubw => (1, 1, 0xf9),
            VexPackedOp::Vpsubd => (1, 1, 0xfa),
            VexPackedOp::Vpsubq => (1, 1, 0xfb),
            VexPackedOp::Vpaddsb => (1, 1, 0xec),
            VexPackedOp::Vpaddsw => (1, 1, 0xed),
            VexPackedOp::Vpaddusb => (1, 1, 0xdc),
            VexPackedOp::Vpaddusw => (1, 1, 0xdd),
            VexPackedOp::Vpsubsb => (1, 1, 0xe8),
            VexPackedOp::Vpsubsw => (1, 1, 0xe9),
            VexPackedOp::Vpsubusb => (1, 1, 0xd8),
            VexPackedOp::Vpsubusw => (1, 1, 0xd9),
            VexPackedOp::Vpmullw => (1, 1, 0xd5),
            VexPackedOp::Vpmulld => (2, 1, 0x40),
            VexPackedOp::Vpmulhw => (1, 1, 0xe5),
            VexPackedOp::Vpmulhuw => (1, 1, 0xe4),
            VexPackedOp::Vpmuludq => (1, 1, 0xf4),
            VexPackedOp::Vpminsb => (2, 1, 0x38),
            VexPackedOp::Vpmaxsb => (2, 1, 0x3c),
            VexPackedOp::Vpminub => (1, 1, 0xda),
            VexPackedOp::Vpmaxub => (1, 1, 0xde),
            VexPackedOp::Vpminsw => (1, 1, 0xea),
            VexPackedOp::Vpmaxsw => (1, 1, 0xee),
            VexPackedOp::Vpminuw => (2, 1, 0x3a),
            VexPackedOp::Vpmaxuw => (2, 1, 0x3e),
            VexPackedOp::Vpminsd => (2, 1, 0x39),
            VexPackedOp::Vpmaxsd => (2, 1, 0x3d),
            VexPackedOp::Vpminud => (2, 1, 0x3b),
            VexPackedOp::Vpmaxud => (2, 1, 0x3f),
            VexPackedOp::Vpavgb => (1, 1, 0xe0),
            VexPackedOp::Vpavgw => (1, 1, 0xe3),
            VexPackedOp::Vpacksswb => (1, 1, 0x63),
            VexPackedOp::Vpackssdw => (1, 1, 0x6b),
            VexPackedOp::Vpackuswb => (1, 1, 0x67),
            VexPackedOp::Vpackusdw => (2, 1, 0x2b),
            VexPackedOp::Vpunpcklbw => (1, 1, 0x60),
            VexPackedOp::Vpunpcklwd => (1, 1, 0x61),
            VexPackedOp::Vpunpckldq => (1, 1, 0x62),
            VexPackedOp::Vpunpcklqdq => (1, 1, 0x6c),
            VexPackedOp::Vpunpckhbw => (1, 1, 0x68),
            VexPackedOp::Vpunpckhwd => (1, 1, 0x69),
            VexPackedOp::Vpunpckhdq => (1, 1, 0x6a),
            VexPackedOp::Vpunpckhqdq => (1, 1, 0x6d),
            VexPackedOp::Vpmaddwd => (1, 1, 0xf5),
            VexPackedOp::Vpmaddubsw => (2, 1, 0x04),
            VexPackedOp::Vpsadbw => (1, 1, 0xf6),
            VexPackedOp::Vpsllw => (1, 1, 0xf1),
            VexPackedOp::Vpslld => (1, 1, 0xf2),
            VexPackedOp::Vpsllq => (1, 1, 0xf3),
            VexPackedOp::Vpsrlw => (1, 1, 0xd1),
            VexPackedOp::Vpsrld => (1, 1, 0xd2),
            VexPackedOp::Vpsrlq => (1, 1, 0xd3),
            VexPackedOp::Vpsraw => (1, 1, 0xe1),
            VexPackedOp::Vpsrad => (1, 1, 0xe2),
            VexPackedOp::Vaddps => (1, 0, 0x58),
            VexPackedOp::Vaddpd => (1, 1, 0x58),
            VexPackedOp::Vsubps => (1, 0, 0x5c),
            VexPackedOp::Vsubpd => (1, 1, 0x5c),
            VexPackedOp::Vmulps => (1, 0, 0x59),
            VexPackedOp::Vmulpd => (1, 1, 0x59),
            VexPackedOp::Vdivps => (1, 0, 0x5e),
            VexPackedOp::Vdivpd => (1, 1, 0x5e),
            VexPackedOp::Vminps => (1, 0, 0x5d),
            VexPackedOp::Vminpd => (1, 1, 0x5d),
            VexPackedOp::Vmaxps => (1, 0, 0x5f),
            VexPackedOp::Vmaxpd => (1, 1, 0x5f),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            VexPackedOp::Vpand => "vpand",
            VexPackedOp::Vpor => "vpor",
            VexPackedOp::Vpxor => "vpxor",
            VexPackedOp::Vpandn => "vpandn",
            VexPackedOp::Vpcmpeqb => "vpcmpeqb",
            VexPackedOp::Vpcmpeqw => "vpcmpeqw",
            VexPackedOp::Vpcmpeqd => "vpcmpeqd",
            VexPackedOp::Vpcmpeqq => "vpcmpeqq",
            VexPackedOp::Vpcmpgtb => "vpcmpgtb",
            VexPackedOp::Vpcmpgtw => "vpcmpgtw",
            VexPackedOp::Vpcmpgtd => "vpcmpgtd",
            VexPackedOp::Vpcmpgtq => "vpcmpgtq",
            VexPackedOp::Vpshufb => "vpshufb",
            VexPackedOp::Vpaddb => "vpaddb",
            VexPackedOp::Vpaddw => "vpaddw",
            VexPackedOp::Vpaddd => "vpaddd",
            VexPackedOp::Vpaddq => "vpaddq",
            VexPackedOp::Vpsubb => "vpsubb",
            VexPackedOp::Vpsubw => "vpsubw",
            VexPackedOp::Vpsubd => "vpsubd",
            VexPackedOp::Vpsubq => "vpsubq",
            VexPackedOp::Vpaddsb => "vpaddsb",
            VexPackedOp::Vpaddsw => "vpaddsw",
            VexPackedOp::Vpaddusb => "vpaddusb",
            VexPackedOp::Vpaddusw => "vpaddusw",
            VexPackedOp::Vpsubsb => "vpsubsb",
            VexPackedOp::Vpsubsw => "vpsubsw",
            VexPackedOp::Vpsubusb => "vpsubusb",
            VexPackedOp::Vpsubusw => "vpsubusw",
            VexPackedOp::Vpmullw => "vpmullw",
            VexPackedOp::Vpmulld => "vpmulld",
            VexPackedOp::Vpmulhw => "vpmulhw",
            VexPackedOp::Vpmulhuw => "vpmulhuw",
            VexPackedOp::Vpmuludq => "vpmuludq",
            VexPackedOp::Vpminsb => "vpminsb",
            VexPackedOp::Vpmaxsb => "vpmaxsb",
            VexPackedOp::Vpminub => "vpminub",
            VexPackedOp::Vpmaxub => "vpmaxub",
            VexPackedOp::Vpminsw => "vpminsw",
            VexPackedOp::Vpmaxsw => "vpmaxsw",
            VexPackedOp::Vpminuw => "vpminuw",
            VexPackedOp::Vpmaxuw => "vpmaxuw",
            VexPackedOp::Vpminsd => "vpminsd",
            VexPackedOp::Vpmaxsd => "vpmaxsd",
            VexPackedOp::Vpminud => "vpminud",
            VexPackedOp::Vpmaxud => "vpmaxud",
            VexPackedOp::Vpavgb => "vpavgb",
            VexPackedOp::Vpavgw => "vpavgw",
            VexPackedOp::Vpacksswb => "vpacksswb",
            VexPackedOp::Vpackssdw => "vpackssdw",
            VexPackedOp::Vpackuswb => "vpackuswb",
            VexPackedOp::Vpackusdw => "vpackusdw",
            VexPackedOp::Vpunpcklbw => "vpunpcklbw",
            VexPackedOp::Vpunpcklwd => "vpunpcklwd",
            VexPackedOp::Vpunpckldq => "vpunpckldq",
            VexPackedOp::Vpunpcklqdq => "vpunpcklqdq",
            VexPackedOp::Vpunpckhbw => "vpunpckhbw",
            VexPackedOp::Vpunpckhwd => "vpunpckhwd",
            VexPackedOp::Vpunpckhdq => "vpunpckhdq",
            VexPackedOp::Vpunpckhqdq => "vpunpckhqdq",
            VexPackedOp::Vpmaddwd => "vpmaddwd",
            VexPackedOp::Vpmaddubsw => "vpmaddubsw",
            VexPackedOp::Vpsadbw => "vpsadbw",
            VexPackedOp::Vpsllw => "vpsllw",
            VexPackedOp::Vpslld => "vpslld",
            VexPackedOp::Vpsllq => "vpsllq",
            VexPackedOp::Vpsrlw => "vpsrlw",
            VexPackedOp::Vpsrld => "vpsrld",
            VexPackedOp::Vpsrlq => "vpsrlq",
            VexPackedOp::Vpsraw => "vpsraw",
            VexPackedOp::Vpsrad => "vpsrad",
            VexPackedOp::Vaddps => "vaddps",
            VexPackedOp::Vaddpd => "vaddpd",
            VexPackedOp::Vsubps => "vsubps",
            VexPackedOp::Vsubpd => "vsubpd",
            VexPackedOp::Vmulps => "vmulps",
            VexPackedOp::Vmulpd => "vmulpd",
            VexPackedOp::Vdivps => "vdivps",
            VexPackedOp::Vdivpd => "vdivpd",
            VexPackedOp::Vminps => "vminps",
            VexPackedOp::Vminpd => "vminpd",
            VexPackedOp::Vmaxps => "vmaxps",
            VexPackedOp::Vmaxpd => "vmaxpd",
        }
    }
}

pub const VEX_PACKED_OPS: [VexPackedOp; 83] = [
    VexPackedOp::Vpand,
    VexPackedOp::Vpor,
    VexPackedOp::Vpxor,
    VexPackedOp::Vpandn,
    VexPackedOp::Vpcmpeqb,
    VexPackedOp::Vpcmpeqw,
    VexPackedOp::Vpcmpeqd,
    VexPackedOp::Vpcmpeqq,
    VexPackedOp::Vpcmpgtb,
    VexPackedOp::Vpcmpgtw,
    VexPackedOp::Vpcmpgtd,
    VexPackedOp::Vpcmpgtq,
    VexPackedOp::Vpshufb,
    VexPackedOp::Vpaddb,
    VexPackedOp::Vpaddw,
    VexPackedOp::Vpaddd,
    VexPackedOp::Vpaddq,
    VexPackedOp::Vpsubb,
    VexPackedOp::Vpsubw,
    VexPackedOp::Vpsubd,
    VexPackedOp::Vpsubq,
    VexPackedOp::Vpaddsb,
    VexPackedOp::Vpaddsw,
    VexPackedOp::Vpaddusb,
    VexPackedOp::Vpaddusw,
    VexPackedOp::Vpsubsb,
    VexPackedOp::Vpsubsw,
    VexPackedOp::Vpsubusb,
    VexPackedOp::Vpsubusw,
    VexPackedOp::Vpmullw,
    VexPackedOp::Vpmulld,
    VexPackedOp::Vpmulhw,
    VexPackedOp::Vpmulhuw,
    VexPackedOp::Vpmuludq,
    VexPackedOp::Vpminsb,
    VexPackedOp::Vpmaxsb,
    VexPackedOp::Vpminub,
    VexPackedOp::Vpmaxub,
    VexPackedOp::Vpminsw,
    VexPackedOp::Vpmaxsw,
    VexPackedOp::Vpminuw,
    VexPackedOp::Vpmaxuw,
    VexPackedOp::Vpminsd,
    VexPackedOp::Vpmaxsd,
    VexPackedOp::Vpminud,
    VexPackedOp::Vpmaxud,
    VexPackedOp::Vpavgb,
    VexPackedOp::Vpavgw,
    VexPackedOp::Vpacksswb,
    VexPackedOp::Vpackssdw,
    VexPackedOp::Vpackuswb,
    VexPackedOp::Vpackusdw,
    VexPackedOp::Vpunpcklbw,
    VexPackedOp::Vpunpcklwd,
    VexPackedOp::Vpunpckldq,
    VexPackedOp::Vpunpcklqdq,
    VexPackedOp::Vpunpckhbw,
    VexPackedOp::Vpunpckhwd,
    VexPackedOp::Vpunpckhdq,
    VexPackedOp::Vpunpckhqdq,
    VexPackedOp::Vpmaddwd,
    VexPackedOp::Vpmaddubsw,
    VexPackedOp::Vpsadbw,
    VexPackedOp::Vpsllw,
    VexPackedOp::Vpslld,
    VexPackedOp::Vpsllq,
    VexPackedOp::Vpsrlw,
    VexPackedOp::Vpsrld,
    VexPackedOp::Vpsrlq,
    VexPackedOp::Vpsraw,
    VexPackedOp::Vpsrad,
    VexPackedOp::Vaddps,
    VexPackedOp::Vaddpd,
    VexPackedOp::Vsubps,
    VexPackedOp::Vsubpd,
    VexPackedOp::Vmulps,
    VexPackedOp::Vmulpd,
    VexPackedOp::Vdivps,
    VexPackedOp::Vdivpd,
    VexPackedOp::Vminps,
    VexPackedOp::Vminpd,
    VexPackedOp::Vmaxps,
    VexPackedOp::Vmaxpd,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexPackedImmOp {
    Vpalignr,
    Vperm2i128,
    Vpblendw,
    Vpblendd,
}

pub const VEX_PACKED_IMM_OPS: [VexPackedImmOp; 4] = [
    VexPackedImmOp::Vpalignr,
    VexPackedImmOp::Vperm2i128,
    VexPackedImmOp::Vpblendw,
    VexPackedImmOp::Vpblendd,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexShuffleImmOp {
    Vpshufd,
    Vpshuflw,
    Vpshufhw,
    Vpermq,
}

pub const VEX_SHUFFLE_IMM_OPS: [VexShuffleImmOp; 4] = [
    VexShuffleImmOp::Vpshufd,
    VexShuffleImmOp::Vpshuflw,
    VexShuffleImmOp::Vpshufhw,
    VexShuffleImmOp::Vpermq,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VexShiftImmOp {
    Vpsllw,
    Vpslld,
    Vpsllq,
    Vpsrlw,
    Vpsrld,
    Vpsrlq,
    Vpsraw,
    Vpsrad,
    Vpslldq,
    Vpsrldq,
}

pub const VEX_SHIFT_IMM_OPS: [VexShiftImmOp; 10] = [
    VexShiftImmOp::Vpsllw,
    VexShiftImmOp::Vpslld,
    VexShiftImmOp::Vpsllq,
    VexShiftImmOp::Vpsrlw,
    VexShiftImmOp::Vpsrld,
    VexShiftImmOp::Vpsrlq,
    VexShiftImmOp::Vpsraw,
    VexShiftImmOp::Vpsrad,
    VexShiftImmOp::Vpslldq,
    VexShiftImmOp::Vpsrldq,
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EvexWidth {
    W128,
    W256,
    W512,
}

pub const EVEX_WIDTHS: [EvexWidth; 3] = [EvexWidth::W128, EvexWidth::W256, EvexWidth::W512];

impl EvexWidth {
    pub fn ll(self) -> u8 {
        match self {
            EvexWidth::W128 => 0,
            EvexWidth::W256 => 1,
            EvexWidth::W512 => 2,
        }
    }

    pub fn bytes(self) -> i32 {
        match self {
            EvexWidth::W128 => 16,
            EvexWidth::W256 => 32,
            EvexWidth::W512 => 64,
        }
    }

    pub fn reg_prefix(self) -> &'static str {
        match self {
            EvexWidth::W128 => "xmm",
            EvexWidth::W256 => "ymm",
            EvexWidth::W512 => "zmm",
        }
    }

    pub fn mem_size(self) -> &'static str {
        match self {
            EvexWidth::W128 => "xmmword ptr",
            EvexWidth::W256 => "ymmword ptr",
            EvexWidth::W512 => "zmmword ptr",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EvexPackedOp {
    Vpaddb,
    Vpaddw,
    Vpaddd,
    Vpaddq,
    Vpsubb,
    Vpsubw,
    Vpsubd,
    Vpsubq,
    Vpmulld,
    Vpandd,
    Vpord,
    Vpxord,
    Vpshufb,
    Vaddps,
    Vsubps,
    Vmulps,
    Vdivps,
    Vminps,
    Vmaxps,
    Vaddpd,
    Vsubpd,
    Vmulpd,
    Vdivpd,
    Vminpd,
    Vmaxpd,
    Vprolvq,
    Vpunpcklqdq,
    Vpunpckhqdq,
}

pub const EVEX_PACKED_OPS: [EvexPackedOp; 28] = [
    EvexPackedOp::Vpaddb,
    EvexPackedOp::Vpaddw,
    EvexPackedOp::Vpaddd,
    EvexPackedOp::Vpaddq,
    EvexPackedOp::Vpsubb,
    EvexPackedOp::Vpsubw,
    EvexPackedOp::Vpsubd,
    EvexPackedOp::Vpsubq,
    EvexPackedOp::Vpmulld,
    EvexPackedOp::Vpandd,
    EvexPackedOp::Vpord,
    EvexPackedOp::Vpxord,
    EvexPackedOp::Vpshufb,
    EvexPackedOp::Vaddps,
    EvexPackedOp::Vsubps,
    EvexPackedOp::Vmulps,
    EvexPackedOp::Vdivps,
    EvexPackedOp::Vminps,
    EvexPackedOp::Vmaxps,
    EvexPackedOp::Vaddpd,
    EvexPackedOp::Vsubpd,
    EvexPackedOp::Vmulpd,
    EvexPackedOp::Vdivpd,
    EvexPackedOp::Vminpd,
    EvexPackedOp::Vmaxpd,
    EvexPackedOp::Vprolvq,
    EvexPackedOp::Vpunpcklqdq,
    EvexPackedOp::Vpunpckhqdq,
];

impl EvexPackedOp {
    pub fn encoding(self) -> (u8, u8, bool, u8) {
        match self {
            EvexPackedOp::Vpaddb => (1, 1, false, 0xfc),
            EvexPackedOp::Vpaddw => (1, 1, false, 0xfd),
            EvexPackedOp::Vpaddd => (1, 1, false, 0xfe),
            EvexPackedOp::Vpaddq => (1, 1, true, 0xd4),
            EvexPackedOp::Vpsubb => (1, 1, false, 0xf8),
            EvexPackedOp::Vpsubw => (1, 1, false, 0xf9),
            EvexPackedOp::Vpsubd => (1, 1, false, 0xfa),
            EvexPackedOp::Vpsubq => (1, 1, true, 0xfb),
            EvexPackedOp::Vpmulld => (2, 1, false, 0x40),
            EvexPackedOp::Vpandd => (1, 1, false, 0xdb),
            EvexPackedOp::Vpord => (1, 1, false, 0xeb),
            EvexPackedOp::Vpxord => (1, 1, false, 0xef),
            EvexPackedOp::Vpshufb => (2, 1, false, 0x00),
            EvexPackedOp::Vaddps => (1, 0, false, 0x58),
            EvexPackedOp::Vsubps => (1, 0, false, 0x5c),
            EvexPackedOp::Vmulps => (1, 0, false, 0x59),
            EvexPackedOp::Vdivps => (1, 0, false, 0x5e),
            EvexPackedOp::Vminps => (1, 0, false, 0x5d),
            EvexPackedOp::Vmaxps => (1, 0, false, 0x5f),
            EvexPackedOp::Vaddpd => (1, 1, true, 0x58),
            EvexPackedOp::Vsubpd => (1, 1, true, 0x5c),
            EvexPackedOp::Vmulpd => (1, 1, true, 0x59),
            EvexPackedOp::Vdivpd => (1, 1, true, 0x5e),
            EvexPackedOp::Vminpd => (1, 1, true, 0x5d),
            EvexPackedOp::Vmaxpd => (1, 1, true, 0x5f),
            EvexPackedOp::Vprolvq => (2, 1, true, 0x15),
            EvexPackedOp::Vpunpcklqdq => (1, 1, true, 0x6c),
            EvexPackedOp::Vpunpckhqdq => (1, 1, true, 0x6d),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            EvexPackedOp::Vpaddb => "vpaddb",
            EvexPackedOp::Vpaddw => "vpaddw",
            EvexPackedOp::Vpaddd => "vpaddd",
            EvexPackedOp::Vpaddq => "vpaddq",
            EvexPackedOp::Vpsubb => "vpsubb",
            EvexPackedOp::Vpsubw => "vpsubw",
            EvexPackedOp::Vpsubd => "vpsubd",
            EvexPackedOp::Vpsubq => "vpsubq",
            EvexPackedOp::Vpmulld => "vpmulld",
            EvexPackedOp::Vpandd => "vpandd",
            EvexPackedOp::Vpord => "vpord",
            EvexPackedOp::Vpxord => "vpxord",
            EvexPackedOp::Vpshufb => "vpshufb",
            EvexPackedOp::Vaddps => "vaddps",
            EvexPackedOp::Vsubps => "vsubps",
            EvexPackedOp::Vmulps => "vmulps",
            EvexPackedOp::Vdivps => "vdivps",
            EvexPackedOp::Vminps => "vminps",
            EvexPackedOp::Vmaxps => "vmaxps",
            EvexPackedOp::Vaddpd => "vaddpd",
            EvexPackedOp::Vsubpd => "vsubpd",
            EvexPackedOp::Vmulpd => "vmulpd",
            EvexPackedOp::Vdivpd => "vdivpd",
            EvexPackedOp::Vminpd => "vminpd",
            EvexPackedOp::Vmaxpd => "vmaxpd",
            EvexPackedOp::Vprolvq => "vprolvq",
            EvexPackedOp::Vpunpcklqdq => "vpunpcklqdq",
            EvexPackedOp::Vpunpckhqdq => "vpunpckhqdq",
        }
    }

    pub fn from_vex(op: VexPackedOp) -> Option<EvexPackedOp> {
        match op {
            VexPackedOp::Vpaddb => Some(EvexPackedOp::Vpaddb),
            VexPackedOp::Vpaddw => Some(EvexPackedOp::Vpaddw),
            VexPackedOp::Vpaddd => Some(EvexPackedOp::Vpaddd),
            VexPackedOp::Vpaddq => Some(EvexPackedOp::Vpaddq),
            VexPackedOp::Vpsubb => Some(EvexPackedOp::Vpsubb),
            VexPackedOp::Vpsubw => Some(EvexPackedOp::Vpsubw),
            VexPackedOp::Vpsubd => Some(EvexPackedOp::Vpsubd),
            VexPackedOp::Vpsubq => Some(EvexPackedOp::Vpsubq),
            VexPackedOp::Vpmulld => Some(EvexPackedOp::Vpmulld),
            VexPackedOp::Vpand => Some(EvexPackedOp::Vpandd),
            VexPackedOp::Vpor => Some(EvexPackedOp::Vpord),
            VexPackedOp::Vpxor => Some(EvexPackedOp::Vpxord),
            VexPackedOp::Vpshufb => Some(EvexPackedOp::Vpshufb),
            VexPackedOp::Vaddps => Some(EvexPackedOp::Vaddps),
            VexPackedOp::Vsubps => Some(EvexPackedOp::Vsubps),
            VexPackedOp::Vmulps => Some(EvexPackedOp::Vmulps),
            VexPackedOp::Vdivps => Some(EvexPackedOp::Vdivps),
            VexPackedOp::Vminps => Some(EvexPackedOp::Vminps),
            VexPackedOp::Vmaxps => Some(EvexPackedOp::Vmaxps),
            VexPackedOp::Vaddpd => Some(EvexPackedOp::Vaddpd),
            VexPackedOp::Vsubpd => Some(EvexPackedOp::Vsubpd),
            VexPackedOp::Vmulpd => Some(EvexPackedOp::Vmulpd),
            VexPackedOp::Vdivpd => Some(EvexPackedOp::Vdivpd),
            VexPackedOp::Vminpd => Some(EvexPackedOp::Vminpd),
            VexPackedOp::Vmaxpd => Some(EvexPackedOp::Vmaxpd),
            VexPackedOp::Vpunpcklqdq => Some(EvexPackedOp::Vpunpcklqdq),
            VexPackedOp::Vpunpckhqdq => Some(EvexPackedOp::Vpunpckhqdq),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EvexCmpMaskOp {
    Vpcmpeqb,
    Vptestmb,
    Vptestnmb,
}

pub const EVEX_CMP_MASK_OPS: [EvexCmpMaskOp; 3] = [EvexCmpMaskOp::Vpcmpeqb, EvexCmpMaskOp::Vptestmb, EvexCmpMaskOp::Vptestnmb];

impl EvexCmpMaskOp {
    pub fn encoding(self) -> (u8, u8, bool, u8) {
        match self {
            EvexCmpMaskOp::Vpcmpeqb => (1, 1, false, 0x74),
            EvexCmpMaskOp::Vptestmb => (2, 1, false, 0x26),
            EvexCmpMaskOp::Vptestnmb => (2, 2, false, 0x26),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            EvexCmpMaskOp::Vpcmpeqb => "vpcmpeqb",
            EvexCmpMaskOp::Vptestmb => "vptestmb",
            EvexCmpMaskOp::Vptestnmb => "vptestnmb",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EvexIfmaOp {
    Vpmadd52luq,
    Vpmadd52huq,
}

pub const EVEX_IFMA_OPS: [EvexIfmaOp; 2] = [EvexIfmaOp::Vpmadd52luq, EvexIfmaOp::Vpmadd52huq];

impl EvexIfmaOp {
    pub fn opcode(self) -> u8 {
        match self {
            EvexIfmaOp::Vpmadd52luq => 0xb4,
            EvexIfmaOp::Vpmadd52huq => 0xb5,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            EvexIfmaOp::Vpmadd52luq => "vpmadd52luq",
            EvexIfmaOp::Vpmadd52huq => "vpmadd52huq",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum DoubleShiftOp {
    Shld,
    Shrd,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SseOp {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
    Sqrt,
}

pub const SSE_OPS: [SseOp; 7] = [SseOp::Add, SseOp::Sub, SseOp::Mul, SseOp::Div, SseOp::Min, SseOp::Max, SseOp::Sqrt];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LogicOp {
    And,
    Andn,
    Or,
    Xor,
}

pub const LOGIC_OPS: [LogicOp; 4] = [LogicOp::And, LogicOp::Andn, LogicOp::Or, LogicOp::Xor];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ExtendFrom {
    W8,
    W16,
    W32,
}

impl ExtendFrom {
    pub fn width(self) -> Width {
        match self {
            ExtendFrom::W8 => Width::W8,
            ExtendFrom::W16 => Width::W16,
            ExtendFrom::W32 => Width::W32,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Inst {
    AluRR {
        op: AluOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    AluRI {
        op: AluOp,
        width: Width,
        dst: Gpr,
        imm: i32,
    },
    AluRM {
        op: AluOp,
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    AluMR {
        op: AluOp,
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    AluMI {
        op: AluOp,
        width: Width,
        dst: Mem,
        imm: i32,
    },
    LockAluMR {
        op: AluOp,
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    TestRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    TestRI {
        width: Width,
        dst: Gpr,
        imm: i32,
    },
    TestMI {
        width: Width,
        dst: Mem,
        imm: i32,
    },
    TestMR {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    BtRI {
        width: Width,
        dst: Gpr,
        bit: u8,
    },
    BtRR {
        width: Width,
        dst: Gpr,
        bit: Gpr,
    },
    BitRI {
        op: BitImmOp,
        width: Width,
        dst: Gpr,
        bit: u8,
    },
    MovRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovRI {
        width: Width,
        dst: Gpr,
        imm: i64,
    },
    Load {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    Store {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    StoreI {
        width: Width,
        dst: Mem,
        imm: i32,
    },
    MovzxRR {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovzxRM {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Mem,
    },
    MovsxRR {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Gpr,
    },
    MovsxRM {
        from: ExtendFrom,
        to: Width,
        dst: Gpr,
        src: Mem,
    },
    Lea {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    ShiftRI {
        op: ShiftOp,
        width: Width,
        dst: Gpr,
        amount: u8,
    },
    ShiftRCl {
        op: ShiftOp,
        width: Width,
        dst: Gpr,
    },
    DoubleShiftRI {
        op: DoubleShiftOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
        amount: u8,
    },
    DoubleShiftRCl {
        op: DoubleShiftOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    Unary {
        op: UnaryOp,
        width: Width,
        dst: Gpr,
    },
    Inc {
        width: Width,
        dst: Gpr,
    },
    Dec {
        width: Width,
        dst: Gpr,
    },
    IncM {
        width: Width,
        dst: Mem,
    },
    DecM {
        width: Width,
        dst: Mem,
    },
    PrefetchT0 {
        src: Mem,
    },
    ImulRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    ImulRM {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    ImulRRI {
        width: Width,
        dst: Gpr,
        src: Gpr,
        imm: i32,
    },
    ImulRMI {
        width: Width,
        dst: Gpr,
        src: Mem,
        imm: i32,
    },
    SignExtendAccumulator {
        width: Width,
    },
    Setcc {
        cond: Cond,
        dst: Gpr,
    },
    CmovRR {
        cond: Cond,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    CmovRM {
        cond: Cond,
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    BitCount {
        op: BitCountOp,
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    AndnRR {
        width: Width,
        dst: Gpr,
        src1: Gpr,
        src2: Gpr,
    },
    AndnRM {
        width: Width,
        dst: Gpr,
        src1: Gpr,
        src2: Mem,
    },
    RorxRI {
        width: Width,
        dst: Gpr,
        src: Gpr,
        amount: u8,
    },
    RorxMI {
        width: Width,
        dst: Gpr,
        src: Mem,
        amount: u8,
    },
    MulxRR {
        width: Width,
        dst_hi: Gpr,
        dst_lo: Gpr,
        src: Gpr,
    },
    MulxRM {
        width: Width,
        dst_hi: Gpr,
        dst_lo: Gpr,
        src: Mem,
    },
    AdcxRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    AdcxRM {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    AdoxRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    AdoxRM {
        width: Width,
        dst: Gpr,
        src: Mem,
    },
    Bswap {
        width: Width,
        dst: Gpr,
    },
    Push {
        src: Gpr,
    },
    Pop {
        dst: Gpr,
    },
    PushM {
        src: Mem,
    },
    PopM {
        dst: Mem,
    },
    XchgRR {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    XchgMR {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    LockXadd {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    LockCmpxchg {
        width: Width,
        dst: Mem,
        src: Gpr,
    },
    Mfence,
    Jmp {
        target: Label,
    },
    JmpSym {
        target: Symbol,
    },
    Jcc {
        cond: Cond,
        target: Label,
    },
    JmpR {
        target: Gpr,
    },
    JmpM {
        target: Mem,
    },
    Call {
        target: Symbol,
    },
    CallR {
        target: Gpr,
    },
    CallM {
        target: Mem,
    },
    Ret,
    Ud2,
    Int3,
    Nop,
    RepMovsb,
    RepStosb,
    Std,
    Cld,
    LockCmpxchg16b {
        dst: Mem,
    },
    Packed {
        op: crate::packed::PackedOp,
        dst: Xmm,
        src: Xmm,
    },
    PackedRM {
        op: crate::packed::PackedOp,
        dst: Xmm,
        src: Mem,
    },
    PackedImm {
        op: crate::packed::PackedImmOp,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    PackedImmRM {
        op: crate::packed::PackedImmOp,
        dst: Xmm,
        src: Mem,
        imm: u8,
    },
    PackedShiftImm {
        op: crate::packed::PackedShiftOp,
        dst: Xmm,
        imm: u8,
    },
    Pextrw {
        dst: Gpr,
        src: Xmm,
        imm: u8,
    },
    Pinsrw {
        dst: Xmm,
        src: Gpr,
        imm: u8,
    },
    Pextr {
        width: Width,
        dst: Gpr,
        src: Xmm,
        imm: u8,
    },
    Pinsr {
        width: Width,
        dst: Xmm,
        src: Gpr,
        imm: u8,
    },
    Movmsk {
        op: crate::packed::MovmskOp,
        dst: Gpr,
        src: Xmm,
    },
    Crc32 {
        width: Width,
        dst: Gpr,
        src: Gpr,
    },
    TlsGd {
        symbol: Symbol,
        get_addr: Symbol,
    },
    SseRR {
        op: SseOp,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
    RoundFloat {
        precision: Precision,
        dst: Xmm,
        src: Xmm,
        mode: u8,
    },
    RoundPacked {
        precision: Precision,
        dst: Xmm,
        src: Xmm,
        mode: u8,
    },
    CvtFloatToIntRound {
        width: Width,
        precision: Precision,
        dst: Gpr,
        src: Xmm,
    },
    CvtPackedFloatToInt {
        precision: Precision,
        truncate: bool,
        dst: Xmm,
        src: Xmm,
    },
    VexVarShift {
        op: VexVarShiftOp,
        wide: bool,
        dst: Xmm,
        src: Xmm,
        count: Xmm,
    },
    VexFma {
        kind: VexFmaKind,
        wide: bool,
        precision: Precision,
        scalar: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
    },
    VexFmaMem {
        kind: VexFmaKind,
        wide: bool,
        precision: Precision,
        scalar: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
    },
    VexLoadYmm {
        dst: Xmm,
        src: Mem,
    },
    VexStoreYmm {
        dst: Mem,
        src: Xmm,
    },
    VexLoadDquYmm {
        dst: Xmm,
        src: Mem,
    },
    VexStoreDquYmm {
        dst: Mem,
        src: Xmm,
    },
    VexLoadDqaYmm {
        dst: Xmm,
        src: Mem,
    },
    VexStoreDqaYmm {
        dst: Mem,
        src: Xmm,
    },
    VexLoadXmm {
        dst: Xmm,
        src: Mem,
    },
    VexStoreXmm {
        dst: Mem,
        src: Xmm,
    },
    VexMovYmm {
        dst: Xmm,
        src: Xmm,
    },
    VexMovToXmm {
        width: Width,
        dst: Xmm,
        src: Gpr,
    },
    VexMovFromXmm {
        width: Width,
        dst: Gpr,
        src: Xmm,
    },
    VexBroadcast {
        op: VexBroadcastOp,
        wide: bool,
        dst: Xmm,
        src: Xmm,
    },
    VexBroadcastI128 {
        dst: Xmm,
        src: Mem,
    },
    VexInsertI128 {
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    VexExtractI128 {
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    VexPackedRR {
        op: VexPackedOp,
        wide: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
    },
    VexPackedRM {
        op: VexPackedOp,
        wide: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
    },
    VexPackedImmRR {
        op: VexPackedImmOp,
        wide: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    VexPackedImmRM {
        op: VexPackedImmOp,
        wide: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
        imm: u8,
    },
    VexShuffleImm {
        op: VexShuffleImmOp,
        wide: bool,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    VexShuffleImmRM {
        op: VexShuffleImmOp,
        wide: bool,
        dst: Xmm,
        src: Mem,
        imm: u8,
    },
    VexShiftImm {
        op: VexShiftImmOp,
        wide: bool,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    VexPblendvb {
        wide: bool,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        mask: Xmm,
    },
    VexMovmsk {
        op: crate::packed::MovmskOp,
        wide: bool,
        dst: Gpr,
        src: Xmm,
    },
    VexPtest {
        wide: bool,
        a: Xmm,
        b: Xmm,
    },
    EvexLoadZmm {
        dst: Xmm,
        src: Mem,
        fp: bool,
    },
    EvexStoreZmm {
        dst: Mem,
        src: Xmm,
        fp: bool,
    },
    EvexMovZmm {
        dst: Xmm,
        src: Xmm,
    },
    EvexMovXmm {
        dst: Xmm,
        src: Xmm,
    },
    EvexLoadXmm {
        dst: Xmm,
        src: Mem,
    },
    EvexStoreXmm {
        dst: Mem,
        src: Xmm,
    },
    EvexMovqLoad {
        dst: Xmm,
        src: Mem,
    },
    EvexMovqStore {
        dst: Mem,
        src: Xmm,
    },
    EvexMovqToXmm {
        dst: Xmm,
        src: Gpr,
    },
    EvexMovqFromXmm {
        dst: Gpr,
        src: Xmm,
    },
    EvexBroadcastI32x4 {
        dst: Xmm,
        src: Mem,
    },
    EvexBroadcastQFromGpr {
        dst: Xmm,
        src: Gpr,
    },
    EvexExtractI64x4 {
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    EvexInsertI64x4 {
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    EvexPackedRR {
        op: EvexPackedOp,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
    },
    EvexPackedRM {
        op: EvexPackedOp,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
    },
    EvexRotateImm {
        right: bool,
        qword: bool,
        width: EvexWidth,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    EvexShiftImm {
        op: VexShiftImmOp,
        width: EvexWidth,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    EvexShuffleImm {
        op: VexShuffleImmOp,
        width: EvexWidth,
        dst: Xmm,
        src: Xmm,
        imm: u8,
    },
    EvexAlignD {
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    EvexShufpd {
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    EvexFma {
        kind: VexFmaKind,
        width: EvexWidth,
        precision: Precision,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
    },
    EvexFmaMem {
        kind: VexFmaKind,
        width: EvexWidth,
        precision: Precision,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
    },
    EvexTernlogRR {
        qword: bool,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    EvexTernlogRM {
        qword: bool,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
        imm: u8,
    },
    EvexCmpMaskRR {
        op: EvexCmpMaskOp,
        width: EvexWidth,
        dst_k: u8,
        src1: Xmm,
        src2: Xmm,
    },
    EvexCmpMaskRM {
        op: EvexCmpMaskOp,
        width: EvexWidth,
        dst_k: u8,
        src1: Xmm,
        src2: Mem,
    },
    EvexCmpImmRR {
        unsigned: bool,
        width: EvexWidth,
        dst_k: u8,
        src1: Xmm,
        src2: Xmm,
        imm: u8,
    },
    EvexCmpImmRM {
        unsigned: bool,
        width: EvexWidth,
        dst_k: u8,
        src1: Xmm,
        src2: Mem,
        imm: u8,
    },
    EvexIfmaRR {
        op: EvexIfmaOp,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Xmm,
    },
    EvexIfmaRM {
        op: EvexIfmaOp,
        width: EvexWidth,
        dst: Xmm,
        src1: Xmm,
        src2: Mem,
    },
    KmovQFromK {
        dst: Gpr,
        src_k: u8,
    },
    KortestQ {
        a_k: u8,
        b_k: u8,
    },
    Vzeroupper,
    SseRM {
        op: SseOp,
        precision: Precision,
        dst: Xmm,
        src: Mem,
    },
    MovapsRR {
        dst: Xmm,
        src: Xmm,
    },
    LoadScalar {
        precision: Precision,
        dst: Xmm,
        src: Mem,
    },
    StoreScalar {
        precision: Precision,
        dst: Mem,
        src: Xmm,
    },
    LoadVector {
        dst: Xmm,
        src: Mem,
    },
    StoreVector {
        dst: Mem,
        src: Xmm,
    },
    MovToXmm {
        width: Width,
        dst: Xmm,
        src: Gpr,
    },
    MovFromXmm {
        width: Width,
        dst: Gpr,
        src: Xmm,
    },
    Ucomi {
        precision: Precision,
        left: Xmm,
        right: Xmm,
    },
    UcomiRM {
        precision: Precision,
        left: Xmm,
        right: Mem,
    },
    CvtIntToFloat {
        width: Width,
        precision: Precision,
        dst: Xmm,
        src: Gpr,
    },
    CvtFloatToInt {
        width: Width,
        precision: Precision,
        dst: Gpr,
        src: Xmm,
    },
    CvtFloatToFloat {
        from: Precision,
        dst: Xmm,
        src: Xmm,
    },
    Logic {
        op: LogicOp,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
    Pxor {
        dst: Xmm,
        src: Xmm,
    },
    Punpcklqdq {
        dst: Xmm,
        src: Xmm,
    },
    Movhlps {
        dst: Xmm,
        src: Xmm,
    },
    CmpScalar {
        predicate: FloatPredicate,
        precision: Precision,
        dst: Xmm,
        src: Xmm,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatPredicate {
    Eq,
    Lt,
    Le,
    Unord,
    Neq,
    Nlt,
    Nle,
    Ord,
}

pub const FLOAT_PREDICATES: [FloatPredicate; 8] = [
    FloatPredicate::Eq,
    FloatPredicate::Lt,
    FloatPredicate::Le,
    FloatPredicate::Unord,
    FloatPredicate::Neq,
    FloatPredicate::Nlt,
    FloatPredicate::Nle,
    FloatPredicate::Ord,
];

impl FloatPredicate {
    pub fn code(self) -> u8 {
        self as u8
    }

    pub fn name(self) -> &'static str {
        const NAMES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];
        NAMES[self as usize]
    }
}

impl Inst {
    pub fn touches_ymm(&self) -> bool {
        matches!(
            *self,
            Inst::VexLoadYmm { .. }
                | Inst::VexStoreYmm { .. }
                | Inst::VexLoadDquYmm { .. }
                | Inst::VexStoreDquYmm { .. }
                | Inst::VexLoadDqaYmm { .. }
                | Inst::VexStoreDqaYmm { .. }
                | Inst::VexMovYmm { .. }
                | Inst::VexBroadcastI128 { .. }
                | Inst::VexInsertI128 { .. }
                | Inst::VexExtractI128 { .. }
                | Inst::VexVarShift { wide: true, .. }
                | Inst::VexFma { wide: true, .. }
                | Inst::VexFmaMem { wide: true, .. }
                | Inst::VexBroadcast { wide: true, .. }
                | Inst::VexPackedRR { wide: true, .. }
                | Inst::VexPackedRM { wide: true, .. }
                | Inst::VexPackedImmRR { wide: true, .. }
                | Inst::VexPackedImmRR {
                    op: VexPackedImmOp::Vperm2i128,
                    ..
                }
                | Inst::VexPackedImmRM { wide: true, .. }
                | Inst::VexPackedImmRM {
                    op: VexPackedImmOp::Vperm2i128,
                    ..
                }
                | Inst::VexShuffleImm { wide: true, .. }
                | Inst::VexShuffleImm {
                    op: VexShuffleImmOp::Vpermq,
                    ..
                }
                | Inst::VexShuffleImmRM { wide: true, .. }
                | Inst::VexShuffleImmRM {
                    op: VexShuffleImmOp::Vpermq,
                    ..
                }
                | Inst::VexShiftImm { wide: true, .. }
                | Inst::VexPblendvb { wide: true, .. }
                | Inst::VexMovmsk { wide: true, .. }
                | Inst::VexPtest { wide: true, .. }
                | Inst::EvexLoadZmm { .. }
                | Inst::EvexStoreZmm { .. }
                | Inst::EvexMovZmm { .. }
                | Inst::EvexBroadcastI32x4 { .. }
                | Inst::EvexBroadcastQFromGpr { .. }
                | Inst::EvexExtractI64x4 { .. }
                | Inst::EvexInsertI64x4 { .. }
                | Inst::EvexPackedRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexPackedRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexRotateImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexShiftImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexShuffleImm {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexAlignD {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexShufpd {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexFma {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexFmaMem {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexTernlogRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexTernlogRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexCmpMaskRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexCmpMaskRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexCmpImmRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexCmpImmRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexIfmaRR {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
                | Inst::EvexIfmaRM {
                    width: EvexWidth::W256 | EvexWidth::W512,
                    ..
                }
        )
    }
}
