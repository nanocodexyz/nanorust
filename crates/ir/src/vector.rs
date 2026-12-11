use crate::types::{Type, named_enum};

named_enum!(Lanes {
    I8x16 = "i8x16",
    I16x8 = "i16x8",
    I32x4 = "i32x4",
    I64x2 = "i64x2",
    F32x4 = "f32x4",
    F64x2 = "f64x2",
});

impl Lanes {
    pub fn lane(self) -> Type {
        match self {
            Lanes::I8x16 => Type::I8,
            Lanes::I16x8 => Type::I16,
            Lanes::I32x4 => Type::I32,
            Lanes::I64x2 => Type::I64,
            Lanes::F32x4 => Type::F32,
            Lanes::F64x2 => Type::F64,
        }
    }

    pub fn lane_bits(self) -> u32 {
        self.lane().bits()
    }

    pub fn count(self) -> u32 {
        128 / self.lane_bits()
    }

    pub fn is_float(self) -> bool {
        matches!(self, Lanes::F32x4 | Lanes::F64x2)
    }

    pub fn get(self, vector: u128, index: u32) -> u128 {
        assert!(index < self.count());
        let bits = self.lane_bits();
        (vector >> (index * bits)) & self.lane().mask()
    }

    pub fn set(self, vector: u128, index: u32, value: u128) -> u128 {
        assert!(index < self.count());
        let bits = self.lane_bits();
        let mask = self.lane().mask() << (index * bits);
        (vector & !mask) | ((value & self.lane().mask()) << (index * bits))
    }

    pub fn map2(self, a: u128, b: u128, f: impl Fn(u128, u128) -> u128) -> u128 {
        let mut out = 0u128;
        for index in 0..self.count() {
            out = self.set(out, index, f(self.get(a, index), self.get(b, index)));
        }
        out
    }
}

named_enum!(VectorOp {
    Add = "vadd",
    Sub = "vsub",
    Mul = "vmul",
    MinS = "vmin_s",
    MinU = "vmin_u",
    MaxS = "vmax_s",
    MaxU = "vmax_u",
    And = "vand",
    Or = "vor",
    Xor = "vxor",
    AndNot = "vandnot",
    CmpEq = "vcmpeq",
    CmpGtS = "vcmpgt_s",
    CmpLt = "vcmplt",
    CmpLe = "vcmple",
    CmpUnord = "vcmpunord",
    AvgU = "vavg_u",
    AddSatS = "vadd_sat_s",
    AddSatU = "vadd_sat_u",
    SubSatS = "vsub_sat_s",
    SubSatU = "vsub_sat_u",
    Div = "vdiv",
    FMin = "vfmin",
    FMax = "vfmax",
    UnpackLo = "vunpack_lo",
    UnpackHi = "vunpack_hi",
    PackS = "vpack_s",
    PackU = "vpack_u",
    MulHiS = "vmulhi_s",
    MulHiU = "vmulhi_u",
});

impl VectorOp {
    pub fn legal(self, lanes: Lanes) -> bool {
        let int = !lanes.is_float();
        let narrow = matches!(lanes, Lanes::I8x16 | Lanes::I16x8);
        match self {
            VectorOp::Add | VectorOp::Sub | VectorOp::Mul | VectorOp::And | VectorOp::Or | VectorOp::Xor | VectorOp::AndNot => true,
            VectorOp::CmpEq | VectorOp::UnpackLo | VectorOp::UnpackHi => true,
            VectorOp::MinS | VectorOp::MinU | VectorOp::MaxS | VectorOp::MaxU | VectorOp::CmpGtS => int,
            VectorOp::CmpLt | VectorOp::CmpLe | VectorOp::CmpUnord | VectorOp::Div | VectorOp::FMin | VectorOp::FMax => !int,
            VectorOp::AvgU | VectorOp::AddSatS | VectorOp::AddSatU | VectorOp::SubSatS | VectorOp::SubSatU => narrow,
            VectorOp::PackS | VectorOp::PackU => matches!(lanes, Lanes::I16x8 | Lanes::I32x4),
            VectorOp::MulHiS | VectorOp::MulHiU => lanes == Lanes::I16x8,
        }
    }

    pub fn eval(self, lanes: Lanes, a: u128, b: u128) -> u128 {
        assert!(self.legal(lanes));
        let ty = lanes.lane();
        let bits = lanes.lane_bits();
        let mask = ty.mask();
        let signed = |value: u128| ty.sign_extend(value);
        let all = |condition: bool| if condition { mask } else { 0 };
        let saturate_signed = |value: i128| -> u128 {
            let low = -(1i128 << (bits - 1));
            let high = (1i128 << (bits - 1)) - 1;
            (value.clamp(low, high) as u128) & mask
        };
        let saturate_unsigned = |value: i128| -> u128 { value.clamp(0, mask as i128) as u128 };
        if lanes.is_float() {
            return self.eval_float(lanes, a, b);
        }
        match self {
            VectorOp::Add => lanes.map2(a, b, |x, y| x.wrapping_add(y) & mask),
            VectorOp::Sub => lanes.map2(a, b, |x, y| x.wrapping_sub(y) & mask),
            VectorOp::Mul => lanes.map2(a, b, |x, y| x.wrapping_mul(y) & mask),
            VectorOp::MinS => lanes.map2(a, b, |x, y| if signed(x) <= signed(y) { x } else { y }),
            VectorOp::MinU => lanes.map2(a, b, |x, y| x.min(y)),
            VectorOp::MaxS => lanes.map2(a, b, |x, y| if signed(x) >= signed(y) { x } else { y }),
            VectorOp::MaxU => lanes.map2(a, b, |x, y| x.max(y)),
            VectorOp::And => a & b,
            VectorOp::Or => a | b,
            VectorOp::Xor => a ^ b,
            VectorOp::AndNot => !a & b,
            VectorOp::CmpEq => lanes.map2(a, b, |x, y| all(x == y)),
            VectorOp::CmpGtS => lanes.map2(a, b, |x, y| all(signed(x) > signed(y))),
            VectorOp::AvgU => lanes.map2(a, b, |x, y| (x + y + 1) >> 1),
            VectorOp::AddSatS => lanes.map2(a, b, |x, y| saturate_signed(signed(x) + signed(y))),
            VectorOp::AddSatU => lanes.map2(a, b, |x, y| saturate_unsigned(x as i128 + y as i128)),
            VectorOp::SubSatS => lanes.map2(a, b, |x, y| saturate_signed(signed(x) - signed(y))),
            VectorOp::SubSatU => lanes.map2(a, b, |x, y| saturate_unsigned(x as i128 - y as i128)),
            VectorOp::UnpackLo | VectorOp::UnpackHi => {
                let half = lanes.count() / 2;
                let base = if self == VectorOp::UnpackLo { 0 } else { half };
                let mut out = 0u128;
                for index in 0..half {
                    out = lanes.set(out, 2 * index, lanes.get(a, base + index));
                    out = lanes.set(out, 2 * index + 1, lanes.get(b, base + index));
                }
                out
            }
            VectorOp::PackS | VectorOp::PackU => {
                let narrow = if lanes == Lanes::I16x8 { Lanes::I8x16 } else { Lanes::I16x8 };
                let narrow_bits = narrow.lane_bits();
                let mut out = 0u128;
                for (part, source) in [a, b].into_iter().enumerate() {
                    for index in 0..lanes.count() {
                        let value = signed(lanes.get(source, index));
                        let packed = if self == VectorOp::PackS {
                            let low = -(1i128 << (narrow_bits - 1));
                            let high = (1i128 << (narrow_bits - 1)) - 1;
                            value.clamp(low, high) as u128
                        } else {
                            value.clamp(0, (1i128 << narrow_bits) - 1) as u128
                        };
                        out = narrow.set(out, part as u32 * lanes.count() + index, packed);
                    }
                }
                out
            }
            VectorOp::MulHiS => lanes.map2(a, b, |x, y| ((signed(x) * signed(y)) >> bits) as u128 & mask),
            VectorOp::MulHiU => lanes.map2(a, b, |x, y| (x * y) >> bits),
            _ => unreachable!("float operations are evaluated separately"),
        }
    }

    fn eval_float(self, lanes: Lanes, a: u128, b: u128) -> u128 {
        let single = lanes == Lanes::F32x4;
        let mask = lanes.lane().mask();
        let decode = |bits: u128| {
            if single {
                f64::from(f32::from_bits(bits as u32))
            } else {
                f64::from_bits(bits as u64)
            }
        };
        let encode = |value: f64| {
            if single {
                u128::from((value as f32).to_bits())
            } else {
                u128::from(value.to_bits())
            }
        };
        let float = |f: fn(f64, f64) -> f64| {
            move |x: u128, y: u128| {
                if single {
                    let (x, y) = (f32::from_bits(x as u32), f32::from_bits(y as u32));
                    u128::from((f(f64::from(x), f64::from(y)) as f32).to_bits())
                } else {
                    u128::from(f(f64::from_bits(x as u64), f64::from_bits(y as u64)).to_bits())
                }
            }
        };
        let all = |condition: bool| if condition { mask } else { 0 };
        let _ = encode;
        match self {
            VectorOp::Add => lanes.map2(a, b, float(|x, y| x + y)),
            VectorOp::Sub => lanes.map2(a, b, float(|x, y| x - y)),
            VectorOp::Mul => lanes.map2(a, b, float(|x, y| x * y)),
            VectorOp::Div => lanes.map2(a, b, float(|x, y| x / y)),
            VectorOp::FMin => lanes.map2(a, b, |x, y| if decode(x) < decode(y) { x } else { y }),
            VectorOp::FMax => lanes.map2(a, b, |x, y| if decode(x) > decode(y) { x } else { y }),
            VectorOp::And => a & b,
            VectorOp::Or => a | b,
            VectorOp::Xor => a ^ b,
            VectorOp::AndNot => !a & b,
            VectorOp::CmpEq => lanes.map2(a, b, |x, y| all(decode(x) == decode(y))),
            VectorOp::CmpLt => lanes.map2(a, b, |x, y| all(decode(x) < decode(y))),
            VectorOp::CmpLe => lanes.map2(a, b, |x, y| all(decode(x) <= decode(y))),
            VectorOp::CmpUnord => lanes.map2(a, b, |x, y| all(decode(x).is_nan() || decode(y).is_nan())),
            VectorOp::UnpackLo | VectorOp::UnpackHi => {
                let half = lanes.count() / 2;
                let base = if self == VectorOp::UnpackLo { 0 } else { half };
                let mut out = 0u128;
                for index in 0..half {
                    out = lanes.set(out, 2 * index, lanes.get(a, base + index));
                    out = lanes.set(out, 2 * index + 1, lanes.get(b, base + index));
                }
                out
            }
            _ => unreachable!("illegal float vector operation"),
        }
    }
}

named_enum!(VectorShiftOp {
    Shl = "vshl",
    ShrU = "vshr_u",
    ShrS = "vshr_s",
});

impl VectorShiftOp {
    pub fn legal(self, lanes: Lanes) -> bool {
        match self {
            VectorShiftOp::Shl | VectorShiftOp::ShrU => matches!(lanes, Lanes::I16x8 | Lanes::I32x4 | Lanes::I64x2),
            VectorShiftOp::ShrS => matches!(lanes, Lanes::I16x8 | Lanes::I32x4),
        }
    }

    pub fn eval(self, lanes: Lanes, vector: u128, amount: u128) -> u128 {
        assert!(self.legal(lanes));
        let bits = u128::from(lanes.lane_bits());
        let ty = lanes.lane();
        let mut out = 0u128;
        for index in 0..lanes.count() {
            let lane = lanes.get(vector, index);
            let value = match self {
                VectorShiftOp::Shl => {
                    if amount >= bits {
                        0
                    } else {
                        (lane << amount) & ty.mask()
                    }
                }
                VectorShiftOp::ShrU => {
                    if amount >= bits {
                        0
                    } else {
                        lane >> amount
                    }
                }
                VectorShiftOp::ShrS => (ty.sign_extend(lane) >> amount.min(bits - 1)) as u128 & ty.mask(),
            };
            out = lanes.set(out, index, value);
        }
        out
    }
}

named_enum!(ArmOp {
    Aese = "aese",
    Aesd = "aesd",
    Aesmc = "aesmc",
    Aesimc = "aesimc",
    Sha1c = "sha1c",
    Sha1p = "sha1p",
    Sha1m = "sha1m",
    Sha1h = "sha1h",
    Sha1su0 = "sha1su0",
    Sha1su1 = "sha1su1",
    Sha256h = "sha256h",
    Sha256h2 = "sha256h2",
    Sha256su0 = "sha256su0",
    Sha256su1 = "sha256su1",
    Sha512h = "sha512h",
    Sha512h2 = "sha512h2",
    Sha512su0 = "sha512su0",
    Sha512su1 = "sha512su1",
    Bcax = "bcax",
    Eor3 = "eor3",
    Rax1 = "rax1",
    Xar = "xar",
    Pmull8 = "pmull8",
    Pmull64 = "pmull64",
    Crc32b = "crc32b",
    Crc32h = "crc32h",
    Crc32w = "crc32w",
    Crc32x = "crc32x",
    Crc32cb = "crc32cb",
    Crc32ch = "crc32ch",
    Crc32cw = "crc32cw",
    Crc32cx = "crc32cx",
    Tbl1 = "tbl1",
    Sqdmulh16 = "sqdmulh16",
    Sqdmulh32 = "sqdmulh32",
    Umaxp8 = "umaxp8",
    Umaxp16 = "umaxp16",
    Umaxp32 = "umaxp32",
    Smaxp8 = "smaxp8",
    Smaxp16 = "smaxp16",
    Smaxp32 = "smaxp32",
    Uminp8 = "uminp8",
    Uminp16 = "uminp16",
    Uminp32 = "uminp32",
    Sminp8 = "sminp8",
    Sminp16 = "sminp16",
    Sminp32 = "sminp32",
    Umaxv8 = "umaxv8",
    Umaxv16 = "umaxv16",
    Umaxv32 = "umaxv32",
    Smaxv8 = "smaxv8",
    Smaxv16 = "smaxv16",
    Smaxv32 = "smaxv32",
    Uminv8 = "uminv8",
    Uminv16 = "uminv16",
    Uminv32 = "uminv32",
    Sminv8 = "sminv8",
    Sminv16 = "sminv16",
    Sminv32 = "sminv32",
    Uaddlv8 = "uaddlv8",
    Uaddlv16 = "uaddlv16",
    Uaddlv32 = "uaddlv32",
    Saddlv8 = "saddlv8",
    Saddlv16 = "saddlv16",
    Saddlv32 = "saddlv32",
    Uabd8 = "uabd8",
    Uabd16 = "uabd16",
    Uabd32 = "uabd32",
    Sabd8 = "sabd8",
    Sabd16 = "sabd16",
    Sabd32 = "sabd32",
    Uhadd8 = "uhadd8",
    Uhadd16 = "uhadd16",
    Uhadd32 = "uhadd32",
    Shadd8 = "shadd8",
    Shadd16 = "shadd16",
    Shadd32 = "shadd32",
    Rbit8 = "rbit8",
    Clz8 = "clz8",
    Clz16 = "clz16",
    Clz32 = "clz32",
    Fsqrt32 = "fsqrt32",
    Fsqrt64 = "fsqrt64",
    Fmla32 = "fmla32",
    Fmla64 = "fmla64",
    Shrn16 = "shrn16",
    Shrn32 = "shrn32",
    Shrn64 = "shrn64",
    Sli8 = "sli8",
    Sli16 = "sli16",
    Sli32 = "sli32",
    Sli64 = "sli64",
    Tbl2 = "tbl2",
    Tbl3 = "tbl3",
    Tbl4 = "tbl4",
    Tbx1 = "tbx1",
    Tbx2 = "tbx2",
    Tbx3 = "tbx3",
    Tbx4 = "tbx4",
    Uzp1_8 = "uzp1_8",
    Uzp1_16 = "uzp1_16",
    Uzp1_32 = "uzp1_32",
    Uzp1_64 = "uzp1_64",
    Uzp2_8 = "uzp2_8",
    Uzp2_16 = "uzp2_16",
    Uzp2_32 = "uzp2_32",
    Uzp2_64 = "uzp2_64",
    Zip1_8 = "zip1_8",
    Zip1_16 = "zip1_16",
    Zip1_32 = "zip1_32",
    Zip1_64 = "zip1_64",
    Zip2_8 = "zip2_8",
    Zip2_16 = "zip2_16",
    Zip2_32 = "zip2_32",
    Zip2_64 = "zip2_64",
    Sqxtn16 = "sqxtn16",
    Sqxtn32 = "sqxtn32",
    Sqxtn64 = "sqxtn64",
    Uqxtn16 = "uqxtn16",
    Uqxtn32 = "uqxtn32",
    Uqxtn64 = "uqxtn64",
    Sqxtun16 = "sqxtun16",
    Sqxtun32 = "sqxtun32",
    Sqxtun64 = "sqxtun64",
    Umull8 = "umull8",
    Umull16 = "umull16",
    Umull32 = "umull32",
    Smull8 = "smull8",
    Smull16 = "smull16",
    Smull32 = "smull32",
    Uaddlp8 = "uaddlp8",
    Uaddlp16 = "uaddlp16",
    Uaddlp32 = "uaddlp32",
    Saddlp8 = "saddlp8",
    Saddlp16 = "saddlp16",
    Saddlp32 = "saddlp32",
    Addv8 = "addv8",
    Addv16 = "addv16",
    Addv32 = "addv32",
    Fmaxnmv32 = "fmaxnmv32",
    Fminnmv32 = "fminnmv32",
    Fmaxv32 = "fmaxv32",
    Fminv32 = "fminv32",
});

impl ArmOp {
    pub fn arity(self) -> usize {
        match self {
            ArmOp::Aesmc
            | ArmOp::Aesimc
            | ArmOp::Sha1h
            | ArmOp::Rbit8
            | ArmOp::Clz8
            | ArmOp::Clz16
            | ArmOp::Clz32
            | ArmOp::Fsqrt32
            | ArmOp::Fsqrt64
            | ArmOp::Umaxv8
            | ArmOp::Umaxv16
            | ArmOp::Umaxv32
            | ArmOp::Smaxv8
            | ArmOp::Smaxv16
            | ArmOp::Smaxv32
            | ArmOp::Uminv8
            | ArmOp::Uminv16
            | ArmOp::Uminv32
            | ArmOp::Sminv8
            | ArmOp::Sminv16
            | ArmOp::Sminv32
            | ArmOp::Uaddlv8
            | ArmOp::Uaddlv16
            | ArmOp::Uaddlv32
            | ArmOp::Saddlv8
            | ArmOp::Saddlv16
            | ArmOp::Saddlv32
            | ArmOp::Sqxtn16
            | ArmOp::Sqxtn32
            | ArmOp::Sqxtn64
            | ArmOp::Uqxtn16
            | ArmOp::Uqxtn32
            | ArmOp::Uqxtn64
            | ArmOp::Sqxtun16
            | ArmOp::Sqxtun32
            | ArmOp::Sqxtun64
            | ArmOp::Uaddlp8
            | ArmOp::Uaddlp16
            | ArmOp::Uaddlp32
            | ArmOp::Saddlp8
            | ArmOp::Saddlp16
            | ArmOp::Saddlp32
            | ArmOp::Addv8
            | ArmOp::Addv16
            | ArmOp::Addv32
            | ArmOp::Fmaxnmv32
            | ArmOp::Fminnmv32
            | ArmOp::Fmaxv32
            | ArmOp::Fminv32 => 1,
            ArmOp::Sha1c
            | ArmOp::Sha1p
            | ArmOp::Sha1m
            | ArmOp::Sha1su0
            | ArmOp::Sha256h
            | ArmOp::Sha256h2
            | ArmOp::Sha256su1
            | ArmOp::Sha512h
            | ArmOp::Sha512h2
            | ArmOp::Sha512su1
            | ArmOp::Bcax
            | ArmOp::Eor3
            | ArmOp::Xar
            | ArmOp::Fmla32
            | ArmOp::Fmla64
            | ArmOp::Sli8
            | ArmOp::Sli16
            | ArmOp::Sli32
            | ArmOp::Sli64
            | ArmOp::Tbl2
            | ArmOp::Tbx1 => 3,
            ArmOp::Tbl3 | ArmOp::Tbx2 => 4,
            ArmOp::Tbl4 | ArmOp::Tbx3 => 5,
            ArmOp::Tbx4 => 6,
            _ => 2,
        }
    }

    pub fn operand_types(self) -> [Type; 6] {
        match self {
            ArmOp::Pmull8 | ArmOp::Pmull64 => [Type::I64, Type::I64, Type::I64, Type::I64, Type::I64, Type::I64],
            ArmOp::Sha1h => [Type::I32, Type::I32, Type::I32, Type::I32, Type::I32, Type::I32],
            ArmOp::Sha1c | ArmOp::Sha1p | ArmOp::Sha1m => [Type::V128, Type::I32, Type::V128, Type::V128, Type::V128, Type::V128],
            ArmOp::Xar => [Type::V128, Type::V128, Type::I64, Type::V128, Type::V128, Type::V128],
            ArmOp::Crc32x | ArmOp::Crc32cx => [Type::I32, Type::I64, Type::I32, Type::I32, Type::I32, Type::I32],
            ArmOp::Crc32b | ArmOp::Crc32h | ArmOp::Crc32w | ArmOp::Crc32cb | ArmOp::Crc32ch | ArmOp::Crc32cw => {
                [Type::I32, Type::I32, Type::I32, Type::I32, Type::I32, Type::I32]
            }
            ArmOp::Shrn16 | ArmOp::Shrn32 | ArmOp::Shrn64 => [Type::V128, Type::I32, Type::V128, Type::V128, Type::V128, Type::V128],
            ArmOp::Sli8 | ArmOp::Sli16 | ArmOp::Sli32 | ArmOp::Sli64 => {
                [Type::V128, Type::V128, Type::I32, Type::V128, Type::V128, Type::V128]
            }
            _ => [Type::V128, Type::V128, Type::V128, Type::V128, Type::V128, Type::V128],
        }
    }

    pub fn result_type(self) -> Type {
        if self.crc_bytes().is_some() || self == ArmOp::Sha1h {
            Type::I32
        } else if matches!(
            self,
            ArmOp::Umaxv8
                | ArmOp::Umaxv16
                | ArmOp::Umaxv32
                | ArmOp::Smaxv8
                | ArmOp::Smaxv16
                | ArmOp::Smaxv32
                | ArmOp::Uminv8
                | ArmOp::Uminv16
                | ArmOp::Uminv32
                | ArmOp::Sminv8
                | ArmOp::Sminv16
                | ArmOp::Sminv32
                | ArmOp::Uaddlv8
                | ArmOp::Uaddlv16
                | ArmOp::Saddlv8
                | ArmOp::Saddlv16
                | ArmOp::Addv8
                | ArmOp::Addv16
                | ArmOp::Addv32
        ) {
            Type::I32
        } else if matches!(self, ArmOp::Uaddlv32 | ArmOp::Saddlv32) {
            Type::I64
        } else if matches!(self, ArmOp::Fmaxnmv32 | ArmOp::Fminnmv32 | ArmOp::Fmaxv32 | ArmOp::Fminv32) {
            Type::F32
        } else {
            Type::V128
        }
    }

    fn pairwise_lanes(self) -> Lanes {
        match self {
            ArmOp::Umaxp8 | ArmOp::Smaxp8 | ArmOp::Uminp8 | ArmOp::Sminp8 | ArmOp::Uabd8 | ArmOp::Sabd8 | ArmOp::Uhadd8 | ArmOp::Shadd8 => {
                Lanes::I8x16
            }
            ArmOp::Umaxp16
            | ArmOp::Smaxp16
            | ArmOp::Uminp16
            | ArmOp::Sminp16
            | ArmOp::Uabd16
            | ArmOp::Sabd16
            | ArmOp::Uhadd16
            | ArmOp::Shadd16 => Lanes::I16x8,
            _ => Lanes::I32x4,
        }
    }

    fn reduction_lanes(self) -> Lanes {
        match self {
            ArmOp::Umaxv8 | ArmOp::Smaxv8 | ArmOp::Uminv8 | ArmOp::Sminv8 | ArmOp::Uaddlv8 | ArmOp::Saddlv8 => Lanes::I8x16,
            ArmOp::Umaxv16 | ArmOp::Smaxv16 | ArmOp::Uminv16 | ArmOp::Sminv16 | ArmOp::Uaddlv16 | ArmOp::Saddlv16 => Lanes::I16x8,
            _ => Lanes::I32x4,
        }
    }

    pub fn crc_bytes(self) -> Option<(u32, bool)> {
        Some(match self {
            ArmOp::Crc32b => (1, false),
            ArmOp::Crc32h => (2, false),
            ArmOp::Crc32w => (4, false),
            ArmOp::Crc32x => (8, false),
            ArmOp::Crc32cb => (1, true),
            ArmOp::Crc32ch => (2, true),
            ArmOp::Crc32cw => (4, true),
            ArmOp::Crc32cx => (8, true),
            _ => return None,
        })
    }

    pub fn eval(self, args: &[u128]) -> u128 {
        assert!(args.len() == self.arity());
        let a = args[0];
        let b = args.get(1).copied().unwrap_or(0);
        let dword = |value: u128, index: u32| Lanes::I32x4.get(value, index) as u32;
        let words = |out: [u32; 4]| {
            out.iter().enumerate().fold(0u128, |vector, (index, value)| {
                Lanes::I32x4.set(vector, index as u32, u128::from(*value))
            })
        };
        if let Some((bytes, castagnoli)) = self.crc_bytes() {
            let polynomial = if castagnoli { 0x82f6_3b78u32 } else { 0xedb8_8320 };
            let mut crc = a as u32;
            for index in 0..bytes {
                crc ^= ((b >> (8 * index)) & 0xff) as u32;
                for _ in 0..8 {
                    crc = if crc & 1 != 0 { (crc >> 1) ^ polynomial } else { crc >> 1 };
                }
            }
            return u128::from(crc);
        }
        match self {
            ArmOp::Tbl1 => {
                let mut out = 0u128;
                for index in 0..16u32 {
                    let selector = Lanes::I8x16.get(b, index);
                    let value = if selector < 16 { Lanes::I8x16.get(a, selector as u32) } else { 0 };
                    out = Lanes::I8x16.set(out, index, value);
                }
                return out;
            }
            ArmOp::Sqdmulh16 | ArmOp::Sqdmulh32 => {
                let lanes = if self == ArmOp::Sqdmulh16 { Lanes::I16x8 } else { Lanes::I32x4 };
                let bits = lanes.lane_bits();
                return lanes.map2(a, b, |x, y| {
                    let sx = lanes.lane().sign_extend(x);
                    let sy = lanes.lane().sign_extend(y);
                    let product = sx * sy * 2;
                    let high = product >> bits;
                    let min = -(1i128 << (bits - 1));
                    let max = (1i128 << (bits - 1)) - 1;
                    (high.clamp(min, max) as u128) & lanes.lane().mask()
                });
            }
            ArmOp::Umaxp8
            | ArmOp::Umaxp16
            | ArmOp::Umaxp32
            | ArmOp::Smaxp8
            | ArmOp::Smaxp16
            | ArmOp::Smaxp32
            | ArmOp::Uminp8
            | ArmOp::Uminp16
            | ArmOp::Uminp32
            | ArmOp::Sminp8
            | ArmOp::Sminp16
            | ArmOp::Sminp32 => {
                let lanes = self.pairwise_lanes();
                let signed = matches!(
                    self,
                    ArmOp::Smaxp8 | ArmOp::Smaxp16 | ArmOp::Smaxp32 | ArmOp::Sminp8 | ArmOp::Sminp16 | ArmOp::Sminp32
                );
                let is_max = matches!(
                    self,
                    ArmOp::Umaxp8 | ArmOp::Umaxp16 | ArmOp::Umaxp32 | ArmOp::Smaxp8 | ArmOp::Smaxp16 | ArmOp::Smaxp32
                );
                let count = lanes.count();
                let half = count / 2;
                let mut out = 0u128;
                for i in 0..count {
                    let (src, base) = if i < half { (a, 0) } else { (b, 0) };
                    let local = if i < half { i } else { i - half };
                    let x = lanes.get(src, 2 * local + base);
                    let y = lanes.get(src, 2 * local + 1 + base);
                    let pick = if signed {
                        let sx = lanes.lane().sign_extend(x);
                        let sy = lanes.lane().sign_extend(y);
                        if is_max { sx >= sy } else { sx <= sy }
                    } else if is_max {
                        x >= y
                    } else {
                        x <= y
                    };
                    out = lanes.set(out, i, if pick { x } else { y });
                }
                return out;
            }
            ArmOp::Umaxv8
            | ArmOp::Umaxv16
            | ArmOp::Umaxv32
            | ArmOp::Smaxv8
            | ArmOp::Smaxv16
            | ArmOp::Smaxv32
            | ArmOp::Uminv8
            | ArmOp::Uminv16
            | ArmOp::Uminv32
            | ArmOp::Sminv8
            | ArmOp::Sminv16
            | ArmOp::Sminv32 => {
                let lanes = self.reduction_lanes();
                let signed = matches!(
                    self,
                    ArmOp::Smaxv8 | ArmOp::Smaxv16 | ArmOp::Smaxv32 | ArmOp::Sminv8 | ArmOp::Sminv16 | ArmOp::Sminv32
                );
                let is_max = matches!(
                    self,
                    ArmOp::Umaxv8 | ArmOp::Umaxv16 | ArmOp::Umaxv32 | ArmOp::Smaxv8 | ArmOp::Smaxv16 | ArmOp::Smaxv32
                );
                let mut acc = lanes.get(a, 0);
                for i in 1..lanes.count() {
                    let v = lanes.get(a, i);
                    let pick = if signed {
                        let sa = lanes.lane().sign_extend(acc);
                        let sv = lanes.lane().sign_extend(v);
                        if is_max { sv > sa } else { sv < sa }
                    } else if is_max {
                        v > acc
                    } else {
                        v < acc
                    };
                    if pick {
                        acc = v;
                    }
                }
                return acc;
            }
            ArmOp::Uaddlv8 | ArmOp::Uaddlv16 | ArmOp::Uaddlv32 | ArmOp::Saddlv8 | ArmOp::Saddlv16 | ArmOp::Saddlv32 => {
                let lanes = self.reduction_lanes();
                let signed = matches!(self, ArmOp::Saddlv8 | ArmOp::Saddlv16 | ArmOp::Saddlv32);
                let mut acc = 0i128;
                for i in 0..lanes.count() {
                    let v = lanes.get(a, i);
                    acc += if signed { lanes.lane().sign_extend(v) } else { v as i128 };
                }
                let mask = if matches!(self, ArmOp::Uaddlv32 | ArmOp::Saddlv32) {
                    u64::MAX as u128
                } else {
                    u32::MAX as u128
                };
                return (acc as u128) & mask;
            }
            ArmOp::Uabd8 | ArmOp::Uabd16 | ArmOp::Uabd32 | ArmOp::Sabd8 | ArmOp::Sabd16 | ArmOp::Sabd32 => {
                let lanes = self.pairwise_lanes();
                let signed = matches!(self, ArmOp::Sabd8 | ArmOp::Sabd16 | ArmOp::Sabd32);
                return lanes.map2(a, b, |x, y| {
                    let diff = if signed {
                        let sx = lanes.lane().sign_extend(x);
                        let sy = lanes.lane().sign_extend(y);
                        (sx - sy).unsigned_abs()
                    } else {
                        x.abs_diff(y)
                    };
                    diff & lanes.lane().mask()
                });
            }
            ArmOp::Uhadd8 | ArmOp::Uhadd16 | ArmOp::Uhadd32 | ArmOp::Shadd8 | ArmOp::Shadd16 | ArmOp::Shadd32 => {
                let lanes = self.pairwise_lanes();
                let signed = matches!(self, ArmOp::Shadd8 | ArmOp::Shadd16 | ArmOp::Shadd32);
                return lanes.map2(a, b, |x, y| {
                    let sum = if signed {
                        lanes.lane().sign_extend(x) + lanes.lane().sign_extend(y)
                    } else {
                        x as i128 + y as i128
                    };
                    ((sum >> 1) as u128) & lanes.lane().mask()
                });
            }
            ArmOp::Rbit8 => {
                let mut out = 0u128;
                for i in 0..16u32 {
                    let byte = Lanes::I8x16.get(a, i) as u8;
                    let reversed = byte.reverse_bits();
                    out = Lanes::I8x16.set(out, i, u128::from(reversed));
                }
                return out;
            }
            ArmOp::Clz8 | ArmOp::Clz16 | ArmOp::Clz32 => {
                let lanes = match self {
                    ArmOp::Clz8 => Lanes::I8x16,
                    ArmOp::Clz16 => Lanes::I16x8,
                    _ => Lanes::I32x4,
                };
                let bits = lanes.lane_bits();
                let mut out = 0u128;
                for i in 0..lanes.count() {
                    let v = lanes.get(a, i);
                    let lz = if v == 0 { bits } else { bits - 1 - (127 - v.leading_zeros()) };
                    out = lanes.set(out, i, u128::from(lz));
                }
                return out;
            }
            ArmOp::Fsqrt32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let bits = Lanes::F32x4.get(a, i) as u32;
                    let f = f32::from_bits(bits);
                    out = Lanes::F32x4.set(out, i, u128::from(f.sqrt().to_bits()));
                }
                return out;
            }
            ArmOp::Fsqrt64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let bits = Lanes::F64x2.get(a, i) as u64;
                    let f = f64::from_bits(bits);
                    out = Lanes::F64x2.set(out, i, u128::from(f.sqrt().to_bits()));
                }
                return out;
            }
            ArmOp::Fmla32 => {
                let c = args[2];
                let mut out = 0u128;
                for i in 0..4u32 {
                    let fa = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    let fb = f32::from_bits(Lanes::F32x4.get(b, i) as u32);
                    let fc = f32::from_bits(Lanes::F32x4.get(c, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from(fa.mul_add(fb, fc).to_bits()));
                }
                return out;
            }
            ArmOp::Fmla64 => {
                let c = args[2];
                let mut out = 0u128;
                for i in 0..2u32 {
                    let fa = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    let fb = f64::from_bits(Lanes::F64x2.get(b, i) as u64);
                    let fc = f64::from_bits(Lanes::F64x2.get(c, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from(fa.mul_add(fb, fc).to_bits()));
                }
                return out;
            }
            ArmOp::Shrn16 | ArmOp::Shrn32 | ArmOp::Shrn64 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Shrn16 => (Lanes::I16x8, Lanes::I8x16),
                    ArmOp::Shrn32 => (Lanes::I32x4, Lanes::I16x8),
                    _ => (Lanes::I64x2, Lanes::I32x4),
                };
                let shift = (b as u32).min(src_lanes.lane_bits());
                let mut out = 0u128;
                for i in 0..src_lanes.count() {
                    let v = src_lanes.get(a, i) >> shift;
                    out = dst_lanes.set(out, i, v & dst_lanes.lane().mask());
                }
                return out;
            }
            ArmOp::Sli8 | ArmOp::Sli16 | ArmOp::Sli32 | ArmOp::Sli64 => {
                let lanes = match self {
                    ArmOp::Sli8 => Lanes::I8x16,
                    ArmOp::Sli16 => Lanes::I16x8,
                    ArmOp::Sli32 => Lanes::I32x4,
                    _ => Lanes::I64x2,
                };
                let c = args[2];
                let shift = (c as u32).min(lanes.lane_bits() - 1);
                let mask = lanes.lane().mask();
                let insert_mask = (mask << shift) & mask;
                return lanes.map2(a, b, |dst, src| (dst & !insert_mask) | ((src << shift) & insert_mask));
            }
            ArmOp::Tbl2 | ArmOp::Tbl3 | ArmOp::Tbl4 | ArmOp::Tbx1 | ArmOp::Tbx2 | ArmOp::Tbx3 | ArmOp::Tbx4 => {
                let extended = matches!(self, ArmOp::Tbx1 | ArmOp::Tbx2 | ArmOp::Tbx3 | ArmOp::Tbx4);
                let first_table = usize::from(extended);
                let table_count = args.len() - 1 - first_table;
                let indices = args[args.len() - 1];
                let limit = (table_count * 16) as u128;
                let mut out = 0u128;
                for i in 0..16u32 {
                    let selector = Lanes::I8x16.get(indices, i);
                    let value = if selector < limit {
                        let reg = args[first_table + (selector as usize / 16)];
                        Lanes::I8x16.get(reg, (selector & 15) as u32)
                    } else if extended {
                        Lanes::I8x16.get(a, i)
                    } else {
                        0
                    };
                    out = Lanes::I8x16.set(out, i, value);
                }
                return out;
            }
            ArmOp::Uzp1_8
            | ArmOp::Uzp1_16
            | ArmOp::Uzp1_32
            | ArmOp::Uzp1_64
            | ArmOp::Uzp2_8
            | ArmOp::Uzp2_16
            | ArmOp::Uzp2_32
            | ArmOp::Uzp2_64 => {
                let lanes = match self {
                    ArmOp::Uzp1_8 | ArmOp::Uzp2_8 => Lanes::I8x16,
                    ArmOp::Uzp1_16 | ArmOp::Uzp2_16 => Lanes::I16x8,
                    ArmOp::Uzp1_32 | ArmOp::Uzp2_32 => Lanes::I32x4,
                    _ => Lanes::I64x2,
                };
                let odd = u32::from(matches!(self, ArmOp::Uzp2_8 | ArmOp::Uzp2_16 | ArmOp::Uzp2_32 | ArmOp::Uzp2_64));
                let half = lanes.count() / 2;
                let mut out = 0u128;
                for i in 0..half {
                    out = lanes.set(out, i, lanes.get(a, 2 * i + odd));
                    out = lanes.set(out, half + i, lanes.get(b, 2 * i + odd));
                }
                return out;
            }
            ArmOp::Zip1_8
            | ArmOp::Zip1_16
            | ArmOp::Zip1_32
            | ArmOp::Zip1_64
            | ArmOp::Zip2_8
            | ArmOp::Zip2_16
            | ArmOp::Zip2_32
            | ArmOp::Zip2_64 => {
                let lanes = match self {
                    ArmOp::Zip1_8 | ArmOp::Zip2_8 => Lanes::I8x16,
                    ArmOp::Zip1_16 | ArmOp::Zip2_16 => Lanes::I16x8,
                    ArmOp::Zip1_32 | ArmOp::Zip2_32 => Lanes::I32x4,
                    _ => Lanes::I64x2,
                };
                let half = lanes.count() / 2;
                let base = if matches!(self, ArmOp::Zip2_8 | ArmOp::Zip2_16 | ArmOp::Zip2_32 | ArmOp::Zip2_64) {
                    half
                } else {
                    0
                };
                let mut out = 0u128;
                for i in 0..half {
                    out = lanes.set(out, 2 * i, lanes.get(a, base + i));
                    out = lanes.set(out, 2 * i + 1, lanes.get(b, base + i));
                }
                return out;
            }
            ArmOp::Sqxtn16
            | ArmOp::Sqxtn32
            | ArmOp::Sqxtn64
            | ArmOp::Uqxtn16
            | ArmOp::Uqxtn32
            | ArmOp::Uqxtn64
            | ArmOp::Sqxtun16
            | ArmOp::Sqxtun32
            | ArmOp::Sqxtun64 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Sqxtn16 | ArmOp::Uqxtn16 | ArmOp::Sqxtun16 => (Lanes::I16x8, Lanes::I8x16),
                    ArmOp::Sqxtn32 | ArmOp::Uqxtn32 | ArmOp::Sqxtun32 => (Lanes::I32x4, Lanes::I16x8),
                    _ => (Lanes::I64x2, Lanes::I32x4),
                };
                let src_signed = matches!(
                    self,
                    ArmOp::Sqxtn16 | ArmOp::Sqxtn32 | ArmOp::Sqxtn64 | ArmOp::Sqxtun16 | ArmOp::Sqxtun32 | ArmOp::Sqxtun64
                );
                let dst_signed = matches!(self, ArmOp::Sqxtn16 | ArmOp::Sqxtn32 | ArmOp::Sqxtn64);
                let dst_bits = dst_lanes.lane_bits();
                let (lo, hi) = if dst_signed {
                    (-(1i128 << (dst_bits - 1)), (1i128 << (dst_bits - 1)) - 1)
                } else {
                    (0i128, (1i128 << dst_bits) - 1)
                };
                let mut out = 0u128;
                for i in 0..src_lanes.count() {
                    let raw = src_lanes.get(a, i);
                    let val = if src_signed {
                        src_lanes.lane().sign_extend(raw)
                    } else {
                        raw as i128
                    };
                    let clamped = val.clamp(lo, hi) as u128 & dst_lanes.lane().mask();
                    out = dst_lanes.set(out, i, clamped);
                }
                return out;
            }
            ArmOp::Umull8 | ArmOp::Umull16 | ArmOp::Umull32 | ArmOp::Smull8 | ArmOp::Smull16 | ArmOp::Smull32 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Umull8 | ArmOp::Smull8 => (Lanes::I8x16, Lanes::I16x8),
                    ArmOp::Umull16 | ArmOp::Smull16 => (Lanes::I16x8, Lanes::I32x4),
                    _ => (Lanes::I32x4, Lanes::I64x2),
                };
                let signed = matches!(self, ArmOp::Smull8 | ArmOp::Smull16 | ArmOp::Smull32);
                let mut out = 0u128;
                for i in 0..dst_lanes.count() {
                    let x = src_lanes.get(a, i);
                    let y = src_lanes.get(b, i);
                    let prod = if signed {
                        (src_lanes.lane().sign_extend(x).wrapping_mul(src_lanes.lane().sign_extend(y))) as u128
                    } else {
                        x.wrapping_mul(y)
                    };
                    out = dst_lanes.set(out, i, prod & dst_lanes.lane().mask());
                }
                return out;
            }
            ArmOp::Uaddlp8 | ArmOp::Uaddlp16 | ArmOp::Uaddlp32 | ArmOp::Saddlp8 | ArmOp::Saddlp16 | ArmOp::Saddlp32 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Uaddlp8 | ArmOp::Saddlp8 => (Lanes::I8x16, Lanes::I16x8),
                    ArmOp::Uaddlp16 | ArmOp::Saddlp16 => (Lanes::I16x8, Lanes::I32x4),
                    _ => (Lanes::I32x4, Lanes::I64x2),
                };
                let signed = matches!(self, ArmOp::Saddlp8 | ArmOp::Saddlp16 | ArmOp::Saddlp32);
                let mut out = 0u128;
                for i in 0..dst_lanes.count() {
                    let x = src_lanes.get(a, 2 * i);
                    let y = src_lanes.get(a, 2 * i + 1);
                    let sum = if signed {
                        (src_lanes.lane().sign_extend(x).wrapping_add(src_lanes.lane().sign_extend(y))) as u128
                    } else {
                        x.wrapping_add(y)
                    };
                    out = dst_lanes.set(out, i, sum & dst_lanes.lane().mask());
                }
                return out;
            }
            ArmOp::Addv8 | ArmOp::Addv16 | ArmOp::Addv32 => {
                let lanes = match self {
                    ArmOp::Addv8 => Lanes::I8x16,
                    ArmOp::Addv16 => Lanes::I16x8,
                    _ => Lanes::I32x4,
                };
                let mut acc = 0u128;
                for i in 0..lanes.count() {
                    acc = acc.wrapping_add(lanes.get(a, i));
                }
                return acc & lanes.lane().mask();
            }
            ArmOp::Fmaxnmv32 | ArmOp::Fminnmv32 | ArmOp::Fmaxv32 | ArmOp::Fminv32 => {
                let mut acc = f32::from_bits(Lanes::F32x4.get(a, 0) as u32);
                for i in 1..4u32 {
                    let v = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    acc = match self {
                        ArmOp::Fmaxnmv32 => acc.max(v),
                        ArmOp::Fminnmv32 => acc.min(v),
                        ArmOp::Fmaxv32 => {
                            if acc.is_nan() || v.is_nan() {
                                f32::NAN
                            } else {
                                acc.max(v)
                            }
                        }
                        _ => {
                            if acc.is_nan() || v.is_nan() {
                                f32::NAN
                            } else {
                                acc.min(v)
                            }
                        }
                    };
                }
                return u128::from(acc.to_bits());
            }
            ArmOp::Aese => sub_bytes(shift_rows(a ^ b), false),
            ArmOp::Aesd => sub_bytes(inv_shift_rows(a ^ b), true),
            ArmOp::Aesmc => mix_columns(a, false),
            ArmOp::Aesimc => mix_columns(a, true),
            ArmOp::Sha1c | ArmOp::Sha1p | ArmOp::Sha1m => sha1_hash(self, a, b as u32, args[2]),
            ArmOp::Sha1h => u128::from((a as u32).rotate_left(30)),
            ArmOp::Sha1su0 => ((b << 64) | (a >> 64)) ^ a ^ args[2],
            ArmOp::Sha1su1 => {
                let t = a ^ (b >> 32);
                let mut out = [0u32; 4];
                for (index, word) in out.iter_mut().enumerate() {
                    *word = dword(t, index as u32).rotate_left(1);
                }
                out[3] ^= dword(t, 0).rotate_left(2);
                words(out)
            }
            ArmOp::Sha256h => sha256_hash(a, b, args[2]).0,
            ArmOp::Sha256h2 => sha256_hash(b, a, args[2]).1,
            ArmOp::Sha256su0 => {
                let sigma0 = |x: u32| x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
                let t = [dword(a, 1), dword(a, 2), dword(a, 3), dword(b, 0)];
                words(std::array::from_fn(|index| sigma0(t[index]).wrapping_add(dword(a, index as u32))))
            }
            ArmOp::Sha256su1 => {
                let c = args[2];
                let sigma1 = |x: u32| x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
                let t0 = [dword(b, 1), dword(b, 2), dword(b, 3), dword(c, 0)];
                let mut out = [0u32; 4];
                for index in 0..2 {
                    out[index] = sigma1(dword(c, 2 + index as u32))
                        .wrapping_add(dword(a, index as u32))
                        .wrapping_add(t0[index]);
                }
                for index in 2..4 {
                    out[index] = sigma1(out[index - 2]).wrapping_add(dword(a, index as u32)).wrapping_add(t0[index]);
                }
                words(out)
            }
            ArmOp::Sha512h | ArmOp::Sha512h2 | ArmOp::Sha512su0 | ArmOp::Sha512su1 => {
                let c = args.get(2).copied().unwrap_or(0);
                let [w0, w1, x0, x1, y0, y1] = [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64, c as u64, (c >> 64) as u64];
                let (high, low) = sha512(self, [w0, w1], [x0, x1], [y0, y1]);
                (u128::from(high) << 64) | u128::from(low)
            }
            ArmOp::Bcax => a ^ (b & !args[2]),
            ArmOp::Eor3 => a ^ b ^ args[2],
            ArmOp::Rax1 => {
                let lo = (a as u64) ^ (b as u64).rotate_left(1);
                let hi = ((a >> 64) as u64) ^ ((b >> 64) as u64).rotate_left(1);
                u128::from(lo) | (u128::from(hi) << 64)
            }
            ArmOp::Xar => {
                let shift = (args[2] & 63) as u32;
                let lo = ((a as u64) ^ (b as u64)).rotate_right(shift);
                let hi = (((a >> 64) as u64) ^ ((b >> 64) as u64)).rotate_right(shift);
                u128::from(lo) | (u128::from(hi) << 64)
            }
            ArmOp::Pmull8 => {
                let (x, y) = (a as u64, b as u64);
                let mut out = 0u128;
                for lane in 0..8u32 {
                    let lhs = ((x >> (lane * 8)) & 0xff) as u16;
                    let rhs = ((y >> (lane * 8)) & 0xff) as u16;
                    let mut prod = 0u16;
                    for bit in 0..8u32 {
                        if (rhs >> bit) & 1 != 0 {
                            prod ^= lhs << bit;
                        }
                    }
                    out |= u128::from(prod) << (lane * 16);
                }
                out
            }
            ArmOp::Pmull64 => {
                let (x, y) = (a as u64, b as u64);
                (0..64)
                    .filter(|bit| y >> bit & 1 != 0)
                    .fold(0u128, |acc, bit| acc ^ (u128::from(x) << bit))
            }
            _ => unreachable!("crc operations return above"),
        }
    }
}

fn sha1_hash(op: ArmOp, abcd: u128, e: u32, wk: u128) -> u128 {
    let dword = |value: u128, index: u32| Lanes::I32x4.get(value, index) as u32;
    let mut x = [dword(abcd, 0), dword(abcd, 1), dword(abcd, 2), dword(abcd, 3)];
    let mut y = e;
    for round in 0..4 {
        let (b, c, d) = (x[1], x[2], x[3]);
        let f = match op {
            ArmOp::Sha1c => ((c ^ d) & b) ^ d,
            ArmOp::Sha1p => b ^ c ^ d,
            _ => (b & c) | ((b | c) & d),
        };
        y = y.wrapping_add(x[0].rotate_left(5)).wrapping_add(f).wrapping_add(dword(wk, round));
        x[1] = x[1].rotate_left(30);
        let spill = x[3];
        x = [y, x[0], x[1], x[2]];
        y = spill;
    }
    x.iter().enumerate().fold(0u128, |vector, (index, value)| {
        Lanes::I32x4.set(vector, index as u32, u128::from(*value))
    })
}

fn sha512(op: ArmOp, w: [u64; 2], x: [u64; 2], y: [u64; 2]) -> (u64, u64) {
    let sum1 = |v: u64| v.rotate_right(14) ^ v.rotate_right(18) ^ v.rotate_right(41);
    let sum0 = |v: u64| v.rotate_right(28) ^ v.rotate_right(34) ^ v.rotate_right(39);
    match op {
        ArmOp::Sha512h => {
            let high = ((y[1] & x[0]) ^ (!y[1] & x[1])).wrapping_add(sum1(y[1])).wrapping_add(w[1]);
            let t = high.wrapping_add(y[0]);
            let low = ((t & y[1]) ^ (!t & x[0])).wrapping_add(sum1(t)).wrapping_add(w[0]);
            (high, low)
        }
        ArmOp::Sha512h2 => {
            let high = ((x[0] & y[1]) ^ (x[0] & y[0]) ^ (y[1] & y[0]))
                .wrapping_add(sum0(y[0]))
                .wrapping_add(w[1]);
            let low = ((high & y[0]) ^ (high & y[1]) ^ (y[1] & y[0]))
                .wrapping_add(sum0(high))
                .wrapping_add(w[0]);
            (high, low)
        }
        ArmOp::Sha512su0 => {
            let sigma0 = |v: u64| v.rotate_right(1) ^ v.rotate_right(8) ^ (v >> 7);
            (w[1].wrapping_add(sigma0(x[0])), w[0].wrapping_add(sigma0(w[1])))
        }
        ArmOp::Sha512su1 => {
            let sigma1 = |v: u64| v.rotate_right(19) ^ v.rotate_right(61) ^ (v >> 6);
            (
                w[1].wrapping_add(sigma1(x[1])).wrapping_add(y[1]),
                w[0].wrapping_add(sigma1(x[0])).wrapping_add(y[0]),
            )
        }
        _ => unreachable!("only sha512 operations"),
    }
}

fn sha256_hash(abcd: u128, efgh: u128, wk: u128) -> (u128, u128) {
    let dword = |value: u128, index: u32| Lanes::I32x4.get(value, index) as u32;
    let mut x = [dword(abcd, 0), dword(abcd, 1), dword(abcd, 2), dword(abcd, 3)];
    let mut y = [dword(efgh, 0), dword(efgh, 1), dword(efgh, 2), dword(efgh, 3)];
    for round in 0..4 {
        let choose = (y[0] & y[1]) ^ (!y[0] & y[2]);
        let majority = (x[0] & x[1]) ^ (x[0] & x[2]) ^ (x[1] & x[2]);
        let sum1 = y[0].rotate_right(6) ^ y[0].rotate_right(11) ^ y[0].rotate_right(25);
        let sum0 = x[0].rotate_right(2) ^ x[0].rotate_right(13) ^ x[0].rotate_right(22);
        let t = y[3].wrapping_add(sum1).wrapping_add(choose).wrapping_add(dword(wk, round));
        let new_e = t.wrapping_add(x[3]);
        let new_a = t.wrapping_add(sum0).wrapping_add(majority);
        x = [new_a, x[0], x[1], x[2]];
        y = [new_e, y[0], y[1], y[2]];
    }
    let pack = |lanes: [u32; 4]| {
        lanes.iter().enumerate().fold(0u128, |vector, (index, value)| {
            Lanes::I32x4.set(vector, index as u32, u128::from(*value))
        })
    };
    (pack(x), pack(y))
}

named_enum!(X86Op {
    Sha256Rnds2 = "sha256rnds2",
    Sha256Msg1 = "sha256msg1",
    Sha256Msg2 = "sha256msg2",
    Pshufb = "pshufb",
    Palignr = "palignr",
    Pblendw = "pblendw",
    Pblendvb = "pblendvb",
    Pmaddwd = "pmaddwd",
    Psadbw = "psadbw",
    Crc32U8 = "crc32_u8",
    Crc32U16 = "crc32_u16",
    Crc32U32 = "crc32_u32",
    Crc32U64 = "crc32_u64",
    Aesenc = "aesenc",
    Aesenclast = "aesenclast",
    Aesdec = "aesdec",
    Aesdeclast = "aesdeclast",
    Aesimc = "aesimc",
    Aeskeygenassist = "aeskeygenassist",
    Pclmulqdq = "pclmulqdq",
    Fmadd64 = "fmadd_f64",
    Fmadd32 = "fmadd_f32",
});

impl X86Op {
    pub fn arity(self) -> usize {
        match self {
            X86Op::Sha256Rnds2 | X86Op::Pblendvb | X86Op::Fmadd64 | X86Op::Fmadd32 => 3,
            X86Op::Aesimc | X86Op::Aeskeygenassist => 1,
            _ => 2,
        }
    }

    pub fn takes_imm(self) -> bool {
        matches!(self, X86Op::Palignr | X86Op::Pblendw | X86Op::Aeskeygenassist | X86Op::Pclmulqdq)
    }

    pub fn operand_types(self) -> [Type; 3] {
        match self {
            X86Op::Crc32U8 => [Type::I32, Type::I8, Type::I32],
            X86Op::Crc32U16 => [Type::I32, Type::I16, Type::I32],
            X86Op::Crc32U32 => [Type::I32, Type::I32, Type::I32],
            X86Op::Crc32U64 => [Type::I32, Type::I64, Type::I32],
            X86Op::Fmadd64 => [Type::F64, Type::F64, Type::F64],
            X86Op::Fmadd32 => [Type::F32, Type::F32, Type::F32],
            _ => [Type::V128, Type::V128, Type::V128],
        }
    }

    pub fn result_type(self) -> Type {
        match self {
            X86Op::Crc32U8 | X86Op::Crc32U16 | X86Op::Crc32U32 | X86Op::Crc32U64 => Type::I32,
            X86Op::Fmadd64 => Type::F64,
            X86Op::Fmadd32 => Type::F32,
            _ => Type::V128,
        }
    }

    pub fn feature(self) -> u64 {
        use crate::module::features;
        match self {
            X86Op::Sha256Rnds2 | X86Op::Sha256Msg1 | X86Op::Sha256Msg2 => features::SHA,
            X86Op::Pshufb | X86Op::Palignr => features::SSSE3,
            X86Op::Pblendw | X86Op::Pblendvb => features::SSE41,
            X86Op::Crc32U8 | X86Op::Crc32U16 | X86Op::Crc32U32 | X86Op::Crc32U64 => features::SSE42,
            X86Op::Pmaddwd | X86Op::Psadbw => 0,
            X86Op::Aesenc | X86Op::Aesenclast | X86Op::Aesdec | X86Op::Aesdeclast | X86Op::Aesimc | X86Op::Aeskeygenassist => features::AES,
            X86Op::Pclmulqdq => features::PCLMULQDQ,
            X86Op::Fmadd64 | X86Op::Fmadd32 => features::FMA,
        }
    }

    pub fn eval(self, args: &[u128], imm: u8) -> u128 {
        assert!(args.len() == self.arity());
        let (a, b) = (args[0], args.get(1).copied().unwrap_or(0));
        let dword = |value: u128, index: u32| Lanes::I32x4.get(value, index) as u32;
        match self {
            X86Op::Sha256Rnds2 => sha256_rounds(a, b, args[2]),
            X86Op::Sha256Msg1 => {
                let sigma0 = |x: u32| x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
                let w = [dword(a, 0), dword(a, 1), dword(a, 2), dword(a, 3), dword(b, 0)];
                let mut out = 0u128;
                for index in 0..4 {
                    let value = w[index].wrapping_add(sigma0(w[index + 1]));
                    out = Lanes::I32x4.set(out, index as u32, u128::from(value));
                }
                out
            }
            X86Op::Sha256Msg2 => {
                let sigma1 = |x: u32| x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
                let w14 = dword(b, 2);
                let w15 = dword(b, 3);
                let w16 = dword(a, 0).wrapping_add(sigma1(w14));
                let w17 = dword(a, 1).wrapping_add(sigma1(w15));
                let w18 = dword(a, 2).wrapping_add(sigma1(w16));
                let w19 = dword(a, 3).wrapping_add(sigma1(w17));
                [w16, w17, w18, w19]
                    .iter()
                    .enumerate()
                    .fold(0u128, |out, (index, value)| Lanes::I32x4.set(out, index as u32, u128::from(*value)))
            }
            X86Op::Pshufb => {
                let mut out = 0u128;
                for index in 0..16 {
                    let control = Lanes::I8x16.get(b, index);
                    let value = if control & 0x80 != 0 {
                        0
                    } else {
                        Lanes::I8x16.get(a, (control & 15) as u32)
                    };
                    out = Lanes::I8x16.set(out, index, value);
                }
                out
            }
            X86Op::Palignr => {
                let shift = u32::from(imm);
                if shift >= 32 {
                    return 0;
                }
                let mut out = 0u128;
                for index in 0..16 {
                    let source = index + shift;
                    let value = match source {
                        0..=15 => Lanes::I8x16.get(b, source),
                        16..=31 => Lanes::I8x16.get(a, source - 16),
                        _ => 0,
                    };
                    out = Lanes::I8x16.set(out, index, value);
                }
                out
            }
            X86Op::Pblendw => {
                let mut out = 0u128;
                for index in 0..8 {
                    let source = if imm & (1 << index) != 0 { b } else { a };
                    out = Lanes::I16x8.set(out, index, Lanes::I16x8.get(source, index));
                }
                out
            }
            X86Op::Pblendvb => {
                let mut out = 0u128;
                for index in 0..16 {
                    let source = if Lanes::I8x16.get(args[2], index) & 0x80 != 0 { b } else { a };
                    out = Lanes::I8x16.set(out, index, Lanes::I8x16.get(source, index));
                }
                out
            }
            X86Op::Pmaddwd => {
                let mut out = 0u128;
                for index in 0..4 {
                    let pair = |v: u128, j: u32| Type::I16.sign_extend(Lanes::I16x8.get(v, j));
                    let sum = pair(a, 2 * index) * pair(b, 2 * index) + pair(a, 2 * index + 1) * pair(b, 2 * index + 1);
                    out = Lanes::I32x4.set(out, index, sum as u128);
                }
                out
            }
            X86Op::Psadbw => {
                let mut out = 0u128;
                for half in 0..2 {
                    let mut sum = 0u128;
                    for index in 0..8 {
                        let x = Lanes::I8x16.get(a, half * 8 + index);
                        let y = Lanes::I8x16.get(b, half * 8 + index);
                        sum += x.abs_diff(y);
                    }
                    out = Lanes::I64x2.set(out, half, sum);
                }
                out
            }
            X86Op::Aesenc => mix_columns(sub_bytes(shift_rows(a), false), false) ^ b,
            X86Op::Aesenclast => sub_bytes(shift_rows(a), false) ^ b,
            X86Op::Aesdec => mix_columns(sub_bytes(inv_shift_rows(a), true), true) ^ b,
            X86Op::Aesdeclast => sub_bytes(inv_shift_rows(a), true) ^ b,
            X86Op::Aesimc => mix_columns(a, true),
            X86Op::Aeskeygenassist => {
                let x1 = sub_word(dword(a, 1));
                let x3 = sub_word(dword(a, 3));
                let rcon = u32::from(imm);
                let words = [x1, x1.rotate_right(8) ^ rcon, x3, x3.rotate_right(8) ^ rcon];
                words
                    .iter()
                    .enumerate()
                    .fold(0u128, |out, (index, value)| Lanes::I32x4.set(out, index as u32, u128::from(*value)))
            }
            X86Op::Fmadd64 => {
                let [x, y, z] = [a, b, args[2]].map(|bits| f64::from_bits(bits as u64));
                u128::from(x.mul_add(y, z).to_bits())
            }
            X86Op::Fmadd32 => {
                let [x, y, z] = [a, b, args[2]].map(|bits| f32::from_bits(bits as u32));
                u128::from(x.mul_add(y, z).to_bits())
            }
            X86Op::Pclmulqdq => {
                let x = if imm & 0x01 != 0 { a >> 64 } else { a } as u64;
                let y = if imm & 0x10 != 0 { b >> 64 } else { b } as u64;
                (0..64)
                    .filter(|bit| y >> bit & 1 != 0)
                    .fold(0u128, |out, bit| out ^ (u128::from(x) << bit))
            }
            X86Op::Crc32U8 | X86Op::Crc32U16 | X86Op::Crc32U32 | X86Op::Crc32U64 => {
                let bytes = match self {
                    X86Op::Crc32U8 => 1,
                    X86Op::Crc32U16 => 2,
                    X86Op::Crc32U32 => 4,
                    _ => 8,
                };
                let mut crc = a as u32;
                for index in 0..bytes {
                    crc ^= ((b >> (8 * index)) & 0xff) as u32;
                    for _ in 0..8 {
                        crc = if crc & 1 != 0 { (crc >> 1) ^ 0x82f6_3b78 } else { crc >> 1 };
                    }
                }
                u128::from(crc)
            }
        }
    }
}

fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut out = 0u8;
    while b != 0 {
        if b & 1 != 0 {
            out ^= a;
        }
        let carry = a & 0x80 != 0;
        a <<= 1;
        if carry {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    out
}

fn gf_inverse(value: u8) -> u8 {
    let mut out = 1u8;
    for _ in 0..254 {
        out = gf_mul(out, value);
    }
    if value == 0 { 0 } else { out }
}

fn sbox(value: u8, inverse: bool) -> u8 {
    if inverse {
        return gf_inverse(value.rotate_left(1) ^ value.rotate_left(3) ^ value.rotate_left(6) ^ 0x05);
    }
    let b = gf_inverse(value);
    b ^ b.rotate_left(1) ^ b.rotate_left(2) ^ b.rotate_left(3) ^ b.rotate_left(4) ^ 0x63
}

fn sub_word(word: u32) -> u32 {
    u32::from_le_bytes(word.to_le_bytes().map(|byte| sbox(byte, false)))
}

fn sub_bytes(state: u128, inverse: bool) -> u128 {
    u128::from_le_bytes(state.to_le_bytes().map(|byte| sbox(byte, inverse)))
}

fn shift_rows(state: u128) -> u128 {
    let bytes = state.to_le_bytes();
    let mut out = [0u8; 16];
    for (index, byte) in out.iter_mut().enumerate() {
        let (row, column) = (index % 4, index / 4);
        *byte = bytes[row + 4 * ((column + row) % 4)];
    }
    u128::from_le_bytes(out)
}

fn inv_shift_rows(state: u128) -> u128 {
    let bytes = state.to_le_bytes();
    let mut out = [0u8; 16];
    for (index, byte) in bytes.iter().enumerate() {
        let (row, column) = (index % 4, index / 4);
        out[row + 4 * ((column + row) % 4)] = *byte;
    }
    u128::from_le_bytes(out)
}

fn mix_columns(state: u128, inverse: bool) -> u128 {
    let bytes = state.to_le_bytes();
    let factors: [u8; 4] = if inverse { [14, 11, 13, 9] } else { [2, 3, 1, 1] };
    let mut out = [0u8; 16];
    for column in 0..4 {
        for row in 0..4 {
            out[4 * column + row] = (0..4).fold(0u8, |sum, k| sum ^ gf_mul(factors[(k + 4 - row) % 4], bytes[4 * column + k]));
        }
    }
    u128::from_le_bytes(out)
}

fn sha256_rounds(state_cdgh: u128, state_abef: u128, words: u128) -> u128 {
    let dword = |value: u128, index: u32| Lanes::I32x4.get(value, index) as u32;
    let (mut a, mut b, mut e, mut f) = (
        dword(state_abef, 3),
        dword(state_abef, 2),
        dword(state_abef, 1),
        dword(state_abef, 0),
    );
    let (mut c, mut d, mut g, mut h) = (
        dword(state_cdgh, 3),
        dword(state_cdgh, 2),
        dword(state_cdgh, 1),
        dword(state_cdgh, 0),
    );
    for round in 0..2 {
        let w = dword(words, round);
        let choose = (e & f) ^ (!e & g);
        let majority = (a & b) ^ (a & c) ^ (b & c);
        let sum0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let sum1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let t1 = h.wrapping_add(sum1).wrapping_add(choose).wrapping_add(w);
        let t2 = sum0.wrapping_add(majority);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    let mut out = 0u128;
    for (index, value) in [f, e, b, a].iter().enumerate() {
        out = Lanes::I32x4.set(out, index as u32, u128::from(*value));
    }
    out
}

pub fn shuffle(a: u128, b: u128, mask: &[u8; 16]) -> u128 {
    let mut out = 0u128;
    for (index, select) in mask.iter().enumerate() {
        assert!(*select < 32);
        let source = if *select < 16 { a } else { b };
        out = Lanes::I8x16.set(out, index as u32, Lanes::I8x16.get(source, u32::from(*select % 16)));
    }
    out
}
