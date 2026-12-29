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
            VectorShiftOp::Shl | VectorShiftOp::ShrU => matches!(lanes, Lanes::I8x16 | Lanes::I16x8 | Lanes::I32x4 | Lanes::I64x2),
            VectorShiftOp::ShrS => matches!(lanes, Lanes::I8x16 | Lanes::I16x8 | Lanes::I32x4),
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

named_enum!(VectorReduceOp {
    Add = "vreduce_add",
    MinS = "vreduce_min_s",
    MinU = "vreduce_min_u",
    MaxS = "vreduce_max_s",
    MaxU = "vreduce_max_u",
    And = "vreduce_and",
    Or = "vreduce_or",
    Xor = "vreduce_xor",
});

impl VectorReduceOp {
    pub fn legal(self, lanes: Lanes) -> bool {
        !lanes.is_float()
    }

    pub fn lane_op(self) -> VectorOp {
        match self {
            VectorReduceOp::Add => VectorOp::Add,
            VectorReduceOp::MinS => VectorOp::MinS,
            VectorReduceOp::MinU => VectorOp::MinU,
            VectorReduceOp::MaxS => VectorOp::MaxS,
            VectorReduceOp::MaxU => VectorOp::MaxU,
            VectorReduceOp::And => VectorOp::And,
            VectorReduceOp::Or => VectorOp::Or,
            VectorReduceOp::Xor => VectorOp::Xor,
        }
    }

    pub fn eval(self, lanes: Lanes, vector: u128) -> u128 {
        assert!(self.legal(lanes));
        let op = self.lane_op();
        let mask = lanes.lane().mask();
        (1..lanes.count()).fold(lanes.get(vector, 0), |acc, index| {
            op.eval(lanes, acc, lanes.get(vector, index)) & mask
        })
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
    Fmaxnm32 = "fmaxnm32",
    Fmaxnm64 = "fmaxnm64",
    Fminnm32 = "fminnm32",
    Fminnm64 = "fminnm64",
    Fmax32 = "fmax32",
    Fmax64 = "fmax64",
    Fmin32 = "fmin32",
    Fmin64 = "fmin64",
    Fmaxp32 = "fmaxp32",
    Fmaxp32x2 = "fmaxp32x2",
    Fmaxp64 = "fmaxp64",
    Fminp32 = "fminp32",
    Fminp32x2 = "fminp32x2",
    Fminp64 = "fminp64",
    Fmaxnmp32 = "fmaxnmp32",
    Fmaxnmp32x2 = "fmaxnmp32x2",
    Fmaxnmp64 = "fmaxnmp64",
    Fminnmp32 = "fminnmp32",
    Fminnmp32x2 = "fminnmp32x2",
    Fminnmp64 = "fminnmp64",
    Frintn32 = "frintn32",
    Frintn64 = "frintn64",
    Fcvtns32 = "fcvtns32",
    Fcvtns64 = "fcvtns64",
    Fcvtnu32 = "fcvtnu32",
    Fcvtnu64 = "fcvtnu64",
    Fcvtps32 = "fcvtps32",
    Fcvtps64 = "fcvtps64",
    Fcvtpu32 = "fcvtpu32",
    Fcvtpu64 = "fcvtpu64",
    Fcvtms32 = "fcvtms32",
    Fcvtms64 = "fcvtms64",
    Fcvtmu32 = "fcvtmu32",
    Fcvtmu64 = "fcvtmu64",
    Fcvtzs32 = "fcvtzs32",
    Fcvtzs64 = "fcvtzs64",
    Fcvtzu32 = "fcvtzu32",
    Fcvtzu64 = "fcvtzu64",
    Fcvtas32 = "fcvtas32",
    Fcvtas64 = "fcvtas64",
    Fcvtau32 = "fcvtau32",
    Fcvtau64 = "fcvtau64",
    Frecpe32 = "frecpe32",
    Frecpe64 = "frecpe64",
    Frsqrte32 = "frsqrte32",
    Frsqrte64 = "frsqrte64",
    FcvtnsS32 = "fcvtns_s32",
    FcvtnuS32 = "fcvtnu_s32",
    FcvtnsD64 = "fcvtns_d64",
    FcvtnuD64 = "fcvtnu_d64",
    FcvtpsS32 = "fcvtps_s32",
    FcvtpuS32 = "fcvtpu_s32",
    FcvtpsD64 = "fcvtps_d64",
    FcvtpuD64 = "fcvtpu_d64",
    FcvtmsS32 = "fcvtms_s32",
    FcvtmuS32 = "fcvtmu_s32",
    FcvtmsD64 = "fcvtms_d64",
    FcvtmuD64 = "fcvtmu_d64",
    FcvtzsS32 = "fcvtzs_s32",
    FcvtzuS32 = "fcvtzu_s32",
    FcvtzsD64 = "fcvtzs_d64",
    FcvtzuD64 = "fcvtzu_d64",
    FcvtasS32 = "fcvtas_s32",
    FcvtauS32 = "fcvtau_s32",
    FcvtasD64 = "fcvtas_d64",
    FcvtauD64 = "fcvtau_d64",
    FrecpeS32 = "frecpe_s32",
    FrecpeD64 = "frecpe_d64",
    FrsqrteS32 = "frsqrte_s32",
    FrsqrteD64 = "frsqrte_d64",
    Faddv32 = "faddv32",
    Faddv32x2 = "faddv32x2",
    Faddv64 = "faddv64",
    Faddp32 = "faddp32",
    Faddp32x2 = "faddp32x2",
    Faddp64 = "faddp64",
    Frinti32 = "frinti32",
    Frinti64 = "frinti64",
    FrintiS32 = "frinti_s32",
    FrintiD64 = "frinti_d64",
    Fabd32 = "fabd32",
    Fabd64 = "fabd64",
    Fmulx32 = "fmulx32",
    Fmulx64 = "fmulx64",
    FmulxS32 = "fmulx_s32",
    FmulxD64 = "fmulx_d64",
    Frecps32 = "frecps32",
    Frecps64 = "frecps64",
    FrecpsS32 = "frecps_s32",
    FrecpsD64 = "frecps_d64",
    Frsqrts32 = "frsqrts32",
    Frsqrts64 = "frsqrts64",
    FrsqrtsS32 = "frsqrts_s32",
    FrsqrtsD64 = "frsqrts_d64",
    Facge32 = "facge32",
    Facge64 = "facge64",
    Facgt32 = "facgt32",
    Facgt64 = "facgt64",
    Fcvtxn64 = "fcvtxn64",
    FcvtzsFixed32 = "fcvtzs_fixed32",
    FcvtzsFixed64 = "fcvtzs_fixed64",
    FcvtzuFixed32 = "fcvtzu_fixed32",
    FcvtzuFixed64 = "fcvtzu_fixed64",
    ScvtfFixed32 = "scvtf_fixed32",
    ScvtfFixed64 = "scvtf_fixed64",
    UcvtfFixed32 = "ucvtf_fixed32",
    UcvtfFixed64 = "ucvtf_fixed64",
    FcvtzsFixedS32 = "fcvtzs_fixed_s32",
    FcvtzsFixedD64 = "fcvtzs_fixed_d64",
    FcvtzuFixedS32 = "fcvtzu_fixed_s32",
    FcvtzuFixedD64 = "fcvtzu_fixed_d64",
    ScvtfFixedS32 = "scvtf_fixed_s32",
    ScvtfFixedD64 = "scvtf_fixed_d64",
    UcvtfFixedS32 = "ucvtf_fixed_s32",
    UcvtfFixedD64 = "ucvtf_fixed_d64",
    Sqshl8 = "sqshl8",
    Sqshl16 = "sqshl16",
    Sqshl32 = "sqshl32",
    Sqshl64 = "sqshl64",
    Uqshl8 = "uqshl8",
    Uqshl16 = "uqshl16",
    Uqshl32 = "uqshl32",
    Uqshl64 = "uqshl64",
    Srshl8 = "srshl8",
    Srshl16 = "srshl16",
    Srshl32 = "srshl32",
    Srshl64 = "srshl64",
    Urshl8 = "urshl8",
    Urshl16 = "urshl16",
    Urshl32 = "urshl32",
    Urshl64 = "urshl64",
    Sqrshl8 = "sqrshl8",
    Sqrshl16 = "sqrshl16",
    Sqrshl32 = "sqrshl32",
    Sqrshl64 = "sqrshl64",
    Uqrshl8 = "uqrshl8",
    Uqrshl16 = "uqrshl16",
    Uqrshl32 = "uqrshl32",
    Uqrshl64 = "uqrshl64",
    Shsub8 = "shsub8",
    Shsub16 = "shsub16",
    Shsub32 = "shsub32",
    Uhsub8 = "uhsub8",
    Uhsub16 = "uhsub16",
    Uhsub32 = "uhsub32",
    Sqabs8 = "sqabs8",
    Sqabs16 = "sqabs16",
    Sqabs32 = "sqabs32",
    Sqabs64 = "sqabs64",
    Sqneg8 = "sqneg8",
    Sqneg16 = "sqneg16",
    Sqneg32 = "sqneg32",
    Sqneg64 = "sqneg64",
    Cls8 = "cls8",
    Cls16 = "cls16",
    Cls32 = "cls32",
    Sqdmull16 = "sqdmull16",
    Sqdmull32 = "sqdmull32",
    Rshrn16 = "rshrn16",
    Rshrn32 = "rshrn32",
    Rshrn64 = "rshrn64",
    Raddhn16 = "raddhn16",
    Raddhn32 = "raddhn32",
    Raddhn64 = "raddhn64",
    Rsubhn16 = "rsubhn16",
    Rsubhn32 = "rsubhn32",
    Rsubhn64 = "rsubhn64",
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
            | ArmOp::Fminv32
            | ArmOp::Frintn32
            | ArmOp::Frintn64
            | ArmOp::Fcvtns32
            | ArmOp::Fcvtns64
            | ArmOp::Fcvtnu32
            | ArmOp::Fcvtnu64
            | ArmOp::Fcvtps32
            | ArmOp::Fcvtps64
            | ArmOp::Fcvtpu32
            | ArmOp::Fcvtpu64
            | ArmOp::Fcvtms32
            | ArmOp::Fcvtms64
            | ArmOp::Fcvtmu32
            | ArmOp::Fcvtmu64
            | ArmOp::Fcvtzs32
            | ArmOp::Fcvtzs64
            | ArmOp::Fcvtzu32
            | ArmOp::Fcvtzu64
            | ArmOp::Fcvtas32
            | ArmOp::Fcvtas64
            | ArmOp::Fcvtau32
            | ArmOp::Fcvtau64
            | ArmOp::Frecpe32
            | ArmOp::Frecpe64
            | ArmOp::Frsqrte32
            | ArmOp::Frsqrte64
            | ArmOp::FcvtnsS32
            | ArmOp::FcvtnuS32
            | ArmOp::FcvtnsD64
            | ArmOp::FcvtnuD64
            | ArmOp::FcvtpsS32
            | ArmOp::FcvtpuS32
            | ArmOp::FcvtpsD64
            | ArmOp::FcvtpuD64
            | ArmOp::FcvtmsS32
            | ArmOp::FcvtmuS32
            | ArmOp::FcvtmsD64
            | ArmOp::FcvtmuD64
            | ArmOp::FcvtzsS32
            | ArmOp::FcvtzuS32
            | ArmOp::FcvtzsD64
            | ArmOp::FcvtzuD64
            | ArmOp::FcvtasS32
            | ArmOp::FcvtauS32
            | ArmOp::FcvtasD64
            | ArmOp::FcvtauD64
            | ArmOp::FrecpeS32
            | ArmOp::FrecpeD64
            | ArmOp::FrsqrteS32
            | ArmOp::FrsqrteD64
            | ArmOp::Faddv32
            | ArmOp::Faddv32x2
            | ArmOp::Faddv64
            | ArmOp::Frinti32
            | ArmOp::Frinti64
            | ArmOp::FrintiS32
            | ArmOp::FrintiD64
            | ArmOp::Fcvtxn64
            | ArmOp::Sqabs8
            | ArmOp::Sqabs16
            | ArmOp::Sqabs32
            | ArmOp::Sqabs64
            | ArmOp::Sqneg8
            | ArmOp::Sqneg16
            | ArmOp::Sqneg32
            | ArmOp::Sqneg64
            | ArmOp::Cls8
            | ArmOp::Cls16
            | ArmOp::Cls32 => 1,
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
            ArmOp::Shrn16
            | ArmOp::Shrn32
            | ArmOp::Shrn64
            | ArmOp::Rshrn16
            | ArmOp::Rshrn32
            | ArmOp::Rshrn64
            | ArmOp::FcvtzsFixed32
            | ArmOp::FcvtzsFixed64
            | ArmOp::FcvtzuFixed32
            | ArmOp::FcvtzuFixed64
            | ArmOp::ScvtfFixed32
            | ArmOp::ScvtfFixed64
            | ArmOp::UcvtfFixed32
            | ArmOp::UcvtfFixed64 => [Type::V128, Type::I32, Type::V128, Type::V128, Type::V128, Type::V128],
            ArmOp::Sli8 | ArmOp::Sli16 | ArmOp::Sli32 | ArmOp::Sli64 => {
                [Type::V128, Type::V128, Type::I32, Type::V128, Type::V128, Type::V128]
            }
            ArmOp::FcvtzsFixedS32 | ArmOp::FcvtzuFixedS32 => [Type::F32, Type::I32, Type::F32, Type::F32, Type::F32, Type::F32],
            ArmOp::FcvtzsFixedD64 | ArmOp::FcvtzuFixedD64 => [Type::F64, Type::I32, Type::F64, Type::F64, Type::F64, Type::F64],
            ArmOp::ScvtfFixedS32 | ArmOp::UcvtfFixedS32 => [Type::I32, Type::I32, Type::I32, Type::I32, Type::I32, Type::I32],
            ArmOp::ScvtfFixedD64 | ArmOp::UcvtfFixedD64 => [Type::I64, Type::I32, Type::I64, Type::I64, Type::I64, Type::I64],
            ArmOp::FcvtnsS32
            | ArmOp::FcvtnuS32
            | ArmOp::FcvtpsS32
            | ArmOp::FcvtpuS32
            | ArmOp::FcvtmsS32
            | ArmOp::FcvtmuS32
            | ArmOp::FcvtzsS32
            | ArmOp::FcvtzuS32
            | ArmOp::FcvtasS32
            | ArmOp::FcvtauS32
            | ArmOp::FrecpeS32
            | ArmOp::FrsqrteS32
            | ArmOp::FrintiS32
            | ArmOp::FmulxS32
            | ArmOp::FrecpsS32
            | ArmOp::FrsqrtsS32 => [Type::F32, Type::F32, Type::F32, Type::F32, Type::F32, Type::F32],
            ArmOp::FcvtnsD64
            | ArmOp::FcvtnuD64
            | ArmOp::FcvtpsD64
            | ArmOp::FcvtpuD64
            | ArmOp::FcvtmsD64
            | ArmOp::FcvtmuD64
            | ArmOp::FcvtzsD64
            | ArmOp::FcvtzuD64
            | ArmOp::FcvtasD64
            | ArmOp::FcvtauD64
            | ArmOp::FrecpeD64
            | ArmOp::FrsqrteD64
            | ArmOp::FrintiD64
            | ArmOp::FmulxD64
            | ArmOp::FrecpsD64
            | ArmOp::FrsqrtsD64 => [Type::F64, Type::F64, Type::F64, Type::F64, Type::F64, Type::F64],
            _ => [Type::V128, Type::V128, Type::V128, Type::V128, Type::V128, Type::V128],
        }
    }

    pub fn result_type(self) -> Type {
        if self.crc_bytes().is_some()
            || self == ArmOp::Sha1h
            || matches!(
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
                    | ArmOp::FcvtnsS32
                    | ArmOp::FcvtnuS32
                    | ArmOp::FcvtpsS32
                    | ArmOp::FcvtpuS32
                    | ArmOp::FcvtmsS32
                    | ArmOp::FcvtmuS32
                    | ArmOp::FcvtzsS32
                    | ArmOp::FcvtzuS32
                    | ArmOp::FcvtasS32
                    | ArmOp::FcvtauS32
                    | ArmOp::FcvtzsFixedS32
                    | ArmOp::FcvtzuFixedS32
            )
        {
            Type::I32
        } else if matches!(
            self,
            ArmOp::Uaddlv32
                | ArmOp::Saddlv32
                | ArmOp::FcvtnsD64
                | ArmOp::FcvtnuD64
                | ArmOp::FcvtpsD64
                | ArmOp::FcvtpuD64
                | ArmOp::FcvtmsD64
                | ArmOp::FcvtmuD64
                | ArmOp::FcvtzsD64
                | ArmOp::FcvtzuD64
                | ArmOp::FcvtasD64
                | ArmOp::FcvtauD64
                | ArmOp::FcvtzsFixedD64
                | ArmOp::FcvtzuFixedD64
        ) {
            Type::I64
        } else if matches!(
            self,
            ArmOp::Fmaxnmv32
                | ArmOp::Fminnmv32
                | ArmOp::Fmaxv32
                | ArmOp::Fminv32
                | ArmOp::FrecpeS32
                | ArmOp::FrsqrteS32
                | ArmOp::Faddv32
                | ArmOp::Faddv32x2
                | ArmOp::FrintiS32
                | ArmOp::FmulxS32
                | ArmOp::FrecpsS32
                | ArmOp::FrsqrtsS32
                | ArmOp::ScvtfFixedS32
                | ArmOp::UcvtfFixedS32
        ) {
            Type::F32
        } else if matches!(
            self,
            ArmOp::FrecpeD64
                | ArmOp::FrsqrteD64
                | ArmOp::Faddv64
                | ArmOp::FrintiD64
                | ArmOp::FmulxD64
                | ArmOp::FrecpsD64
                | ArmOp::FrsqrtsD64
                | ArmOp::ScvtfFixedD64
                | ArmOp::UcvtfFixedD64
        ) {
            Type::F64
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
                out
            }
            ArmOp::Sqdmulh16 | ArmOp::Sqdmulh32 => {
                let lanes = if self == ArmOp::Sqdmulh16 { Lanes::I16x8 } else { Lanes::I32x4 };
                let bits = lanes.lane_bits();
                lanes.map2(a, b, |x, y| {
                    let sx = lanes.lane().sign_extend(x);
                    let sy = lanes.lane().sign_extend(y);
                    let product = sx * sy * 2;
                    let high = product >> bits;
                    let min = -(1i128 << (bits - 1));
                    let max = (1i128 << (bits - 1)) - 1;
                    (high.clamp(min, max) as u128) & lanes.lane().mask()
                })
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
                out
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
                acc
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
                (acc as u128) & mask
            }
            ArmOp::Uabd8 | ArmOp::Uabd16 | ArmOp::Uabd32 | ArmOp::Sabd8 | ArmOp::Sabd16 | ArmOp::Sabd32 => {
                let lanes = self.pairwise_lanes();
                let signed = matches!(self, ArmOp::Sabd8 | ArmOp::Sabd16 | ArmOp::Sabd32);
                lanes.map2(a, b, |x, y| {
                    let diff = if signed {
                        let sx = lanes.lane().sign_extend(x);
                        let sy = lanes.lane().sign_extend(y);
                        (sx - sy).unsigned_abs()
                    } else {
                        x.abs_diff(y)
                    };
                    diff & lanes.lane().mask()
                })
            }
            ArmOp::Uhadd8 | ArmOp::Uhadd16 | ArmOp::Uhadd32 | ArmOp::Shadd8 | ArmOp::Shadd16 | ArmOp::Shadd32 => {
                let lanes = self.pairwise_lanes();
                let signed = matches!(self, ArmOp::Shadd8 | ArmOp::Shadd16 | ArmOp::Shadd32);
                lanes.map2(a, b, |x, y| {
                    let sum = if signed {
                        lanes.lane().sign_extend(x) + lanes.lane().sign_extend(y)
                    } else {
                        x as i128 + y as i128
                    };
                    ((sum >> 1) as u128) & lanes.lane().mask()
                })
            }
            ArmOp::Rbit8 => {
                let mut out = 0u128;
                for i in 0..16u32 {
                    let byte = Lanes::I8x16.get(a, i) as u8;
                    let reversed = byte.reverse_bits();
                    out = Lanes::I8x16.set(out, i, u128::from(reversed));
                }
                out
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
                out
            }
            ArmOp::Fsqrt32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let bits = Lanes::F32x4.get(a, i) as u32;
                    let f = f32::from_bits(bits);
                    out = Lanes::F32x4.set(out, i, u128::from(f.sqrt().to_bits()));
                }
                out
            }
            ArmOp::Fsqrt64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let bits = Lanes::F64x2.get(a, i) as u64;
                    let f = f64::from_bits(bits);
                    out = Lanes::F64x2.set(out, i, u128::from(f.sqrt().to_bits()));
                }
                out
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
                out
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
                out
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
                out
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
                lanes.map2(a, b, |dst, src| (dst & !insert_mask) | ((src << shift) & insert_mask))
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
                out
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
                out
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
                out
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
                out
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
                out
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
                out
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
                acc & lanes.lane().mask()
            }
            ArmOp::Fmaxnmv32 | ArmOp::Fminnmv32 | ArmOp::Fmaxv32 | ArmOp::Fminv32 => {
                let mut acc = f32::from_bits(Lanes::F32x4.get(a, 0) as u32);
                for i in 1..4u32 {
                    let v = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    acc = match self {
                        ArmOp::Fmaxnmv32 => arm_fmaxnm_f32(acc, v),
                        ArmOp::Fminnmv32 => arm_fminnm_f32(acc, v),
                        ArmOp::Fmaxv32 => arm_fmax_f32(acc, v),
                        _ => arm_fmin_f32(acc, v),
                    };
                }
                u128::from(acc.to_bits())
            }
            ArmOp::Fmaxnm32 | ArmOp::Fminnm32 | ArmOp::Fmax32 | ArmOp::Fmin32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let x = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(b, i) as u32);
                    let r = match self {
                        ArmOp::Fmaxnm32 => arm_fmaxnm_f32(x, y),
                        ArmOp::Fminnm32 => arm_fminnm_f32(x, y),
                        ArmOp::Fmax32 => arm_fmax_f32(x, y),
                        _ => arm_fmin_f32(x, y),
                    };
                    out = Lanes::F32x4.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Fmaxnm64 | ArmOp::Fminnm64 | ArmOp::Fmax64 | ArmOp::Fmin64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    let y = f64::from_bits(Lanes::F64x2.get(b, i) as u64);
                    let r = match self {
                        ArmOp::Fmaxnm64 => arm_fmaxnm_f64(x, y),
                        ArmOp::Fminnm64 => arm_fminnm_f64(x, y),
                        ArmOp::Fmax64 => arm_fmax_f64(x, y),
                        _ => arm_fmin_f64(x, y),
                    };
                    out = Lanes::F64x2.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Fmaxp32 | ArmOp::Fminp32 | ArmOp::Fmaxnmp32 | ArmOp::Fminnmp32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let src = if i < 2 { a } else { b };
                    let pair = (i % 2) * 2;
                    let x = f32::from_bits(Lanes::F32x4.get(src, pair) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(src, pair + 1) as u32);
                    let r = match self {
                        ArmOp::Fmaxnmp32 => arm_fmaxnm_f32(x, y),
                        ArmOp::Fminnmp32 => arm_fminnm_f32(x, y),
                        ArmOp::Fmaxp32 => arm_fmax_f32(x, y),
                        _ => arm_fmin_f32(x, y),
                    };
                    out = Lanes::F32x4.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Fmaxp32x2 | ArmOp::Fminp32x2 | ArmOp::Fmaxnmp32x2 | ArmOp::Fminnmp32x2 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let src = if i == 0 { a } else { b };
                    let x = f32::from_bits(Lanes::F32x4.get(src, 0) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(src, 1) as u32);
                    let r = match self {
                        ArmOp::Fmaxnmp32x2 => arm_fmaxnm_f32(x, y),
                        ArmOp::Fminnmp32x2 => arm_fminnm_f32(x, y),
                        ArmOp::Fmaxp32x2 => arm_fmax_f32(x, y),
                        _ => arm_fmin_f32(x, y),
                    };
                    out = Lanes::F32x4.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Fmaxp64 | ArmOp::Fminp64 | ArmOp::Fmaxnmp64 | ArmOp::Fminnmp64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let src = if i == 0 { a } else { b };
                    let x = f64::from_bits(Lanes::F64x2.get(src, 0) as u64);
                    let y = f64::from_bits(Lanes::F64x2.get(src, 1) as u64);
                    let r = match self {
                        ArmOp::Fmaxnmp64 => arm_fmaxnm_f64(x, y),
                        ArmOp::Fminnmp64 => arm_fminnm_f64(x, y),
                        ArmOp::Fmaxp64 => arm_fmax_f64(x, y),
                        _ => arm_fmin_f64(x, y),
                    };
                    out = Lanes::F64x2.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Frintn32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let f = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from(f.round_ties_even().to_bits()));
                }
                out
            }
            ArmOp::Frintn64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let f = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from(f.round_ties_even().to_bits()));
                }
                out
            }
            ArmOp::Fcvtns32
            | ArmOp::Fcvtnu32
            | ArmOp::Fcvtps32
            | ArmOp::Fcvtpu32
            | ArmOp::Fcvtms32
            | ArmOp::Fcvtmu32
            | ArmOp::Fcvtzs32
            | ArmOp::Fcvtzu32
            | ArmOp::Fcvtas32
            | ArmOp::Fcvtau32 => {
                let mut out = 0u128;
                let signed = matches!(
                    self,
                    ArmOp::Fcvtns32 | ArmOp::Fcvtps32 | ArmOp::Fcvtms32 | ArmOp::Fcvtzs32 | ArmOp::Fcvtas32
                );
                for i in 0..4u32 {
                    let f = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    let r = match self {
                        ArmOp::Fcvtns32 | ArmOp::Fcvtnu32 => f.round_ties_even(),
                        ArmOp::Fcvtps32 | ArmOp::Fcvtpu32 => f.ceil(),
                        ArmOp::Fcvtms32 | ArmOp::Fcvtmu32 => f.floor(),
                        ArmOp::Fcvtzs32 | ArmOp::Fcvtzu32 => f.trunc(),
                        _ => f.round(),
                    };
                    let bits = if signed {
                        if r.is_nan() { 0u32 } else { (r as i32) as u32 }
                    } else if r.is_nan() {
                        0u32
                    } else {
                        r as u32
                    };
                    out = Lanes::I32x4.set(out, i, u128::from(bits));
                }
                out
            }
            ArmOp::Fcvtns64
            | ArmOp::Fcvtnu64
            | ArmOp::Fcvtps64
            | ArmOp::Fcvtpu64
            | ArmOp::Fcvtms64
            | ArmOp::Fcvtmu64
            | ArmOp::Fcvtzs64
            | ArmOp::Fcvtzu64
            | ArmOp::Fcvtas64
            | ArmOp::Fcvtau64 => {
                let mut out = 0u128;
                let signed = matches!(
                    self,
                    ArmOp::Fcvtns64 | ArmOp::Fcvtps64 | ArmOp::Fcvtms64 | ArmOp::Fcvtzs64 | ArmOp::Fcvtas64
                );
                for i in 0..2u32 {
                    let f = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    let r = match self {
                        ArmOp::Fcvtns64 | ArmOp::Fcvtnu64 => f.round_ties_even(),
                        ArmOp::Fcvtps64 | ArmOp::Fcvtpu64 => f.ceil(),
                        ArmOp::Fcvtms64 | ArmOp::Fcvtmu64 => f.floor(),
                        ArmOp::Fcvtzs64 | ArmOp::Fcvtzu64 => f.trunc(),
                        _ => f.round(),
                    };
                    let bits = if signed {
                        if r.is_nan() { 0u64 } else { (r as i64) as u64 }
                    } else if r.is_nan() {
                        0u64
                    } else {
                        r as u64
                    };
                    out = Lanes::I64x2.set(out, i, u128::from(bits));
                }
                out
            }
            ArmOp::Frecpe32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let f = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from((1.0f32 / f).to_bits()));
                }
                out
            }
            ArmOp::Frecpe64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let f = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from((1.0f64 / f).to_bits()));
                }
                out
            }
            ArmOp::Frsqrte32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let f = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from((1.0f32 / f.sqrt()).to_bits()));
                }
                out
            }
            ArmOp::Frsqrte64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let f = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from((1.0f64 / f.sqrt()).to_bits()));
                }
                out
            }
            ArmOp::FcvtnsS32
            | ArmOp::FcvtnuS32
            | ArmOp::FcvtpsS32
            | ArmOp::FcvtpuS32
            | ArmOp::FcvtmsS32
            | ArmOp::FcvtmuS32
            | ArmOp::FcvtzsS32
            | ArmOp::FcvtzuS32
            | ArmOp::FcvtasS32
            | ArmOp::FcvtauS32 => {
                let signed = matches!(
                    self,
                    ArmOp::FcvtnsS32 | ArmOp::FcvtpsS32 | ArmOp::FcvtmsS32 | ArmOp::FcvtzsS32 | ArmOp::FcvtasS32
                );
                let f = f32::from_bits(a as u32);
                let r = match self {
                    ArmOp::FcvtnsS32 | ArmOp::FcvtnuS32 => f.round_ties_even(),
                    ArmOp::FcvtpsS32 | ArmOp::FcvtpuS32 => f.ceil(),
                    ArmOp::FcvtmsS32 | ArmOp::FcvtmuS32 => f.floor(),
                    ArmOp::FcvtzsS32 | ArmOp::FcvtzuS32 => f.trunc(),
                    _ => f.round(),
                };
                let bits = if signed {
                    if r.is_nan() { 0u32 } else { (r as i32) as u32 }
                } else if r.is_nan() {
                    0u32
                } else {
                    r as u32
                };
                u128::from(bits)
            }
            ArmOp::FcvtnsD64
            | ArmOp::FcvtnuD64
            | ArmOp::FcvtpsD64
            | ArmOp::FcvtpuD64
            | ArmOp::FcvtmsD64
            | ArmOp::FcvtmuD64
            | ArmOp::FcvtzsD64
            | ArmOp::FcvtzuD64
            | ArmOp::FcvtasD64
            | ArmOp::FcvtauD64 => {
                let signed = matches!(
                    self,
                    ArmOp::FcvtnsD64 | ArmOp::FcvtpsD64 | ArmOp::FcvtmsD64 | ArmOp::FcvtzsD64 | ArmOp::FcvtasD64
                );
                let f = f64::from_bits(a as u64);
                let r = match self {
                    ArmOp::FcvtnsD64 | ArmOp::FcvtnuD64 => f.round_ties_even(),
                    ArmOp::FcvtpsD64 | ArmOp::FcvtpuD64 => f.ceil(),
                    ArmOp::FcvtmsD64 | ArmOp::FcvtmuD64 => f.floor(),
                    ArmOp::FcvtzsD64 | ArmOp::FcvtzuD64 => f.trunc(),
                    _ => f.round(),
                };
                let bits = if signed {
                    if r.is_nan() { 0u64 } else { (r as i64) as u64 }
                } else if r.is_nan() {
                    0u64
                } else {
                    r as u64
                };
                u128::from(bits)
            }
            ArmOp::FrecpeS32 => u128::from((1.0f32 / f32::from_bits(a as u32)).to_bits()),
            ArmOp::FrecpeD64 => u128::from((1.0f64 / f64::from_bits(a as u64)).to_bits()),
            ArmOp::FrsqrteS32 => u128::from((1.0f32 / f32::from_bits(a as u32).sqrt()).to_bits()),
            ArmOp::FrsqrteD64 => u128::from((1.0f64 / f64::from_bits(a as u64).sqrt()).to_bits()),
            ArmOp::Faddv32 => {
                let f0 = f32::from_bits(Lanes::F32x4.get(a, 0) as u32);
                let f1 = f32::from_bits(Lanes::F32x4.get(a, 1) as u32);
                let f2 = f32::from_bits(Lanes::F32x4.get(a, 2) as u32);
                let f3 = f32::from_bits(Lanes::F32x4.get(a, 3) as u32);
                u128::from(((f0 + f1) + (f2 + f3)).to_bits())
            }
            ArmOp::Faddv32x2 => {
                let f0 = f32::from_bits(Lanes::F32x4.get(a, 0) as u32);
                let f1 = f32::from_bits(Lanes::F32x4.get(a, 1) as u32);
                u128::from((f0 + f1).to_bits())
            }
            ArmOp::Faddv64 => {
                let f0 = f64::from_bits(Lanes::F64x2.get(a, 0) as u64);
                let f1 = f64::from_bits(Lanes::F64x2.get(a, 1) as u64);
                u128::from((f0 + f1).to_bits())
            }
            ArmOp::Faddp32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let src = if i < 2 { a } else { b };
                    let pair = (i % 2) * 2;
                    let x = f32::from_bits(Lanes::F32x4.get(src, pair) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(src, pair + 1) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from((x + y).to_bits()));
                }
                out
            }
            ArmOp::Faddp32x2 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let src = if i == 0 { a } else { b };
                    let x = f32::from_bits(Lanes::F32x4.get(src, 0) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(src, 1) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from((x + y).to_bits()));
                }
                out
            }
            ArmOp::Faddp64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let src = if i == 0 { a } else { b };
                    let x = f64::from_bits(Lanes::F64x2.get(src, 0) as u64);
                    let y = f64::from_bits(Lanes::F64x2.get(src, 1) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from((x + y).to_bits()));
                }
                out
            }
            ArmOp::Frinti32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let f = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from(f.round_ties_even().to_bits()));
                }
                out
            }
            ArmOp::Frinti64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let f = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from(f.round_ties_even().to_bits()));
                }
                out
            }
            ArmOp::FrintiS32 => u128::from(f32::from_bits(a as u32).round_ties_even().to_bits()),
            ArmOp::FrintiD64 => u128::from(f64::from_bits(a as u64).round_ties_even().to_bits()),
            ArmOp::Fabd32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let x = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(b, i) as u32);
                    out = Lanes::F32x4.set(out, i, u128::from((x - y).abs().to_bits()));
                }
                out
            }
            ArmOp::Fabd64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    let y = f64::from_bits(Lanes::F64x2.get(b, i) as u64);
                    out = Lanes::F64x2.set(out, i, u128::from((x - y).abs().to_bits()));
                }
                out
            }
            ArmOp::Fmulx32 | ArmOp::Frecps32 | ArmOp::Frsqrts32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let x = f32::from_bits(Lanes::F32x4.get(a, i) as u32);
                    let y = f32::from_bits(Lanes::F32x4.get(b, i) as u32);
                    let r = eval_neon_fp32(self, x, y);
                    out = Lanes::F32x4.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::Fmulx64 | ArmOp::Frecps64 | ArmOp::Frsqrts64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    let y = f64::from_bits(Lanes::F64x2.get(b, i) as u64);
                    let r = eval_neon_fp64(self, x, y);
                    out = Lanes::F64x2.set(out, i, u128::from(r.to_bits()));
                }
                out
            }
            ArmOp::FmulxS32 | ArmOp::FrecpsS32 | ArmOp::FrsqrtsS32 => {
                let x = f32::from_bits(a as u32);
                let y = f32::from_bits(b as u32);
                u128::from(eval_neon_fp32(self, x, y).to_bits())
            }
            ArmOp::FmulxD64 | ArmOp::FrecpsD64 | ArmOp::FrsqrtsD64 => {
                let x = f64::from_bits(a as u64);
                let y = f64::from_bits(b as u64);
                u128::from(eval_neon_fp64(self, x, y).to_bits())
            }
            ArmOp::Facge32 | ArmOp::Facgt32 => {
                let mut out = 0u128;
                for i in 0..4u32 {
                    let x = f32::from_bits(Lanes::F32x4.get(a, i) as u32).abs();
                    let y = f32::from_bits(Lanes::F32x4.get(b, i) as u32).abs();
                    let ok = if self == ArmOp::Facge32 { x >= y } else { x > y };
                    out = Lanes::I32x4.set(out, i, if ok { 0xffff_ffff } else { 0 });
                }
                out
            }
            ArmOp::Facge64 | ArmOp::Facgt64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64).abs();
                    let y = f64::from_bits(Lanes::F64x2.get(b, i) as u64).abs();
                    let ok = if self == ArmOp::Facge64 { x >= y } else { x > y };
                    out = Lanes::I64x2.set(out, i, if ok { 0xffff_ffff_ffff_ffff } else { 0 });
                }
                out
            }
            ArmOp::Fcvtxn64 => {
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64);
                    out = Lanes::F32x4.set(out, i, u128::from(f64_to_f32_round_odd(x).to_bits()));
                }
                out
            }
            ArmOp::FcvtzsFixed32 | ArmOp::FcvtzuFixed32 => {
                let fbits = (b as u32).clamp(1, 32) as i32;
                let scale = f64::from_bits((1023u64 + fbits as u64) << 52);
                let signed = self == ArmOp::FcvtzsFixed32;
                let mut out = 0u128;
                for i in 0..4u32 {
                    let x = f64::from(f32::from_bits(Lanes::F32x4.get(a, i) as u32)) * scale;
                    let bits = if x.is_nan() {
                        0u32
                    } else if signed {
                        (x.trunc() as i32) as u32
                    } else {
                        x.trunc() as u32
                    };
                    out = Lanes::I32x4.set(out, i, u128::from(bits));
                }
                out
            }
            ArmOp::FcvtzsFixed64 | ArmOp::FcvtzuFixed64 => {
                let fbits = (b as u32).clamp(1, 64) as i32;
                let scale = f64::from_bits((1023u64 + fbits as u64) << 52);
                let signed = self == ArmOp::FcvtzsFixed64;
                let mut out = 0u128;
                for i in 0..2u32 {
                    let x = f64::from_bits(Lanes::F64x2.get(a, i) as u64) * scale;
                    let bits = if x.is_nan() {
                        0u64
                    } else if signed {
                        (x.trunc() as i64) as u64
                    } else {
                        x.trunc() as u64
                    };
                    out = Lanes::I64x2.set(out, i, u128::from(bits));
                }
                out
            }
            ArmOp::ScvtfFixed32 | ArmOp::UcvtfFixed32 => {
                let fbits = (b as u32).clamp(1, 32) as u64;
                let scale = f64::from_bits((1023u64 - fbits) << 52);
                let signed = self == ArmOp::ScvtfFixed32;
                let mut out = 0u128;
                for i in 0..4u32 {
                    let raw = Lanes::I32x4.get(a, i) as u32;
                    let f = if signed { f64::from(raw as i32) } else { f64::from(raw) } * scale;
                    out = Lanes::F32x4.set(out, i, u128::from((f as f32).to_bits()));
                }
                out
            }
            ArmOp::ScvtfFixed64 | ArmOp::UcvtfFixed64 => {
                let fbits = (b as u32).clamp(1, 64) as u64;
                let scale = f64::from_bits((1023u64 - fbits) << 52);
                let signed = self == ArmOp::ScvtfFixed64;
                let mut out = 0u128;
                for i in 0..2u32 {
                    let raw = Lanes::I64x2.get(a, i) as u64;
                    let f = if signed { (raw as i64) as f64 } else { raw as f64 } * scale;
                    out = Lanes::F64x2.set(out, i, u128::from(f.to_bits()));
                }
                out
            }
            ArmOp::FcvtzsFixedS32 | ArmOp::FcvtzuFixedS32 => {
                let fbits = (b as u32).clamp(1, 32) as u64;
                let scale = f64::from_bits((1023u64 + fbits) << 52);
                let x = f64::from(f32::from_bits(a as u32)) * scale;
                let bits = if x.is_nan() {
                    0u32
                } else if self == ArmOp::FcvtzsFixedS32 {
                    (x.trunc() as i32) as u32
                } else {
                    x.trunc() as u32
                };
                u128::from(bits)
            }
            ArmOp::FcvtzsFixedD64 | ArmOp::FcvtzuFixedD64 => {
                let fbits = (b as u32).clamp(1, 64) as u64;
                let scale = f64::from_bits((1023u64 + fbits) << 52);
                let x = f64::from_bits(a as u64) * scale;
                let bits = if x.is_nan() {
                    0u64
                } else if self == ArmOp::FcvtzsFixedD64 {
                    (x.trunc() as i64) as u64
                } else {
                    x.trunc() as u64
                };
                u128::from(bits)
            }
            ArmOp::ScvtfFixedS32 | ArmOp::UcvtfFixedS32 => {
                let fbits = (b as u32).clamp(1, 32) as u64;
                let scale = f64::from_bits((1023u64 - fbits) << 52);
                let raw = a as u32;
                let f = if self == ArmOp::ScvtfFixedS32 {
                    f64::from(raw as i32)
                } else {
                    f64::from(raw)
                } * scale;
                u128::from((f as f32).to_bits())
            }
            ArmOp::ScvtfFixedD64 | ArmOp::UcvtfFixedD64 => {
                let fbits = (b as u32).clamp(1, 64) as u64;
                let scale = f64::from_bits((1023u64 - fbits) << 52);
                let raw = a as u64;
                let f = if self == ArmOp::ScvtfFixedD64 {
                    (raw as i64) as f64
                } else {
                    raw as f64
                } * scale;
                u128::from(f.to_bits())
            }
            ArmOp::Sqshl8
            | ArmOp::Sqshl16
            | ArmOp::Sqshl32
            | ArmOp::Sqshl64
            | ArmOp::Uqshl8
            | ArmOp::Uqshl16
            | ArmOp::Uqshl32
            | ArmOp::Uqshl64
            | ArmOp::Srshl8
            | ArmOp::Srshl16
            | ArmOp::Srshl32
            | ArmOp::Srshl64
            | ArmOp::Urshl8
            | ArmOp::Urshl16
            | ArmOp::Urshl32
            | ArmOp::Urshl64
            | ArmOp::Sqrshl8
            | ArmOp::Sqrshl16
            | ArmOp::Sqrshl32
            | ArmOp::Sqrshl64
            | ArmOp::Uqrshl8
            | ArmOp::Uqrshl16
            | ArmOp::Uqrshl32
            | ArmOp::Uqrshl64 => {
                let lanes = match self {
                    ArmOp::Sqshl8 | ArmOp::Uqshl8 | ArmOp::Srshl8 | ArmOp::Urshl8 | ArmOp::Sqrshl8 | ArmOp::Uqrshl8 => Lanes::I8x16,
                    ArmOp::Sqshl16 | ArmOp::Uqshl16 | ArmOp::Srshl16 | ArmOp::Urshl16 | ArmOp::Sqrshl16 | ArmOp::Uqrshl16 => Lanes::I16x8,
                    ArmOp::Sqshl32 | ArmOp::Uqshl32 | ArmOp::Srshl32 | ArmOp::Urshl32 | ArmOp::Sqrshl32 | ArmOp::Uqrshl32 => Lanes::I32x4,
                    _ => Lanes::I64x2,
                };
                let signed = matches!(
                    self,
                    ArmOp::Sqshl8
                        | ArmOp::Sqshl16
                        | ArmOp::Sqshl32
                        | ArmOp::Sqshl64
                        | ArmOp::Srshl8
                        | ArmOp::Srshl16
                        | ArmOp::Srshl32
                        | ArmOp::Srshl64
                        | ArmOp::Sqrshl8
                        | ArmOp::Sqrshl16
                        | ArmOp::Sqrshl32
                        | ArmOp::Sqrshl64
                );
                let sat = matches!(
                    self,
                    ArmOp::Sqshl8
                        | ArmOp::Sqshl16
                        | ArmOp::Sqshl32
                        | ArmOp::Sqshl64
                        | ArmOp::Uqshl8
                        | ArmOp::Uqshl16
                        | ArmOp::Uqshl32
                        | ArmOp::Uqshl64
                        | ArmOp::Sqrshl8
                        | ArmOp::Sqrshl16
                        | ArmOp::Sqrshl32
                        | ArmOp::Sqrshl64
                        | ArmOp::Uqrshl8
                        | ArmOp::Uqrshl16
                        | ArmOp::Uqrshl32
                        | ArmOp::Uqrshl64
                );
                let round = matches!(
                    self,
                    ArmOp::Srshl8
                        | ArmOp::Srshl16
                        | ArmOp::Srshl32
                        | ArmOp::Srshl64
                        | ArmOp::Urshl8
                        | ArmOp::Urshl16
                        | ArmOp::Urshl32
                        | ArmOp::Urshl64
                        | ArmOp::Sqrshl8
                        | ArmOp::Sqrshl16
                        | ArmOp::Sqrshl32
                        | ArmOp::Sqrshl64
                        | ArmOp::Uqrshl8
                        | ArmOp::Uqrshl16
                        | ArmOp::Uqrshl32
                        | ArmOp::Uqrshl64
                );
                lanes.map2(a, b, |x, y| eval_var_shift(lanes.lane(), x, (y as u8) as i8, signed, sat, round))
            }
            ArmOp::Shsub8 | ArmOp::Shsub16 | ArmOp::Shsub32 | ArmOp::Uhsub8 | ArmOp::Uhsub16 | ArmOp::Uhsub32 => {
                let lanes = match self {
                    ArmOp::Shsub8 | ArmOp::Uhsub8 => Lanes::I8x16,
                    ArmOp::Shsub16 | ArmOp::Uhsub16 => Lanes::I16x8,
                    _ => Lanes::I32x4,
                };
                let signed = matches!(self, ArmOp::Shsub8 | ArmOp::Shsub16 | ArmOp::Shsub32);
                lanes.map2(a, b, |x, y| {
                    let diff = if signed {
                        lanes.lane().sign_extend(x) - lanes.lane().sign_extend(y)
                    } else {
                        x as i128 - y as i128
                    };
                    ((diff >> 1) as u128) & lanes.lane().mask()
                })
            }
            ArmOp::Sqabs8
            | ArmOp::Sqabs16
            | ArmOp::Sqabs32
            | ArmOp::Sqabs64
            | ArmOp::Sqneg8
            | ArmOp::Sqneg16
            | ArmOp::Sqneg32
            | ArmOp::Sqneg64 => {
                let lanes = match self {
                    ArmOp::Sqabs8 | ArmOp::Sqneg8 => Lanes::I8x16,
                    ArmOp::Sqabs16 | ArmOp::Sqneg16 => Lanes::I16x8,
                    ArmOp::Sqabs32 | ArmOp::Sqneg32 => Lanes::I32x4,
                    _ => Lanes::I64x2,
                };
                let is_abs = matches!(self, ArmOp::Sqabs8 | ArmOp::Sqabs16 | ArmOp::Sqabs32 | ArmOp::Sqabs64);
                let bits = lanes.lane_bits();
                let smin = -(1i128 << (bits - 1));
                let smax = (1i128 << (bits - 1)) - 1;
                let mut out = 0u128;
                for i in 0..lanes.count() {
                    let x = lanes.lane().sign_extend(lanes.get(a, i));
                    let r = if is_abs { x.abs() } else { -x }.clamp(smin, smax);
                    out = lanes.set(out, i, (r as u128) & lanes.lane().mask());
                }
                out
            }
            ArmOp::Cls8 | ArmOp::Cls16 | ArmOp::Cls32 => {
                let lanes = match self {
                    ArmOp::Cls8 => Lanes::I8x16,
                    ArmOp::Cls16 => Lanes::I16x8,
                    _ => Lanes::I32x4,
                };
                let bits = lanes.lane_bits();
                let mask = lanes.lane().mask();
                let mut out = 0u128;
                for i in 0..lanes.count() {
                    let raw = lanes.get(a, i);
                    let sign_ext = if (raw >> (bits - 1)) & 1 != 0 { mask } else { 0 };
                    let diff = (raw ^ sign_ext) & mask;
                    let lz = if diff == 0 { bits } else { bits - 1 - (127 - diff.leading_zeros()) };
                    out = lanes.set(out, i, u128::from(lz - 1));
                }
                out
            }
            ArmOp::Sqdmull16 | ArmOp::Sqdmull32 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Sqdmull16 => (Lanes::I16x8, Lanes::I32x4),
                    _ => (Lanes::I32x4, Lanes::I64x2),
                };
                let dst_bits = dst_lanes.lane_bits();
                let smin = -(1i128 << (dst_bits - 1));
                let smax = (1i128 << (dst_bits - 1)) - 1;
                let mut out = 0u128;
                for i in 0..dst_lanes.count() {
                    let x = src_lanes.lane().sign_extend(src_lanes.get(a, i));
                    let y = src_lanes.lane().sign_extend(src_lanes.get(b, i));
                    let prod = (x * y * 2).clamp(smin, smax);
                    out = dst_lanes.set(out, i, (prod as u128) & dst_lanes.lane().mask());
                }
                out
            }
            ArmOp::Rshrn16 | ArmOp::Rshrn32 | ArmOp::Rshrn64 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Rshrn16 => (Lanes::I16x8, Lanes::I8x16),
                    ArmOp::Rshrn32 => (Lanes::I32x4, Lanes::I16x8),
                    _ => (Lanes::I64x2, Lanes::I32x4),
                };
                let shift = (b as u32).clamp(1, dst_lanes.lane_bits());
                let half = 1u128 << (shift - 1);
                let mut out = 0u128;
                for i in 0..src_lanes.count() {
                    let v = (src_lanes.get(a, i).wrapping_add(half)) >> shift;
                    out = dst_lanes.set(out, i, v & dst_lanes.lane().mask());
                }
                out
            }
            ArmOp::Raddhn16 | ArmOp::Raddhn32 | ArmOp::Raddhn64 | ArmOp::Rsubhn16 | ArmOp::Rsubhn32 | ArmOp::Rsubhn64 => {
                let (src_lanes, dst_lanes) = match self {
                    ArmOp::Raddhn16 | ArmOp::Rsubhn16 => (Lanes::I16x8, Lanes::I8x16),
                    ArmOp::Raddhn32 | ArmOp::Rsubhn32 => (Lanes::I32x4, Lanes::I16x8),
                    _ => (Lanes::I64x2, Lanes::I32x4),
                };
                let is_add = matches!(self, ArmOp::Raddhn16 | ArmOp::Raddhn32 | ArmOp::Raddhn64);
                let w = dst_lanes.lane_bits();
                let half = 1u128 << (w - 1);
                let mut out = 0u128;
                for i in 0..src_lanes.count() {
                    let x = src_lanes.get(a, i);
                    let y = src_lanes.get(b, i);
                    let raw = if is_add {
                        x.wrapping_add(y).wrapping_add(half)
                    } else {
                        x.wrapping_sub(y).wrapping_add(half)
                    };
                    out = dst_lanes.set(out, i, (raw >> w) & dst_lanes.lane().mask());
                }
                out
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

fn arm_fminnm_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() && b.is_nan() {
        f32::NAN
    } else if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_negative() || b.is_sign_negative() { -0.0 } else { 0.0 }
    } else if a < b {
        a
    } else {
        b
    }
}

fn arm_fmaxnm_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() && b.is_nan() {
        f32::NAN
    } else if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_positive() || b.is_sign_positive() { 0.0 } else { -0.0 }
    } else if a > b {
        a
    } else {
        b
    }
}

fn arm_fmin_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() { a + b } else { arm_fminnm_f32(a, b) }
}

fn arm_fmax_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() { a + b } else { arm_fmaxnm_f32(a, b) }
}

fn arm_fminnm_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() && b.is_nan() {
        f64::NAN
    } else if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_negative() || b.is_sign_negative() { -0.0 } else { 0.0 }
    } else if a < b {
        a
    } else {
        b
    }
}

fn arm_fmaxnm_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() && b.is_nan() {
        f64::NAN
    } else if a.is_nan() {
        b
    } else if b.is_nan() {
        a
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_positive() || b.is_sign_positive() { 0.0 } else { -0.0 }
    } else if a > b {
        a
    } else {
        b
    }
}

fn arm_fmin_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() { a + b } else { arm_fminnm_f64(a, b) }
}

fn arm_fmax_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() { a + b } else { arm_fmaxnm_f64(a, b) }
}

fn eval_neon_fp32(op: ArmOp, x: f32, y: f32) -> f32 {
    let zero_inf = (x == 0.0 && y.is_infinite()) || (x.is_infinite() && y == 0.0);
    match op {
        ArmOp::Fmulx32 | ArmOp::FmulxS32 => {
            if zero_inf {
                if x.is_sign_negative() ^ y.is_sign_negative() { -2.0 } else { 2.0 }
            } else {
                x * y
            }
        }
        ArmOp::Frecps32 | ArmOp::FrecpsS32 => {
            if zero_inf {
                2.0
            } else {
                (-x).mul_add(y, 2.0)
            }
        }
        _ => {
            if zero_inf {
                1.5
            } else {
                (-x).mul_add(y, 3.0) * 0.5
            }
        }
    }
}

fn eval_neon_fp64(op: ArmOp, x: f64, y: f64) -> f64 {
    let zero_inf = (x == 0.0 && y.is_infinite()) || (x.is_infinite() && y == 0.0);
    match op {
        ArmOp::Fmulx64 | ArmOp::FmulxD64 => {
            if zero_inf {
                if x.is_sign_negative() ^ y.is_sign_negative() { -2.0 } else { 2.0 }
            } else {
                x * y
            }
        }
        ArmOp::Frecps64 | ArmOp::FrecpsD64 => {
            if zero_inf {
                2.0
            } else {
                (-x).mul_add(y, 2.0)
            }
        }
        _ => {
            if zero_inf {
                1.5
            } else {
                (-x).mul_add(y, 3.0) * 0.5
            }
        }
    }
}

fn f64_to_f32_round_odd(x: f64) -> f32 {
    if !x.is_finite() || x == 0.0 {
        return x as f32;
    }
    let sign = if x.is_sign_negative() { 0x8000_0000u32 } else { 0u32 };
    let ax = x.abs();
    let f = ax as f32;
    if f.is_infinite() {
        return f32::from_bits(sign | f32::MAX.to_bits());
    }
    if f == 0.0 {
        return f32::from_bits(sign | 1);
    }
    let exact = f64::from(f);
    if exact == ax {
        return f32::from_bits(sign | f.to_bits());
    }
    let bits = f.to_bits();
    let adjusted = if exact > ax { bits - 1 } else { bits };
    f32::from_bits(sign | adjusted | 1)
}

fn eval_var_shift(ty: Type, raw: u128, shift: i8, signed: bool, sat: bool, round: bool) -> u128 {
    let bits = ty.bits();
    let mask = ty.mask();
    let s = i32::from(shift);
    if s >= 0 {
        let l = s as u32;
        if !sat {
            if l >= bits { 0 } else { (raw << l) & mask }
        } else if signed {
            let v = ty.sign_extend(raw);
            let smin = -(1i128 << (bits - 1));
            let smax = (1i128 << (bits - 1)) - 1;
            let r = if v == 0 {
                0
            } else if l >= bits {
                if v > 0 { smax } else { smin }
            } else {
                (v << l).clamp(smin, smax)
            };
            (r as u128) & mask
        } else {
            let umax = mask;
            let r = if raw == 0 {
                0
            } else if l >= bits {
                umax
            } else {
                (raw << l).min(umax)
            };
            r & mask
        }
    } else {
        let r = (-s) as u32;
        if signed {
            let v = ty.sign_extend(raw);
            if round {
                if r >= bits {
                    0
                } else {
                    let half = 1i128 << (r - 1);
                    (((v + half) >> r) as u128) & mask
                }
            } else if r >= bits {
                ((v >> (bits - 1)) as u128) & mask
            } else {
                ((v >> r) as u128) & mask
            }
        } else if round {
            if r > bits {
                0
            } else {
                let half = 1u128 << (r - 1);
                ((raw + half) >> r) & mask
            }
        } else if r >= bits {
            0
        } else {
            (raw >> r) & mask
        }
    }
}
