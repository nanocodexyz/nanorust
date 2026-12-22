// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c53_djs_libm_widen_mul_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c53_djs_libm_widen_mul_bin" | FileCheck "%s"
// CHECK: c53-djs-libm-widen-mul-ok

pub trait CastInto<T>: Copy {
    fn cast(self) -> T;
}

impl CastInto<u16> for u8 {
    fn cast(self) -> u16 {
        self as u16
    }
}

impl CastInto<i32> for u8 {
    fn cast(self) -> i32 {
        self as i32
    }
}

impl CastInto<u32> for u16 {
    fn cast(self) -> u32 {
        self as u32
    }
}

impl CastInto<i32> for u16 {
    fn cast(self) -> i32 {
        self as i32
    }
}

impl CastInto<u64> for u32 {
    fn cast(self) -> u64 {
        self as u64
    }
}

impl CastInto<i32> for u32 {
    fn cast(self) -> i32 {
        self as i32
    }
}

impl CastInto<u32> for u64 {
    fn cast(self) -> u32 {
        self as u32
    }
}

impl CastInto<u16> for u32 {
    fn cast(self) -> u16 {
        self as u16
    }
}

impl CastInto<u8> for u16 {
    fn cast(self) -> u8 {
        self as u8
    }
}

pub trait MinInt: Copy {
    const BITS: u32;
    const ZERO: Self;
}

impl MinInt for u8 {
    const BITS: u32 = 8;
    const ZERO: Self = 0;
}

impl MinInt for u16 {
    const BITS: u32 = 16;
    const ZERO: Self = 0;
}

impl MinInt for u32 {
    const BITS: u32 = 32;
    const ZERO: Self = 0;
}

impl MinInt for u64 {
    const BITS: u32 = 64;
    const ZERO: Self = 0;
}

pub trait HInt: MinInt {
    type D: DInt<H = Self>;
    fn widen(self) -> Self::D;
    fn widen_mul(self, rhs: Self) -> Self::D;
}

pub trait DInt: MinInt {
    type H: HInt<D = Self>;
    fn lo(self) -> Self::H;
    fn hi(self) -> Self::H;
}

impl HInt for u8 {
    type D = u16;
    fn widen(self) -> u16 {
        self as u16
    }
    fn widen_mul(self, rhs: Self) -> Self::D {
        self.widen().wrapping_mul(rhs.widen())
    }
}

impl DInt for u16 {
    type H = u8;
    fn lo(self) -> u8 {
        self as u8
    }
    fn hi(self) -> u8 {
        (self >> 8) as u8
    }
}

impl HInt for u16 {
    type D = u32;
    fn widen(self) -> u32 {
        self as u32
    }
    fn widen_mul(self, rhs: Self) -> Self::D {
        self.widen().wrapping_mul(rhs.widen())
    }
}

impl DInt for u32 {
    type H = u16;
    fn lo(self) -> u16 {
        self as u16
    }
    fn hi(self) -> u16 {
        (self >> 16) as u16
    }
}

impl HInt for u32 {
    type D = u64;
    fn widen(self) -> u64 {
        self as u64
    }
    fn widen_mul(self, rhs: Self) -> Self::D {
        self.widen().wrapping_mul(rhs.widen())
    }
}

impl DInt for u64 {
    type H = u32;
    fn lo(self) -> u32 {
        self as u32
    }
    fn hi(self) -> u32 {
        (self >> 32) as u32
    }
}

pub trait MultiCast: CastInto<u16> + CastInto<i32> {
    fn as_u16(self) -> u16 {
        self.cast()
    }
    fn as_i32(self) -> i32 {
        self.cast()
    }
}

impl MultiCast for u8 {}

pub trait FloatInfo: Copy + core::ops::MulAssign {
    const SIG_BITS: u32;
    const EXP_BITS: u32 = 64 - Self::SIG_BITS - 1;
    const EXP_BIAS: i32 = (1 << (Self::EXP_BITS - 1)) - 1;
}

impl FloatInfo for f64 {
    const SIG_BITS: u32 = 52;
}

struct Norm<F>(F);

impl<F: FloatInfo> Norm<F> {
    const DOUBLE_BIAS: i32 = F::EXP_BIAS * 2;
    fn scale(mut self, factor: F) -> (F, i32) {
        self.0 *= factor;
        (self.0, Self::DOUBLE_BIAS)
    }
}

const fn parse_dec_sum(mut bytes: &[u8]) -> u32 {
    let mut acc = 0u32;
    while let [first, ref rest @ ..] = *bytes {
        acc = match first {
            b'0'..=b'9' => acc * 10 + (first - b'0') as u32,
            _ => acc,
        };
        bytes = rest;
    }
    acc
}

const PARSED_VAL: u32 = {
    const INPUT: &[u8] = b"2048";
    parse_dec_sum(INPUT)
};

const ZERO_COUNT: u32 = 0x00ff_00ffu32.count_zeros();
const F64_BITS_CONST: u64 = unsafe { core::mem::transmute::<f64, u64>(1.5f64) };
const LABEL_CSTR: &core::ffi::CStr = c"libm";

fn main() {
    let p8 = 200u8.widen_mul(150u8);
    assert_eq!(p8, 30000u16);
    assert_eq!(p8.hi(), (30000u16 >> 8) as u8);
    assert_eq!(p8.lo(), (30000u16 & 0xff) as u8);

    let p16 = 50000u16.widen_mul(40000u16);
    assert_eq!(p16, 2_000_000_000u32);

    let p32 = 1_000_000u32.widen_mul(3_000_000u32);
    assert_eq!(p32, 3_000_000_000_000u64);

    assert_eq!(77u8.as_u16(), 77u16);
    assert_eq!(77u8.as_i32(), 77i32);

    let (scaled, double_bias) = Norm(2.5f64).scale(4.0f64);
    assert_eq!(scaled, 10.0f64);
    assert_eq!(double_bias, 2046);
    assert_eq!(<f64 as FloatInfo>::EXP_BITS, 11);

    assert_eq!(PARSED_VAL, 2048);
    assert_eq!(ZERO_COUNT, 16);
    assert_eq!(F64_BITS_CONST, 1.5f64.to_bits());
    assert_eq!(LABEL_CSTR.to_bytes(), b"libm");

    println!("c53-djs-libm-widen-mul-ok");
}
