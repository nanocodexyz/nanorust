// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C target-feature=+sse4.1,+ssse3,+avx2,+avx --cfg=check_v3 %backend --emit=obj -o "%t.v3.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.v3.o" | %FileCheck "%s" --check-prefix=V3
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C target-feature=-popcnt,-sse4.1 --cfg=check_base %backend --emit=obj -o "%t.base.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.base.o" | %FileCheck "%s" --check-prefix=BASE
// RUN: %llvm-objdump --dwarf=frames "%t.base.o" | %FileCheck "%s" --check-prefix=EH
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

#![feature(portable_simd)]

use core::arch::asm;
use core::arch::x86_64::*;
#[cfg(not(any(check_v3, check_base)))]
use core::simd::Simd;
use core::simd::{f32x1, i16x2, u8x2, u8x4};

#[unsafe(no_mangle)]
static ISSUE55_STATIC: u64 = 0x1122_3344_5566_7788;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn issue55_callee(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(7)
}

// V3-LABEL: <t_f32_ceil>:
// V3-NOT: callq
// V3: roundss $0xa,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_f32_ceil(x: f32) -> f32 {
    x.ceil()
}

// V3-LABEL: <t_f32_floor>:
// V3-NOT: callq
// V3: roundss $0x9,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_f32_floor(x: f32) -> f32 {
    x.floor()
}

// V3-LABEL: <t_f64_floor>:
// V3-NOT: callq
// V3: roundsd $0x9,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_f64_floor(x: f64) -> f64 {
    x.floor()
}

// V3-LABEL: <t_f64_trunc>:
// V3-NOT: callq
// V3: roundsd $0xb,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_f64_trunc(x: f64) -> f64 {
    x.trunc()
}

// BASE-LABEL: <t_is_pow2_u64>:
// BASE-NOT: imul
// BASE-NOT: popcnt
// BASE: xorq
// BASE: cmpq
// BASE: setb
#[unsafe(no_mangle)]
pub fn t_is_pow2_u64(x: u64) -> bool {
    x.is_power_of_two()
}

// V3-LABEL: <t_max_epi32>:
// V3: pmaxsd
// V3: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "sse4.1")]
pub unsafe fn t_max_epi32(a: __m128i, b: __m128i) -> __m128i {
    _mm_max_epi32(a, b)
}

// V3-LABEL: <t_max_epu8>:
// V3: pmaxub
// V3-NOT: pcmpgtb
// V3: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "sse2")]
pub unsafe fn t_max_epu8(a: __m128i, b: __m128i) -> __m128i {
    _mm_max_epu8(a, b)
}

// V3-LABEL: <t_min_epi16>:
// V3: pminsw
// V3-NOT: pcmpgtw
// V3: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "sse2")]
pub unsafe fn t_min_epi16(a: __m128i, b: __m128i) -> __m128i {
    _mm_min_epi16(a, b)
}

// V3-LABEL: <t_min_epu32>:
// V3: pminud
// V3: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "sse4.1")]
pub unsafe fn t_min_epu32(a: __m128i, b: __m128i) -> __m128i {
    _mm_min_epu32(a, b)
}

// V3-LABEL: <t_u128_rotl_const>:
// V3: shldq $0x11,
// V3: shldq $0x11,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_u128_rotl_const(x: u128) -> u128 {
    x.rotate_left(17)
}

// V3-LABEL: <t_u128_rotr_const>:
// V3: shrdq $0x13,
// V3: shrdq $0x13,
// V3: retq
#[unsafe(no_mangle)]
pub fn t_u128_rotr_const(x: u128) -> u128 {
    x.rotate_right(19)
}

// V3-LABEL: <t_u64_mul_u128>:
// V3: mulq
// V3-NOT: imulq
// V3: retq
#[unsafe(no_mangle)]
pub fn t_u64_mul_u128(a: u64, b: u64) -> u128 {
    (a as u128) * (b as u128)
}

// BASE-LABEL: <t_u8_count_ones>:
// BASE-NOT: imul
// BASE-NOT: movabs
// BASE: andl $0x55,
// BASE: andl $0x33,
// BASE: andl $0xf,
#[unsafe(no_mangle)]
pub fn t_u8_count_ones(x: u8) -> u32 {
    x.count_ones()
}

// BASE-LABEL: <t_var_bit_test>:
// BASE: btq
// BASE: setb
#[unsafe(no_mangle)]
pub fn t_var_bit_test(x: u64, b: u32) -> bool {
    ((x >> (b & 63)) & 1) != 0
}

// EH: DW_CFA_remember_state
// EH: DW_CFA_def_cfa_offset
// EH: DW_CFA_restore_state
#[unsafe(no_mangle)]
#[inline(never)]
pub fn t_eh_frame_probe_and_epilogue(flag: bool, v: u8) -> u8 {
    let mut buf = [v; 5000];
    core::hint::black_box(&mut buf);
    if flag {
        return buf[0].wrapping_add(1);
    }
    buf[4999].wrapping_add(2)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sse4.1")]
pub unsafe fn t_round_ps(a: __m128) -> (__m128, __m128, __m128, __m128) {
    (
        _mm_round_ps::<{ _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC }>(a),
        _mm_round_ps::<{ _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC }>(a),
        _mm_round_ps::<{ _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC }>(a),
        _mm_round_ps::<{ _MM_FROUND_TO_ZERO | _MM_FROUND_NO_EXC }>(a),
    )
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sse4.1")]
pub unsafe fn t_dp_ps(a: __m128, b: __m128) -> __m128 {
    _mm_dp_ps::<0x75>(a, b)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe fn t_srav_epi32(a: __m256i, b: __m256i) -> __m256i {
    _mm256_srav_epi32(a, b)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "ssse3")]
pub unsafe fn t_sign_epi8(a: __m128i, b: __m128i) -> __m128i {
    _mm_sign_epi8(a, b)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "ssse3")]
pub unsafe fn t_mulhrs_epi16(a: __m128i, b: __m128i) -> __m128i {
    _mm_mulhrs_epi16(a, b)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sse4.1")]
pub unsafe fn t_minpos_epu16(a: __m128i) -> __m128i {
    _mm_minpos_epu16(a)
}

#[inline(never)]
pub fn t_small_u8x2(a: u8x2, b: u8x2) -> u8x2 {
    a + b
}

#[inline(never)]
pub fn t_small_u8x4(a: u8x4, b: u8x4) -> u8x4 {
    a + b
}

#[inline(never)]
pub fn t_small_i16x2(a: i16x2, b: i16x2) -> i16x2 {
    a + b
}

#[inline(never)]
pub fn t_small_f32x1(a: f32x1, b: f32x1) -> f32x1 {
    a + b
}

#[inline(never)]
pub unsafe fn t_asm_rip_sym_operand() -> u64 {
    let val: u64;
    let ptr: *const u64;
    unsafe {
        asm!(
            "lea {p}, [rip + {s}]",
            "mov {v}, [rip + {s}]",
            p = out(reg) ptr,
            v = out(reg) val,
            s = sym ISSUE55_STATIC,
            options(nostack, readonly),
        );
    }
    assert_eq!(ptr, &raw const ISSUE55_STATIC);
    val
}

#[inline(never)]
pub unsafe fn t_asm_rip_raw_sym() -> u64 {
    let val: u64;
    unsafe {
        asm!(
            "mov {}, [rip + ISSUE55_STATIC]",
            out(reg) val,
            options(nostack, readonly),
        );
    }
    val
}

#[inline(never)]
pub unsafe fn t_asm_call_rax(f: extern "C" fn(u64) -> u64, arg: u64) -> u64 {
    let res: u64;
    unsafe {
        asm!(
            "call rax",
            in("rax") f,
            in("rdi") arg,
            lateout("rax") res,
            clobber_abi("C"),
        );
    }
    res
}

#[inline(never)]
pub unsafe fn t_asm_call_reg(f: extern "C" fn(u64) -> u64, arg: u64) -> u64 {
    let res: u64;
    unsafe {
        asm!(
            "call {fn_ptr}",
            fn_ptr = in(reg) f,
            in("rdi") arg,
            lateout("rax") res,
            clobber_abi("C"),
        );
    }
    res
}

#[cfg(not(any(check_v3, check_base)))]
fn main() {
    assert_eq!(t_eh_frame_probe_and_epilogue(true, 10), 11);
    assert_eq!(t_eh_frame_probe_and_epilogue(false, 10), 12);
    assert_eq!(t_u64_mul_u128(0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff), 0xffff_ffff_ffff_fffe_0000_0000_0000_0001u128);
    assert_eq!(t_u64_mul_u128(123456789, 987654321), 121932631112635269u128);

    let x: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
    assert_eq!(t_u128_rotl_const(x), x.wrapping_shl(17) | x.wrapping_shr(111));
    assert_eq!(t_u128_rotr_const(x), x.wrapping_shr(19) | x.wrapping_shl(109));
    assert_eq!(core::hint::black_box(x).rotate_left(0), x);
    assert_eq!(core::hint::black_box(x).rotate_left(64), 0xfedc_ba98_7654_3210_0123_4567_89ab_cdefu128);
    assert_eq!(core::hint::black_box(x).rotate_left(91), x.wrapping_shl(91) | x.wrapping_shr(37));
    assert_eq!(core::hint::black_box(x).rotate_right(91), x.wrapping_shr(91) | x.wrapping_shl(37));

    assert_eq!(t_f32_floor(2.7), 2.0);
    assert_eq!(t_f32_floor(-2.1), -3.0);
    assert_eq!(t_f32_ceil(2.1), 3.0);
    assert_eq!(t_f32_ceil(-2.7), -2.0);
    assert_eq!(t_f64_trunc(2.9), 2.0);
    assert_eq!(t_f64_trunc(-2.9), -2.0);
    assert_eq!(t_f64_floor(-0.5), -1.0);

    for v in [0u64, 1, 2, 3, 4, 5, 6, 7, 8, 63, 64, 1u64 << 63, (1u64 << 63) | 1, u64::MAX] {
        assert_eq!(t_is_pow2_u64(v), v != 0 && (v & (v - 1)) == 0);
    }
    for v in 0u8..=255 {
        let mut expected = 0u32;
        for b in 0..8 {
            if (v >> b) & 1 != 0 {
                expected += 1;
            }
        }
        assert_eq!(t_u8_count_ones(v), expected);
        assert_eq!(core::hint::black_box(v).is_power_of_two(), expected == 1);
    }
    for b in 0..64u32 {
        assert_eq!(t_var_bit_test(0x8000_0001_0000_0005, b), matches!(b, 0 | 2 | 32 | 63));
    }

    assert_eq!(t_small_u8x2(Simd::from_array([10, 20]), Simd::from_array([3, 4])).to_array(), [13, 24]);
    assert_eq!(
        t_small_u8x4(Simd::from_array([1, 2, 3, 4]), Simd::from_array([10, 20, 30, 40])).to_array(),
        [11, 22, 33, 44]
    );
    assert_eq!(t_small_i16x2(Simd::from_array([-5, 1000]), Simd::from_array([12, -300])).to_array(), [7, 700]);
    assert_eq!(t_small_f32x1(Simd::from_array([1.5]), Simd::from_array([2.25])).to_array(), [3.75]);

    unsafe {
        assert_eq!(t_asm_rip_sym_operand(), ISSUE55_STATIC);
        assert_eq!(t_asm_rip_raw_sym(), ISSUE55_STATIC);
        assert_eq!(t_asm_call_rax(issue55_callee, 10), 37);
        assert_eq!(t_asm_call_reg(issue55_callee, 100), 307);

        let a8 = _mm_setr_epi8(1, -1, 127, -128, 0, 50, 200u8 as i8, 10, 1, 2, 3, 4, 5, 6, 7, 8);
        let b8 = _mm_setr_epi8(2, 10, 126, 0, 1, 60, 150u8 as i8, 20, 8, 7, 6, 5, 4, 3, 2, 1);
        let mut out8 = [0u8; 16];
        _mm_storeu_si128(out8.as_mut_ptr() as *mut __m128i, t_max_epu8(a8, b8));
        assert_eq!(out8, [2, 255, 127, 128, 1, 60, 200, 20, 8, 7, 6, 5, 5, 6, 7, 8]);

        let a16 = _mm_setr_epi16(-10, 20, i16::MIN, i16::MAX, 0, -1, 5, 100);
        let b16 = _mm_setr_epi16(-20, 10, 0, -1, 0, 1, 5, 99);
        let mut out16 = [0i16; 8];
        _mm_storeu_si128(out16.as_mut_ptr() as *mut __m128i, t_min_epi16(a16, b16));
        assert_eq!(out16, [-20, 10, i16::MIN, -1, 0, -1, 5, 99]);

        let (rn, rf, rc, rt) = t_round_ps(_mm_setr_ps(2.5, 3.5, -2.1, -2.9));
        let mut f = [0.0f32; 4];
        _mm_storeu_ps(f.as_mut_ptr(), rn);
        assert_eq!(f, [2.0, 4.0, -2.0, -3.0]);
        _mm_storeu_ps(f.as_mut_ptr(), rf);
        assert_eq!(f, [2.0, 3.0, -3.0, -3.0]);
        _mm_storeu_ps(f.as_mut_ptr(), rc);
        assert_eq!(f, [3.0, 4.0, -2.0, -2.0]);
        _mm_storeu_ps(f.as_mut_ptr(), rt);
        assert_eq!(f, [2.0, 3.0, -2.0, -2.0]);

        let dp = t_dp_ps(_mm_setr_ps(1.0, 2.0, 3.0, 100.0), _mm_setr_ps(4.0, 5.0, 6.0, 100.0));
        _mm_storeu_ps(f.as_mut_ptr(), dp);
        assert_eq!(f, [32.0, 0.0, 32.0, 0.0]);

        let sa = _mm256_setr_epi32(-16, -16, -16, 16, i32::MIN, i32::MAX, -1, 100);
        let sb = _mm256_setr_epi32(0, 2, 32, 2, 31, 32, 100, 1);
        let mut s_out = [0i32; 8];
        _mm256_storeu_si256(s_out.as_mut_ptr() as *mut __m256i, t_srav_epi32(sa, sb));
        assert_eq!(s_out, [-16, -4, -1, 4, -1, 0, -1, 50]);

        let sign_a = _mm_setr_epi8(10, -10, 10, -10, 127, -128, 0, 5, 1, 2, 3, 4, 5, 6, 7, 8);
        let sign_b = _mm_setr_epi8(1, 1, -1, -1, -5, -1, -1, 0, 0, 1, -1, 0, 10, -10, 0, 1);
        let mut sign_out = [0i8; 16];
        _mm_storeu_si128(sign_out.as_mut_ptr() as *mut __m128i, t_sign_epi8(sign_a, sign_b));
        assert_eq!(sign_out, [10, -10, -10, 10, -127, -128, 0, 0, 0, 2, -3, 0, 5, -6, 0, 8]);

        let mh_a = _mm_setr_epi16(16384, -16384, 32767, -32768, 1000, -1000, 0, 20000);
        let mh_b = _mm_setr_epi16(16384, 16384, 32767, -32768, 2000, 2000, 12345, -15000);
        let mut mh_out = [0i16; 8];
        _mm_storeu_si128(mh_out.as_mut_ptr() as *mut __m128i, t_mulhrs_epi16(mh_a, mh_b));
        assert_eq!(mh_out, [8192, -8192, 32766, -32768, 61, -61, 0, -9155]);

        let mp_a = _mm_setr_epi16(50, 10, 20, 10, 5, 5, 30, 100);
        let mut mp_out = [0u16; 8];
        _mm_storeu_si128(mp_out.as_mut_ptr() as *mut __m128i, t_minpos_epu16(mp_a));
        assert_eq!(mp_out, [5, 4, 0, 0, 0, 0, 0, 0]);
    }
}
