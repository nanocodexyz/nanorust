// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

#![feature(core_intrinsics, repr_simd)]

use std::hint::black_box;
use std::intrinsics::simd::*;

#[repr(simd)]
#[derive(Copy, Clone)]
struct Simd4<T>([T; 4]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct Simd8<T>([T; 8]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct Simd16<T>([T; 16]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct Simd32<T>([T; 32]);
#[repr(simd)]
#[derive(Copy, Clone)]
struct Simd64<T>([T; 64]);

fn main() {
    unsafe {
        let mut a8_arr = [0u8; 32];
        let mut b8_arr = [0u8; 32];
        for i in 0..32 {
            a8_arr[i] = (i as u8).wrapping_mul(37).wrapping_add(11);
            b8_arr[i] = (i as u8).wrapping_mul(19).wrapping_add(200);
        }
        let a8 = black_box(Simd32(a8_arr));
        let b8 = black_box(Simd32(b8_arr));
        let ia8: Simd32<i8> = std::mem::transmute(a8);

        let shl8: [u8; 32] = std::mem::transmute(simd_shl(a8, simd_splat(3u8)));
        let shru8: [u8; 32] = std::mem::transmute(simd_shr(a8, simd_splat(3u8)));
        let shrs8: [i8; 32] = std::mem::transmute(simd_shr(ia8, simd_splat(3i8)));
        let ctpop8: [u8; 32] = std::mem::transmute(simd_ctpop(a8));
        let bitrev8: [u8; 32] = std::mem::transmute(simd_bitreverse(a8));
        let ctlz8: [u8; 32] = std::mem::transmute(simd_ctlz(a8));
        let sat_add8: [u8; 32] = std::mem::transmute(simd_saturating_add(a8, b8));
        let sat_sub8: [u8; 32] = std::mem::transmute(simd_saturating_sub(a8, b8));
        for i in 0..32 {
            assert_eq!(shl8[i], a8_arr[i] << 3);
            assert_eq!(shru8[i], a8_arr[i] >> 3);
            assert_eq!(shrs8[i], (a8_arr[i] as i8) >> 3);
            assert_eq!(ctpop8[i], a8_arr[i].count_ones() as u8);
            assert_eq!(bitrev8[i], a8_arr[i].reverse_bits());
            assert_eq!(ctlz8[i], a8_arr[i].leading_zeros() as u8);
            assert_eq!(sat_add8[i], a8_arr[i].saturating_add(b8_arr[i]));
            assert_eq!(sat_sub8[i], a8_arr[i].saturating_sub(b8_arr[i]));
        }

        let a16_arr: [i16; 16] = std::mem::transmute(a8_arr);
        let b16_arr: [i16; 16] = std::mem::transmute(b8_arr);
        let a16 = black_box(Simd16(a16_arr));
        let b16 = black_box(Simd16(b16_arr));
        let lt16: Simd16<i16> = simd_lt(a16, b16);
        let bm16: u16 = simd_bitmask(lt16);
        let bm16_arr: [u8; 2] = simd_bitmask(lt16);
        let mut exp_bm16 = 0u16;
        for i in 0..16 {
            if a16_arr[i] < b16_arr[i] {
                exp_bm16 |= 1 << i;
            }
        }
        assert_eq!(bm16, exp_bm16);
        assert_eq!(bm16_arr, exp_bm16.to_le_bytes());

        let sel16: [i16; 16] = std::mem::transmute(simd_select_bitmask(0x5a3cu16, a16, b16));
        let bswap16: [i16; 16] = std::mem::transmute(simd_bswap(a16));
        for i in 0..16 {
            assert_eq!(sel16[i], if (0x5a3cu16 >> i) & 1 != 0 { a16_arr[i] } else { b16_arr[i] });
            assert_eq!(bswap16[i], a16_arr[i].swap_bytes());
        }

        let a32_arr = [0x1122_3344u32, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff00, 1, 0, u32::MAX, 0x8000_0001];
        let b32_arr = [0x0102_0304u32, 0x0506_0708, 0x090a_0b0c, 0x0d0e_0f10, 2, 3, 4, 5];
        let a32 = black_box(Simd8(a32_arr));
        let b32 = black_box(Simd8(b32_arr));
        let rot16: [u32; 8] = std::mem::transmute(simd_funnel_shr(a32, a32, simd_splat(16u32)));
        let rot8: [u32; 8] = std::mem::transmute(simd_funnel_shr(a32, a32, simd_splat(8u32)));
        let fnl_dyn: [u32; 8] = std::mem::transmute(simd_funnel_shl(a32, b32, simd_splat(black_box(11u32))));
        let fnl_zero: [u32; 8] = std::mem::transmute(simd_funnel_shr(a32, b32, simd_splat(black_box(0u32))));
        for i in 0..8 {
            assert_eq!(rot16[i], a32_arr[i].rotate_right(16));
            assert_eq!(rot8[i], a32_arr[i].rotate_right(8));
            assert_eq!(fnl_dyn[i], (a32_arr[i] << 11) | (b32_arr[i] >> 21));
            assert_eq!(fnl_zero[i], b32_arr[i]);
        }

        let shuf_cross: [u32; 8] = std::mem::transmute(simd_shuffle::<_, _, Simd8<u32>>(
            a32,
            b32,
            const { Simd8([0u32, 4, 8, 12, 15, 7, 3, 11]) },
        ));
        let shuf_narrow: [u32; 4] = std::mem::transmute(simd_shuffle::<_, _, Simd4<u32>>(
            a32,
            b32,
            const { Simd4([1u32, 5, 9, 13]) },
        ));
        let shuf_wide: [u32; 16] = std::mem::transmute(simd_shuffle::<_, _, Simd16<u32>>(
            a32,
            b32,
            const { Simd16([0u32, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15]) },
        ));
        let combined = [
            a32_arr[0], a32_arr[1], a32_arr[2], a32_arr[3], a32_arr[4], a32_arr[5], a32_arr[6], a32_arr[7],
            b32_arr[0], b32_arr[1], b32_arr[2], b32_arr[3], b32_arr[4], b32_arr[5], b32_arr[6], b32_arr[7],
        ];
        assert_eq!(shuf_cross, [combined[0], combined[4], combined[8], combined[12], combined[15], combined[7], combined[3], combined[11]]);
        assert_eq!(shuf_narrow, [combined[1], combined[5], combined[9], combined[13]]);
        for i in 0..8 {
            assert_eq!(shuf_wide[i * 2], a32_arr[i]);
            assert_eq!(shuf_wide[i * 2 + 1], b32_arr[i]);
        }

        let src_i8 = [-128i8, -1, 0, 1, 42, -42, 127, -127, 5, -5, 10, -10, 20, -20, 64, -64];
        let wide_i32: [i32; 16] = std::mem::transmute(simd_cast::<Simd16<i8>, Simd16<i32>>(black_box(Simd16(src_i8))));
        let narrow_i8: [i8; 16] = std::mem::transmute(simd_cast::<Simd16<i32>, Simd16<i8>>(black_box(Simd16(wide_i32))));
        for i in 0..16 {
            assert_eq!(wide_i32[i], src_i8[i] as i32);
            assert_eq!(narrow_i8[i], src_i8[i]);
        }

        let a64_arr = [i64::MIN, -1, 0, i64::MAX];
        let a64 = black_box(Simd4(a64_arr));
        let shrs64: [i64; 4] = std::mem::transmute(simd_shr(a64, simd_splat(17i64)));
        let ctlz64: [i64; 4] = std::mem::transmute(simd_ctlz(a64));
        let ctpop64: [i64; 4] = std::mem::transmute(simd_ctpop(a64));
        for i in 0..4 {
            assert_eq!(shrs64[i], a64_arr[i] >> 17);
            assert_eq!(ctlz64[i], a64_arr[i].leading_zeros() as i64);
            assert_eq!(ctpop64[i], a64_arr[i].count_ones() as i64);
        }

        assert_eq!(simd_reduce_add_unordered::<_, u32>(a32), a32_arr.iter().copied().fold(0u32, u32::wrapping_add));
        assert_eq!(simd_reduce_min::<_, u32>(a32), 0);
        assert_eq!(simd_reduce_max::<_, u32>(a32), u32::MAX);
        assert!(simd_reduce_any(black_box(Simd8([0i32, 0, 0, 0, -1, 0, 0, 0]))));
        assert!(!simd_reduce_any(black_box(Simd8([0i32; 8]))));
        assert!(simd_reduce_all(black_box(Simd8([-1i32; 8]))));
        assert!(!simd_reduce_all(black_box(Simd8([-1i32, -1, 0, -1, -1, -1, -1, -1]))));

        let mut arr64 = [0i8; 64];
        let mut exp64 = 0u64;
        for i in 0..64 {
            if (i * 5 + 1) % 3 == 0 {
                arr64[i] = -1;
                exp64 |= 1u64 << i;
            }
        }
        let m64: u64 = simd_bitmask(black_box(Simd64(arr64)));
        assert_eq!(m64, exp64);

        let fa = black_box(Simd8([1.5f32, -2.5, f32::NAN, 4.0, f32::INFINITY, -1.0, 2.0, f32::NAN]));
        let fb = black_box(Simd8([2.5f32, -3.5, 3.0, f32::NAN, 10.0, 1.0, -2.0, f32::NAN]));
        let fmin_r: [f32; 8] = std::mem::transmute(simd_minimum_number_nsz(fa, fb));
        let fmax_r: [f32; 8] = std::mem::transmute(simd_maximum_number_nsz(fa, fb));
        let fabs_r: [f32; 8] = std::mem::transmute(simd_fabs(fa));
        let fneg_r: [f32; 8] = std::mem::transmute(simd_neg(fa));
        assert_eq!(fmin_r[0], 1.5);
        assert_eq!(fmin_r[1], -3.5);
        assert_eq!(fmin_r[2], 3.0);
        assert_eq!(fmin_r[3], 4.0);
        assert!(fmin_r[7].is_nan());
        assert_eq!(fmax_r[0], 2.5);
        assert_eq!(fmax_r[1], -2.5);
        assert_eq!(fmax_r[2], 3.0);
        assert_eq!(fmax_r[3], 4.0);
        assert!(fmax_r[7].is_nan());
        assert_eq!(fabs_r[1], 2.5);
        assert_eq!(fneg_r[0], -1.5);
    }
}
