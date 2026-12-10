// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::arch::x86_64::*;

#[inline(never)]
#[target_feature(enable = "avx512f,avx512bw,avx512vbmi,avx512vl")]
unsafe fn check_permvar_and_permutex2var() {
    unsafe {
        let a64: [i64; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
        let b64: [i64; 8] = [100, 200, 300, 400, 500, 600, 700, 800];
        let idx64: [i64; 8] = [7, 0, 5, 2, 11, 8, 15, 3];
        let r64: [i64; 8] = std::mem::transmute(_mm512_permutexvar_epi64(
            std::mem::transmute(idx64),
            std::mem::transmute(a64),
        ));
        assert_eq!(r64, [80, 10, 60, 30, 40, 10, 80, 40]);

        let r2_64: [i64; 8] = std::mem::transmute(_mm512_permutex2var_epi64(
            std::mem::transmute(a64),
            std::mem::transmute(idx64),
            std::mem::transmute(b64),
        ));
        assert_eq!(r2_64, [80, 10, 60, 30, 400, 100, 800, 40]);

        let a64_256: [i64; 4] = [11, 22, 33, 44];
        let b64_256: [i64; 4] = [55, 66, 77, 88];
        let idx64_256: [i64; 4] = [3, 6, 1, 4];
        let r64_256: [i64; 4] = std::mem::transmute(_mm256_permutexvar_epi64(
            std::mem::transmute(idx64_256),
            std::mem::transmute(a64_256),
        ));
        assert_eq!(r64_256, [44, 33, 22, 11]);
        let r2_64_256: [i64; 4] = std::mem::transmute(_mm256_permutex2var_epi64(
            std::mem::transmute(a64_256),
            std::mem::transmute(idx64_256),
            std::mem::transmute(b64_256),
        ));
        assert_eq!(r2_64_256, [44, 77, 22, 55]);

        let a64_128: [i64; 2] = [901, 902];
        let b64_128: [i64; 2] = [903, 904];
        let idx64_128: [i64; 2] = [3, 0];
        let r2_64_128: [i64; 2] = std::mem::transmute(_mm_permutex2var_epi64(
            std::mem::transmute(a64_128),
            std::mem::transmute(idx64_128),
            std::mem::transmute(b64_128),
        ));
        assert_eq!(r2_64_128, [904, 901]);

        let a32: [i32; 16] = core::array::from_fn(|i| (i as i32 + 1) * 10);
        let b32: [i32; 16] = core::array::from_fn(|i| (i as i32 + 1) * 100);
        let idx32: [i32; 16] = [15, 0, 14, 1, 16, 31, 17, 30, 8, 7, 24, 23, 3, 2, 19, 18];
        let r32: [i32; 16] = std::mem::transmute(_mm512_permutexvar_epi32(
            std::mem::transmute(idx32),
            std::mem::transmute(a32),
        ));
        let exp32: [i32; 16] = core::array::from_fn(|i| a32[(idx32[i] & 15) as usize]);
        assert_eq!(r32, exp32);
        let r2_32: [i32; 16] = std::mem::transmute(_mm512_permutex2var_epi32(
            std::mem::transmute(a32),
            std::mem::transmute(idx32),
            std::mem::transmute(b32),
        ));
        let exp2_32: [i32; 16] = core::array::from_fn(|i| {
            let s = idx32[i] as usize;
            if (s & 16) != 0 { b32[s & 15] } else { a32[s & 15] }
        });
        assert_eq!(r2_32, exp2_32);

        let a16: [i16; 32] = core::array::from_fn(|i| (i as i16) * 3 + 1);
        let b16: [i16; 32] = core::array::from_fn(|i| (i as i16) * 5 + 2);
        let idx16: [i16; 32] = core::array::from_fn(|i| ((i * 7 + 3) % 64) as i16);
        let r16: [i16; 32] = std::mem::transmute(_mm512_permutexvar_epi16(
            std::mem::transmute(idx16),
            std::mem::transmute(a16),
        ));
        let exp16: [i16; 32] = core::array::from_fn(|i| a16[(idx16[i] & 31) as usize]);
        assert_eq!(r16, exp16);
        let r2_16: [i16; 32] = std::mem::transmute(_mm512_permutex2var_epi16(
            std::mem::transmute(a16),
            std::mem::transmute(idx16),
            std::mem::transmute(b16),
        ));
        let exp2_16: [i16; 32] = core::array::from_fn(|i| {
            let s = idx16[i] as usize;
            if (s & 32) != 0 { b16[s & 31] } else { a16[s & 31] }
        });
        assert_eq!(r2_16, exp2_16);

        let a16_128: [i16; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
        let b16_128: [i16; 8] = [11, 12, 13, 14, 15, 16, 17, 18];
        let idx16_128: [i16; 8] = [7, 8, 2, 15, 0, 9, 4, 12];
        let r16_128: [i16; 8] = std::mem::transmute(_mm_permutexvar_epi16(
            std::mem::transmute(idx16_128),
            std::mem::transmute(a16_128),
        ));
        assert_eq!(r16_128, [8, 1, 3, 8, 1, 2, 5, 5]);
        let r2_16_128: [i16; 8] = std::mem::transmute(_mm_permutex2var_epi16(
            std::mem::transmute(a16_128),
            std::mem::transmute(idx16_128),
            std::mem::transmute(b16_128),
        ));
        assert_eq!(r2_16_128, [8, 11, 3, 18, 1, 12, 5, 15]);

        let a8: [u8; 16] = core::array::from_fn(|i| (i as u8) + 10);
        let b8: [u8; 16] = core::array::from_fn(|i| (i as u8) + 100);
        let idx8: [u8; 16] = core::array::from_fn(|i| ((i * 5 + 1) % 32) as u8);
        let r8: [u8; 16] = std::mem::transmute(_mm_permutexvar_epi8(
            std::mem::transmute(idx8),
            std::mem::transmute(a8),
        ));
        let exp8: [u8; 16] = core::array::from_fn(|i| a8[(idx8[i] & 15) as usize]);
        assert_eq!(r8, exp8);
        let r2_8: [u8; 16] = std::mem::transmute(_mm_permutex2var_epi8(
            std::mem::transmute(a8),
            std::mem::transmute(idx8),
            std::mem::transmute(b8),
        ));
        let exp2_8: [u8; 16] = core::array::from_fn(|i| {
            let s = idx8[i] as usize;
            if (s & 16) != 0 { b8[s & 15] } else { a8[s & 15] }
        });
        assert_eq!(r2_8, exp2_8);

        let af64: [f64; 8] = [1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5];
        let bf64: [f64; 8] = [10.5, 20.5, 30.5, 40.5, 50.5, 60.5, 70.5, 80.5];
        let rf64: [f64; 8] = std::mem::transmute(_mm512_permutexvar_pd(
            std::mem::transmute(idx64),
            std::mem::transmute(af64),
        ));
        assert_eq!(rf64, [8.5, 1.5, 6.5, 3.5, 4.5, 1.5, 8.5, 4.5]);
        let r2_f64: [f64; 8] = std::mem::transmute(_mm512_permutex2var_pd(
            std::mem::transmute(af64),
            std::mem::transmute(idx64),
            std::mem::transmute(bf64),
        ));
        assert_eq!(r2_f64, [8.5, 1.5, 6.5, 3.5, 40.5, 10.5, 80.5, 4.5]);

        let af32: [f32; 16] = core::array::from_fn(|i| (i as f32) + 0.25);
        let rf32: [f32; 16] = std::mem::transmute(_mm512_permutexvar_ps(
            std::mem::transmute(idx32),
            std::mem::transmute(af32),
        ));
        let expf32: [f32; 16] = core::array::from_fn(|i| af32[(idx32[i] & 15) as usize]);
        assert_eq!(rf32, expf32);
    }
}

fn main() {
    unsafe { check_permvar_and_permutex2var(); }
}
