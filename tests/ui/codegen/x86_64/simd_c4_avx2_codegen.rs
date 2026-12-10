// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::arch::x86_64::*;

// CHECK-LABEL: <avx2_pack_madd_sad_avg>:
// CHECK-NOT: callq
// CHECK: packuswb
// CHECK: packuswb
// CHECK: pmaddwd
// CHECK: pmaddwd
// CHECK: psadbw
// CHECK: psadbw
// CHECK: pavgb
// CHECK: pavgb
// CHECK: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe extern "C" fn avx2_pack_madd_sad_avg(a: *const u8, b: *const u8, out: *mut u8) {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let p = _mm256_packus_epi16(va, vb);
        let m = _mm256_madd_epi16(p, vb);
        let s = _mm256_sad_epu8(m, va);
        let g = _mm256_avg_epu8(s, vb);
        _mm256_storeu_si256(out as *mut __m256i, g);
    }
}

// CHECK-LABEL: <avx2_pshufb_movemask>:
// CHECK-NOT: callq
// CHECK: pshufb
// CHECK: pshufb
// CHECK: pmovmskb
// CHECK: pmovmskb
// CHECK: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe extern "C" fn avx2_pshufb_movemask(a: *const u8, b: *const u8) -> i32 {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let s = _mm256_shuffle_epi8(va, vb);
        let c = _mm256_cmpgt_epi8(s, _mm256_set1_epi8(0));
        _mm256_movemask_epi8(c)
    }
}

// CHECK-LABEL: <avx2_shift_add>:
// CHECK-NOT: callq
// CHECK: psrld
// CHECK: psrld
// CHECK: paddd
// CHECK: paddd
// CHECK: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe extern "C" fn avx2_shift_add(a: *const u8, b: *const u8, out: *mut u8) {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let s = _mm256_srli_epi32::<4>(va);
        let r = _mm256_add_epi32(s, vb);
        _mm256_storeu_si256(out as *mut __m256i, r);
    }
}

fn main() {
    if !is_x86_feature_detected!("avx2") {
        return;
    }
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    for i in 0..32 {
        a[i] = (i as u8).wrapping_mul(17).wrapping_add(3);
        b[i] = (i as u8) & 15;
    }
    let mut out = [0u8; 32];
    unsafe {
        let mask = avx2_pshufb_movemask(a.as_ptr(), b.as_ptr());
        let mut expected_mask = 0i32;
        for lane in 0..2 {
            for j in 0..16 {
                let idx = b[lane * 16 + j];
                let val = if idx & 0x80 != 0 {
                    0u8
                } else {
                    a[lane * 16 + (idx & 15) as usize]
                };
                if (val as i8) > 0 {
                    expected_mask |= 1 << (lane * 16 + j);
                }
            }
        }
        assert_eq!(mask, expected_mask);

        avx2_shift_add(a.as_ptr(), b.as_ptr(), out.as_mut_ptr());
        for i in 0..8 {
            let aw = u32::from_le_bytes(a[i * 4..i * 4 + 4].try_into().unwrap());
            let bw = u32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap());
            let rw = u32::from_le_bytes(out[i * 4..i * 4 + 4].try_into().unwrap());
            assert_eq!(rw, (aw >> 4).wrapping_add(bw));
        }

        let va = _mm256_loadu_si256(a.as_ptr() as *const __m256i);
        let vb = _mm256_set1_epi8(-3);
        let maddubs = _mm256_maddubs_epi16(va, vb);
        _mm256_storeu_si256(out.as_mut_ptr() as *mut __m256i, maddubs);
        for i in 0..16 {
            let got = i16::from_le_bytes([out[i * 2], out[i * 2 + 1]]);
            let sum = (a[i * 2] as i32) * (-3) + (a[i * 2 + 1] as i32) * (-3);
            let expected = sum.clamp(i16::MIN as i32, i16::MAX as i32) as i16;
            assert_eq!(got, expected);
        }

        avx2_pack_madd_sad_avg(a.as_ptr(), b.as_ptr(), out.as_mut_ptr());
        assert_ne!(out, [0u8; 32]);
    }
}
