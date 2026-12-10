// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::arch::x86_64::*;

// CHECK-LABEL: <avx512_pshufb_add_pack>:
// CHECK-NOT: callq
// CHECK: pshufb
// CHECK: pshufb
// CHECK: pshufb
// CHECK: pshufb
// CHECK: paddd
// CHECK: packuswb
// CHECK: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f,avx512bw")]
pub unsafe extern "C" fn avx512_pshufb_add_pack(a: *const u8, b: *const u8, out: *mut u8) {
    unsafe {
        let va = _mm512_loadu_si512(a as *const __m512i);
        let vb = _mm512_loadu_si512(b as *const __m512i);
        let s = _mm512_shuffle_epi8(va, vb);
        let sum = _mm512_add_epi32(s, vb);
        let p = _mm512_packus_epi16(sum, va);
        _mm512_storeu_si512(out as *mut __m512i, p);
    }
}

// CHECK-LABEL: <avx512_pternlog_mask>:
// CHECK-NOT: callq
// CHECK: pmovmskb
// CHECK: pmovmskb
// CHECK: pmovmskb
// CHECK: pmovmskb
// CHECK: retq
#[unsafe(no_mangle)]
#[target_feature(enable = "avx512f,avx512bw")]
pub unsafe extern "C" fn avx512_pternlog_mask(a: *const u8, b: *const u8, c: *const u8) -> u64 {
    unsafe {
        let va = _mm512_loadu_si512(a as *const __m512i);
        let vb = _mm512_loadu_si512(b as *const __m512i);
        let vc = _mm512_loadu_si512(c as *const __m512i);
        let t = _mm512_ternarylogic_epi32::<0x96>(va, vb, vc);
        _mm512_cmpeq_epi8_mask(t, va)
    }
}

fn main() {
    if !is_x86_feature_detected!("avx512bw") {
        return;
    }
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];
    let mut c = [0u8; 64];
    for i in 0..64 {
        a[i] = (i as u8).wrapping_mul(29).wrapping_add(7);
        b[i] = (i as u8).wrapping_mul(13).wrapping_add(1);
        c[i] = if i % 4 == 0 { b[i] } else { (i as u8) ^ 0x5a };
    }
    let mut out = [0u8; 64];
    unsafe {
        let mask = avx512_pternlog_mask(a.as_ptr(), b.as_ptr(), c.as_ptr());
        let mut expected_mask = 0u64;
        for i in 0..64 {
            if (a[i] ^ b[i] ^ c[i]) == a[i] {
                expected_mask |= 1u64 << i;
            }
        }
        assert_eq!(mask, expected_mask);

        let va = _mm512_loadu_si512(a.as_ptr() as *const __m512i);
        let vb = _mm512_loadu_si512(b.as_ptr() as *const __m512i);
        let vc = _mm512_loadu_si512(c.as_ptr() as *const __m512i);

        let mux = _mm512_ternarylogic_epi32::<0xca>(va, vb, vc);
        _mm512_storeu_si512(out.as_mut_ptr() as *mut __m512i, mux);
        for i in 0..64 {
            assert_eq!(out[i], (a[i] & b[i]) | (!a[i] & c[i]));
        }

        let r12 = _mm512_ror_epi32::<12>(va);
        _mm512_storeu_si512(out.as_mut_ptr() as *mut __m512i, r12);
        for i in 0..16 {
            let w = u32::from_le_bytes(a[i * 4..i * 4 + 4].try_into().unwrap());
            let got = u32::from_le_bytes(out[i * 4..i * 4 + 4].try_into().unwrap());
            assert_eq!(got, w.rotate_right(12));
        }

        let masked = _mm512_mask_add_epi32(vc, 0xa5a5, va, vb);
        _mm512_storeu_si512(out.as_mut_ptr() as *mut __m512i, masked);
        for i in 0..16 {
            let aw = u32::from_le_bytes(a[i * 4..i * 4 + 4].try_into().unwrap());
            let bw = u32::from_le_bytes(b[i * 4..i * 4 + 4].try_into().unwrap());
            let cw = u32::from_le_bytes(c[i * 4..i * 4 + 4].try_into().unwrap());
            let got = u32::from_le_bytes(out[i * 4..i * 4 + 4].try_into().unwrap());
            let expected = if (0xa5a5u16 >> i) & 1 != 0 {
                aw.wrapping_add(bw)
            } else {
                cw
            };
            assert_eq!(got, expected);
        }

        avx512_pshufb_add_pack(a.as_ptr(), b.as_ptr(), out.as_mut_ptr());
        assert_ne!(out, [0u8; 64]);
    }
}
