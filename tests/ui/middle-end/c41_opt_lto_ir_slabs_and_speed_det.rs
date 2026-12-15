// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: cmp "%t.o0.out" "%t.o3.out"
// RUN: %FileCheck "%s" < "%t.o3.out"
// CHECK: c41_opt_lto_ir_ok

use std::hint::black_box;

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline(never)]
unsafe fn avx2_nibble_scan_and_sink(data: &[u8], lo_lut: &[u8; 32], hi_lut: &[u8; 32]) -> u64 {
    use core::arch::x86_64::{
        __m256i, _mm256_and_si256, _mm256_cmpeq_epi8, _mm256_loadu_si256, _mm256_movemask_epi8,
        _mm256_set1_epi8, _mm256_shuffle_epi8, _mm256_srli_epi16,
    };
    let mut ptr = data.as_ptr();
    let end = unsafe { ptr.add(data.len()) };
    let zero = _mm256_set1_epi8(0);
    let mut acc = 0u64;
    while unsafe { ptr.add(32) <= end } {
        let mask_a = _mm256_set1_epi8(0x0f);
        let chunk = unsafe { _mm256_loadu_si256(ptr.cast::<__m256i>()) };
        let lo = _mm256_and_si256(chunk, mask_a);
        let shifted = _mm256_srli_epi16::<4>(chunk);
        let mask_b = _mm256_set1_epi8(0x0f);
        let hi0 = _mm256_and_si256(shifted, mask_b);
        let hi1 = _mm256_and_si256(hi0, mask_b);
        let lut_l = unsafe { _mm256_loadu_si256(lo_lut.as_ptr().cast::<__m256i>()) };
        let lut_h = unsafe { _mm256_loadu_si256(hi_lut.as_ptr().cast::<__m256i>()) };
        let res = _mm256_and_si256(_mm256_shuffle_epi8(lut_l, lo), _mm256_shuffle_epi8(lut_h, hi1));
        let lanes: [u64; 4] = unsafe { core::mem::transmute(res) };
        let eq = _mm256_cmpeq_epi8(res, zero);
        if _mm256_movemask_epi8(eq) != -1 {
            if lanes[0] != 0 {
                acc = acc.wrapping_add(lanes[0].rotate_left(1));
            }
            if lanes[1] != 0 {
                acc = acc.wrapping_add(lanes[1].rotate_left(3));
            }
            if lanes[2] != 0 {
                acc = acc.wrapping_add(lanes[2].rotate_left(5));
            }
            if lanes[3] != 0 {
                acc = acc.wrapping_add(lanes[3].rotate_left(7));
            }
        }
        ptr = unsafe { ptr.add(32) };
    }
    acc
}

#[inline(never)]
fn thread_demote_state_machine(inputs: &[u32]) -> u64 {
    let mut state = 0u32;
    let mut total = 0u64;
    let mut carry = 1u64;
    for &x in inputs {
        let tag = x & 3;
        let v = if tag == 0 {
            state = state.wrapping_add(1);
            (x as u64).wrapping_mul(3)
        } else if tag == 1 {
            state = state.wrapping_add(2);
            (x as u64).wrapping_mul(5)
        } else if tag == 2 {
            state = state.wrapping_add(3);
            (x as u64).wrapping_mul(7)
        } else {
            state = state.wrapping_add(4);
            (x as u64).wrapping_mul(11)
        };
        let next = if (state & 1) == 0 {
            carry = carry.wrapping_add(v ^ 0x55aa);
            v.wrapping_add(carry)
        } else {
            carry = carry.wrapping_mul(3).wrapping_add(v);
            v.wrapping_sub(carry)
        };
        total = total.wrapping_add(next ^ u64::from(state));
    }
    total ^ carry
}

#[inline(never)]
fn gvn_pure_and_mem(a: u64, b: u64, slice: &[u64]) -> u64 {
    let x0 = a.wrapping_add(b);
    let y0 = b.wrapping_add(a);
    let mut acc = x0 ^ y0 ^ a.wrapping_mul(7);
    if !slice.is_empty() {
        let first = slice[0];
        acc = acc.wrapping_add(first.wrapping_add(x0));
        if slice.len() > 2 {
            acc = acc.wrapping_add(slice[0].wrapping_add(slice[1]).wrapping_add(y0));
        }
    }
    acc
}

#[inline(never)]
fn dse_and_sroa_slots(n: u64) -> [u64; 10] {
    let mut buf = [0u64; 10];
    buf[0] = n;
    buf[0] = n.wrapping_add(1);
    buf[1] = n.wrapping_mul(3);
    buf[9] = buf[0].wrapping_add(buf[1]);
    let mut out = [0u64; 10];
    out.copy_from_slice(&buf);
    out
}

fn main() {
    let mut inputs = [0u32; 64];
    for (i, slot) in inputs.iter_mut().enumerate() {
        *slot = (i as u32).wrapping_mul(2654435761).wrapping_add(17);
    }
    let sm = thread_demote_state_machine(black_box(&inputs));
    let slice = [11u64, 22, 33, 44];
    let g = gvn_pure_and_mem(black_box(13), black_box(29), black_box(&slice));
    let arr = dse_and_sroa_slots(black_box(42));
    assert_eq!(arr[0], 43);
    assert_eq!(arr[1], 126);
    assert_eq!(arr[9], 169);

    #[cfg(target_arch = "x86_64")]
    let simd_res = if std::is_x86_feature_detected!("avx2") {
        let mut hay = [0u8; 256];
        for (i, b) in hay.iter_mut().enumerate() {
            *b = if i == 100 || i == 211 { 0x5a } else { 0x10 };
        }
        let mut lo_lut = [0u8; 32];
        let mut hi_lut = [0u8; 32];
        lo_lut[0x0a] = 0x01;
        lo_lut[16 + 0x0a] = 0x01;
        hi_lut[0x05] = 0x01;
        hi_lut[16 + 0x05] = 0x01;
        unsafe { avx2_nibble_scan_and_sink(black_box(&hay), black_box(&lo_lut), black_box(&hi_lut)) }
    } else {
        0
    };
    #[cfg(not(target_arch = "x86_64"))]
    let simd_res = 0u64;

    println!("c41_opt_lto_ir_ok {} {} {} {}", sm, g, arr[9], simd_res);
}
