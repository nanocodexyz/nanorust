// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o %t %s
// RUN: %t

use core::arch::x86_64::*;
use core::hint::black_box;

#[inline(never)]
fn neg_and_bools(a: i64, b: i64, c: i64) -> i64 {
    let n = 0i64.wrapping_sub(a);
    let p = (a == 0) & (b == 0);
    let q = (a == 1) | (c == 1);
    let r = (b == 2) ^ (c == 2);
    let mut acc = n;
    if p {
        acc = acc.wrapping_add(100);
    }
    if q {
        acc = acc.wrapping_add(200);
    }
    if r {
        acc = acc.wrapping_add(300);
    }
    let live_and = (a > 0) & (b > 0);
    if live_and {
        acc = acc.wrapping_add(if live_and { 7 } else { 0 });
    }
    acc
}

#[inline(never)]
fn dup_cond_stores(flag: bool, out: &mut [u64; 3], a: u64, b: u64, c: u64) {
    if flag {
        out[0] = a;
    }
    if flag {
        out[1] = b;
    }
    if flag {
        out[2] = c;
    }
}

#[inline(never)]
fn loop_with_continue_and_swap(data: &[u8]) -> (u64, u64) {
    let mut counts = [0u16; 16];
    let mut x = 1u64;
    let mut y = 2u64;
    for &b in data {
        if b == 0 {
            continue;
        }
        let idx = (b & 15) as usize;
        counts[idx] = counts[idx].wrapping_add(1);
        let tmp = x.wrapping_add(u64::from(b));
        x = y;
        y = tmp;
    }
    let sum: u64 = counts.iter().map(|&c| u64::from(c)).sum();
    (sum, x ^ y)
}

#[inline(never)]
fn spill_chain(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> u64 {
    let mut s0 = a.wrapping_add(b);
    let mut s1 = c.wrapping_add(d);
    let mut s2 = e.wrapping_add(f);
    let mut s3 = g.wrapping_add(h);
    let mut s4 = s0 ^ s1;
    let mut s5 = s2 ^ s3;
    let mut s6 = s0.wrapping_add(s2);
    let mut s7 = s1.wrapping_add(s3);
    for i in 0..8u64 {
        let k = black_box(i);
        s0 = s0.wrapping_add(k).wrapping_add(s4);
        s1 = s1.wrapping_sub(k).wrapping_add(s5);
        s2 = if (s0 & 1) != 0 { s2.wrapping_add(s6) } else { s2.wrapping_add(s7) };
        s3 = if (s1 & 1) != 0 { s3.wrapping_add(s7) } else { s3.wrapping_add(s6) };
        s4 = s4.rotate_left(3) ^ s0;
        s5 = s5.rotate_right(5) ^ s1;
        s6 = s6.wrapping_add(s2);
        s7 = s7.wrapping_add(s3);
    }
    s0 ^ s1 ^ s2 ^ s3 ^ s4 ^ s5 ^ s6 ^ s7
}

#[inline(never)]
fn clobber_call(x: u64) -> u64 {
    black_box(x.wrapping_mul(3).wrapping_add(1))
}

#[inline(never)]
unsafe fn simd_sse2_and_spills(a: __m128i, b: __m128i, c: __m128i) -> [i32; 4] {
    let lo = _mm_unpacklo_epi32(a, b);
    let hi = _mm_unpackhi_epi32(a, b);
    let sh = _mm_shufflelo_epi16::<0x1b>(lo);
    let _ = clobber_call(42);
    let sum = _mm_add_epi32(_mm_add_epi32(sh, hi), c);
    let mut out = [0i32; 4];
    _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, sum);
    out
}

#[target_feature(enable = "sse4.1")]
#[inline(never)]
unsafe fn simd_sse41_ops(a: __m128i, b: __m128i, m: __m128i) -> (i32, i64, [i32; 4]) {
    let v1 = _mm_insert_epi8::<5>(a, 0x5a);
    let v2 = _mm_insert_epi32::<2>(v1, 0x1234_5678);
    let v3 = _mm_insert_epi64::<1>(v2, 0x0102_0304_0506_0708);
    let eb = _mm_extract_epi8::<5>(v1);
    let ed = _mm_extract_epi32::<2>(v2);
    let eq = _mm_extract_epi64::<1>(v3);
    let bl = _mm_blendv_epi8(a, b, m);
    let mut out = [0i32; 4];
    _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, bl);
    (eb + ed, eq, out)
}

fn main() {
    assert_eq!(neg_and_bools(black_box(0), black_box(0), black_box(2)), 400);
    assert_eq!(neg_and_bools(black_box(1), black_box(2), black_box(3)), 200 + 300 + 7 - 1);
    assert_eq!(neg_and_bools(black_box(-5), black_box(2), black_box(2)), 5);

    let mut out = [0u64; 3];
    dup_cond_stores(black_box(false), &mut out, 1, 2, 3);
    assert_eq!(out, [0, 0, 0]);
    dup_cond_stores(black_box(true), &mut out, 11, 22, 33);
    assert_eq!(out, [11, 22, 33]);

    let data = [0u8, 1, 0, 3, 5, 0, 15, 16, 7];
    let (cnt, xy) = loop_with_continue_and_swap(black_box(&data));
    assert_eq!(cnt, 6);
    assert_eq!(xy, 23 ^ 27);

    let sp = spill_chain(
        black_box(1),
        black_box(2),
        black_box(3),
        black_box(4),
        black_box(5),
        black_box(6),
        black_box(7),
        black_box(8),
    );
    assert_ne!(sp, 0);

    unsafe {
        let a = _mm_setr_epi32(1, 2, 3, 4);
        let b = _mm_setr_epi32(10, 20, 30, 40);
        let c = _mm_setr_epi32(100, 200, 300, 400);
        let res = simd_sse2_and_spills(black_box(a), black_box(b), black_box(c));
        assert_eq!(res, [655463, 65766, 306, 460]);
        if is_x86_feature_detected!("sse4.1") {
            let m = _mm_setr_epi32(-1, 0, -1, 0);
            let (s, q, bl) = simd_sse41_ops(black_box(a), black_box(b), black_box(m));
            assert_eq!(s, 0x5a + 0x1234_5678);
            assert_eq!(q, 0x0102_0304_0506_0708);
            assert_eq!(bl, [10, 2, 30, 4]);
        }
    }
}
