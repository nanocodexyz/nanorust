// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.bin" "%s"
// RUN: "%t.bin"

use std::arch::x86_64::*;

#[inline(never)]
#[target_feature(enable = "avx2")]
unsafe fn accumulate_after_loop(state: &mut [u64; 8], input: &[u64; 16]) {
    let mut buf = [0u64; 64];
    let mut i = 0usize;
    while i < 64 {
        buf[i] = input[i & 15].wrapping_add(i as u64);
        i += 1;
    }
    unsafe {
        let s0 = _mm_loadu_si128(state.as_ptr() as *const __m128i);
        let s1 = _mm_loadu_si128(state.as_ptr().add(2) as *const __m128i);
        let s2 = _mm_loadu_si128(state.as_ptr().add(4) as *const __m128i);
        let s3 = _mm_loadu_si128(state.as_ptr().add(6) as *const __m128i);

        let mut a = _mm_cvtsi128_si64(s0) as u64;
        let mut b = _mm_extract_epi64::<1>(s0) as u64;
        let mut c = _mm_cvtsi128_si64(s1) as u64;
        let mut d = _mm_extract_epi64::<1>(s1) as u64;
        let mut e = _mm_cvtsi128_si64(s2) as u64;
        let mut f = _mm_extract_epi64::<1>(s2) as u64;
        let mut g = _mm_cvtsi128_si64(s3) as u64;
        let mut h = _mm_extract_epi64::<1>(s3) as u64;

        let mut r = 0usize;
        while r < 64 {
            let w = buf[r];
            let t = h.wrapping_add(e.rotate_right(14)).wrapping_add(w);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t);
            d = c;
            c = b;
            b = a;
            a = t.wrapping_add(a.rotate_right(28));
            r += 1;
        }

        let r0 = _mm_add_epi64(s0, _mm_set_epi64x(b as i64, a as i64));
        let r1 = _mm_add_epi64(s1, _mm_set_epi64x(d as i64, c as i64));
        let r2 = _mm_add_epi64(s2, _mm_set_epi64x(f as i64, e as i64));
        let r3 = _mm_add_epi64(s3, _mm_set_epi64x(h as i64, g as i64));

        _mm_storeu_si128(state.as_mut_ptr() as *mut __m128i, r0);
        _mm_storeu_si128(state.as_mut_ptr().add(2) as *mut __m128i, r1);
        _mm_storeu_si128(state.as_mut_ptr().add(4) as *mut __m128i, r2);
        _mm_storeu_si128(state.as_mut_ptr().add(6) as *mut __m128i, r3);
    }
}

fn main() {
    if !is_x86_feature_detected!("avx2") {
        return;
    }
    let mut state = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let mut expected = state;
    let input = [11u64, 22, 33, 44, 55, 66, 77, 88, 99, 100, 111, 122, 133, 144, 155, 166];
    unsafe {
        accumulate_after_loop(&mut state, &input);
    }
    let mut buf = [0u64; 64];
    for i in 0..64 {
        buf[i] = input[i & 15].wrapping_add(i as u64);
    }
    let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h) = (
        expected[0], expected[1], expected[2], expected[3],
        expected[4], expected[5], expected[6], expected[7],
    );
    for r in 0..64 {
        let t = h.wrapping_add(e.rotate_right(14)).wrapping_add(buf[r]);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t);
        d = c;
        c = b;
        b = a;
        a = t.wrapping_add(a.rotate_right(28));
    }
    let adds = [a, b, c, d, e, f, g, h];
    for i in 0..8 {
        expected[i] = expected[i].wrapping_add(adds[i]);
    }
    assert_eq!(state, expected);
}
