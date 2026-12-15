// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use core::arch::x86_64::{__m128i, _mm_and_si128, _mm_loadu_si128, _mm_set1_epi8, _mm_storeu_si128};

#[inline(never)]
unsafe fn mask_chunks(src: &[u8], dst: &mut [u8]) {
    unsafe {
        let mask: __m128i = _mm_set1_epi8(0x0f);
        let mut i = 0usize;
        while i + 16 <= src.len() {
            let v = _mm_loadu_si128(src.as_ptr().add(i) as *const __m128i);
            let m = _mm_and_si128(v, mask);
            _mm_storeu_si128(dst.as_mut_ptr().add(i) as *mut __m128i, m);
            i += 16;
        }
    }
}

fn main() {
    let mut src = [0u8; 64];
    let mut dst = [0u8; 64];
    for (i, b) in src.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(17).wrapping_add(0xa5);
    }
    unsafe { mask_chunks(&src, &mut dst) };
    for i in 0..64 {
        assert_eq!(dst[i], src[i] & 0x0f, "mismatch at byte {i}");
    }
}
