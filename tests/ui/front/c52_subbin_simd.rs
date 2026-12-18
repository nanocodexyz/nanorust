// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: grep -v '^//' "%s" > "%t/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; sysroot=$(find "${NANORUST_HOME:-$HOME/.nanorust}/sysroot-export" -name "std-*.nrx" -printf "%h\n" | head -n 1); out=$("$nf" compile-crate "$2/lib.rs" --crate c52_subbin_simd --edition 2024 --deps "$sysroot" --emit-obj "$2/out.o" --strict -v); echo "$out" | grep -q "sig_err=0 refused=0"; echo "$out" | grep -q "unresolved_ext=0"; test -s "$2/out.o"; echo "c52-subbin-simd-ok"' _ "%nanorust" "%t" | %FileCheck "%s"
// CHECK: c52-subbin-simd-ok

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

#[cfg(target_arch = "x86_64")]
pub unsafe fn test_simd_ops(dst: *mut __m256i) -> i64 {
    unsafe {
        let a128 = _mm_set_epi32(1, 2, 3, 4);
        let b128 = _mm_setr_epi32(5, 6, 7, 8);
        let u8l = _mm_unpacklo_epi8(a128, b128);
        let u8h = _mm_unpackhi_epi8(a128, b128);
        let u16l = _mm_unpacklo_epi16(u8l, u8h);
        let u16h = _mm_unpackhi_epi16(u8l, u8h);
        let u32l = _mm_unpacklo_epi32(u16l, u16h);
        let u64l = _mm_unpacklo_epi64(u32l, _mm_cvtsi64_si128(42));
        let sh128 = _mm_srli_epi16(u64l, 2);
        let sha1 = _mm_sha1msg2_epu32(_mm_sha1msg1_epu32(sh128, a128), b128);
        let lo64 = _mm_cvtsi128_si64(sha1);

        let a256 = _mm256_setr_epi32(1, 2, 3, 4, 5, 6, 7, 8);
        let b256 = _mm256_set_m128i(a128, b128);
        let c256 = _mm256_cvtepu8_epi32(a128);
        let s1 = _mm256_srai_epi32(_mm256_slli_epi32(a256, 5), 3);
        let s2 = _mm256_srli_epi16(_mm256_sub_epi16(s1, b256), 1);
        let m1 = _mm256_mullo_epi16(s2, _mm256_set1_epi16(3));
        let m2 = _mm256_mulhi_epu16(m1, c256);
        let m3 = _mm256_mullo_epi32(_mm256_madd_epi16(m2, b256), a256);
        let m4 = _mm256_maddubs_epi16(_mm256_sub_epi8(m3, b256), a256);
        let sad = _mm256_sad_epu8(_mm256_unpacklo_epi16(m4, a256), _mm256_unpackhi_epi16(m4, b256));
        let shuf = _mm256_shuffle_epi8(sad, c256);
        let tz = _mm256_testz_si256(shuf, shuf) as i64;
        _mm256_storeu_si256(dst, shuf);

        let z512 = _mm512_setzero_si512();
        let x512 = _mm512_set_epi64(1, 2, 3, 4, 5, 6, 7, 8);
        let y512 = _mm512_setr_epi32(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16);
        let w512 = _mm512_xor_si512(_mm512_add_epi32(z512, x512), y512);
        let ma512 = _mm512_madd_epi16(_mm512_set1_epi16(2), _mm512_set1_epi32(3));
        let mb512 = _mm512_maddubs_epi16(w512, ma512);
        let sad512 = _mm512_sad_epu8(mb512, x512);
        let cast256 = _mm512_castsi512_si256(sad512);
        _mm256_storeu_si256(dst, cast256);
        lo64.wrapping_add(tz)
    }
}
