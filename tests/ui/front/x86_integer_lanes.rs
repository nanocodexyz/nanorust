// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="x86_integer_lanes"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/x86_integer_lanes" | %FileCheck "%s" --match-full-lines
// CHECK: byte order
// CHECK-NEXT: word rotations
// CHECK-NEXT: lane selection
// CHECK-NEXT: masked memory

use core::arch::x86_64::*;

fn main() {
    unsafe {
        let short = _mm_set_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, -1);
        let long = _mm256_set_epi8(
            -128, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16,
            15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
        );
        let mut bytes = [0u8; 48];
        _mm_storeu_si128(bytes.as_mut_ptr().cast(), short);
        _mm256_storeu_si256(bytes.as_mut_ptr().add(16).cast(), long);
        assert!(bytes[0] == 255 && bytes[47] == 128);
        for i in 1..16 {
            assert!(bytes[i] == i as u8);
        }
        for i in 0..31 {
            assert!(bytes[16 + i] == i as u8);
        }
        let forward = _mm_setr_epi8(-1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
        let forward_long = _mm256_setr_epi8(
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
            16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, -128,
        );
        let mut forward_bytes = [0u8; 48];
        _mm_storeu_si128(forward_bytes.as_mut_ptr().cast(), forward);
        _mm256_storeu_si256(forward_bytes.as_mut_ptr().add(16).cast(), forward_long);
        for i in 0..48 {
            assert!(forward_bytes[i] == bytes[i]);
        }
        println!("byte order");

        let input = [1u32, 127, 0x80000000, 0xffffffff, 7, 0x12345678, 13, 0xabcdef02];
        let a = _mm_loadu_si128(input.as_ptr().cast());
        let b = _mm256_loadu_si256(input.as_ptr().cast());
        let mut words = [0u32; 16];
        _mm_storeu_si128(words.as_mut_ptr().cast(), _mm_ror_epi32::<33>(a));
        _mm_storeu_si128(words.as_mut_ptr().add(4).cast(), _mm_ror_epi32::<0>(a));
        _mm256_storeu_si256(words.as_mut_ptr().add(8).cast(), _mm256_ror_epi32::<31>(b));
        for i in 0..4 {
            assert!(words[i] == input[i].rotate_right(1));
            assert!(words[i + 4] == input[i]);
        }
        for i in 0..8 {
            assert!(words[i + 8] == input[i].rotate_left(1));
        }
        println!("word rotations");

        let lo = _mm256_setr_epi32(1, 2, 3, 4, 5, 6, 7, 8);
        let hi = _mm256_add_epi32(lo, _mm256_set1_epi32(8));
        let wide = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo), hi);
        _mm512_storeu_si512(words.as_mut_ptr().cast(), _mm512_shuffle_epi32::<0x1b>(wide));
        for i in 0..16 {
            assert!(words[i] == (i ^ 3) as u32 + 1);
        }
        let repeated = _mm256_shuffle_epi32::<0x55>(hi);
        let replaced = _mm512_inserti64x4::<0>(wide, repeated);
        _mm512_storeu_si512(words.as_mut_ptr().cast(), replaced);
        for i in 0..8 {
            assert!(words[i] == if i < 4 { 10 } else { 14 });
            assert!(words[i + 8] == i as u32 + 9);
        }
        let index = _mm512_setr_epi32(-1, 32, 18, 6, 11, 2, 8, 9, 14, 4, 0, 5, 12, 3, 7, 1);
        let expected = [16u32, 1, 3, 7, 12, 3, 9, 10, 15, 5, 1, 6, 13, 4, 8, 2];
        _mm512_storeu_si512(words.as_mut_ptr().cast(), _mm512_permutexvar_epi32(index, wide));
        for i in 0..16 {
            assert!(words[i] == expected[i]);
        }
        let control = _mm256_setr_epi32(15, 6, 5, 4, 3, 2, 1, 0);
        _mm256_storeu_si256(words.as_mut_ptr().cast(), _mm256_permutevar8x32_epi32(lo, control));
        for i in 0..8 {
            assert!(words[i] == 8 - i as u32);
        }
        _mm512_storeu_si512(words.as_mut_ptr().cast(), _mm512_ror_epi32::<255>(wide));
        for i in 0..16 {
            assert!(words[i] == 2 * (i as u32 + 1));
        }
        println!("lane selection");

        let mut source = [0i8; 65];
        for i in 0..64 {
            source[i + 1] = (i + 1) as i8;
        }
        let mut out = [99i8; 66];
        let mask = 0x8001000180000005u64;
        let masked = _mm512_maskz_loadu_epi8(mask, source.as_ptr().add(1));
        _mm512_storeu_si512(out.as_mut_ptr().add(1).cast(), masked);
        assert!(out[0] == 99 && out[65] == 99);
        for i in 0..64 {
            let expected = if (mask >> i) & 1 != 0 { source[i + 1] } else { 0 };
            assert!(out[i + 1] == expected);
        }
        let empty = _mm512_maskz_loadu_epi8(0, core::ptr::null());
        _mm512_storeu_si512(out.as_mut_ptr().cast(), empty);
        for i in 0..64 {
            assert!(out[i] == 0);
        }
        println!("masked memory");
    }
}
