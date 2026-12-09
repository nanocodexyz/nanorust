// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d %t.o | FileCheck %s

use core::arch::x86_64::*;

// CHECK-LABEL: <crc32_u16>:
// CHECK: crc32w
#[target_feature(enable = "sse4.2")]
#[unsafe(no_mangle)]
pub unsafe fn crc32_u16(crc: u32, data: u16) -> u32 {
    _mm_crc32_u16(crc, data)
}

// CHECK-LABEL: <crc32_u32>:
// CHECK: crc32l
#[target_feature(enable = "sse4.2")]
#[unsafe(no_mangle)]
pub unsafe fn crc32_u32(crc: u32, data: u32) -> u32 {
    _mm_crc32_u32(crc, data)
}

// CHECK-LABEL: <crc32_u64>:
// CHECK: crc32q
#[target_feature(enable = "sse4.2")]
#[unsafe(no_mangle)]
pub unsafe fn crc32_u64(crc: u64, data: u64) -> u64 {
    _mm_crc32_u64(crc, data)
}

// CHECK-LABEL: <crc32_u8>:
// CHECK: crc32b
#[target_feature(enable = "sse4.2")]
#[unsafe(no_mangle)]
pub unsafe fn crc32_u8(crc: u32, data: u8) -> u32 {
    _mm_crc32_u8(crc, data)
}

// CHECK-LABEL: <ifma_madd52_128>:
// CHECK: retq
#[target_feature(enable = "avx512ifma,avx512vl")]
#[unsafe(no_mangle)]
pub unsafe fn ifma_madd52_128(acc: __m128i, a: __m128i, b: __m128i) -> __m128i {
    let lo = _mm_madd52lo_epu64(acc, a, b);
    _mm_madd52hi_epu64(lo, a, b)
}

// CHECK-LABEL: <ifma_madd52_256>:
// CHECK: retq
#[target_feature(enable = "avx512ifma,avx512vl")]
#[unsafe(no_mangle)]
pub unsafe fn ifma_madd52_256(acc: __m256i, a: __m256i, b: __m256i) -> __m256i {
    let lo = _mm256_madd52lo_epu64(acc, a, b);
    _mm256_madd52hi_epu64(lo, a, b)
}

// CHECK-LABEL: <ifma_madd52_512>:
// CHECK: retq
#[target_feature(enable = "avx512ifma")]
#[unsafe(no_mangle)]
pub unsafe fn ifma_madd52_512(acc: __m512i, a: __m512i, b: __m512i) -> __m512i {
    let lo = _mm512_madd52lo_epu64(acc, a, b);
    _mm512_madd52hi_epu64(lo, a, b)
}
