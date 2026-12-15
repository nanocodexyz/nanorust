// RUN: env NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t.nir" %rustc %backend --edition=2024 --target x86_64-unknown-linux-gnu --crate-type=lib -Ccodegen-units=1 -Copt-level=3 --emit=obj="%t.o" "%s"
// RUN: cat "%t.nir"/*.nir | %FileCheck "%s"

// CHECK: [[COUNT:v[0-9]+]] = iconst.i64 3{{$}}
// CHECK: vshl.i32x4 {{v[0-9]+}}, [[COUNT]]
// CHECK: vshl.i32x4 {{v[0-9]+}}, [[COUNT]]

use std::arch::x86_64::{__m256i, _mm256_sllv_epi32};
use std::mem::transmute;

#[target_feature(enable = "avx2")]
unsafe fn shift<const K: u64>(a: __m256i) -> __m256i {
    let count = K as u32;
    unsafe { _mm256_sllv_epi32(a, transmute([count; 8])) }
}

#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe fn narrow(a: __m256i) -> __m256i {
    unsafe { shift::<0x1_0000_0003>(a) }
}
