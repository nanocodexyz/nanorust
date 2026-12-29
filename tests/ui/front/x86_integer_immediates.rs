// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="x86_integer_immediates"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: x86 immediate out of range

use core::arch::x86_64::*;

fn main() {
    unsafe {
        let a = _mm512_setzero_si512();
        let b = _mm256_setzero_si256();
        let _ = _mm512_inserti64x4::<2>(a, b);
    }
}
