// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+avx512f,+avx512vl,+avx512bw,+avx512dq %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx512f,+avx512vl,+avx512bw,+avx512dq %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c52_keccak_chi_rho8>:
// CHECK: vpternlogq $0xd2
// CHECK: vprolq $0x11
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_keccak_chi_rho8(a: &[u64; 8], b: &[u64; 8], c: &[u64; 8], out: &mut [u64; 8]) {
    let mut t = [0u64; 8];
    for i in 0..8 {
        t[i] = (a[i] ^ ((!b[i]) & c[i])).rotate_left(17);
    }
    *out = t;
}

// CHECK-LABEL: <c52_ternary_xor3_8>:
// CHECK: vpternlogq $0x96
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_ternary_xor3_8(a: &[u64; 8], b: &[u64; 8], c: &[u64; 8], out: &mut [u64; 8]) {
    let mut t = [0u64; 8];
    for i in 0..8 {
        t[i] = (a[i] ^ b[i]) ^ c[i];
    }
    *out = t;
}

fn main() {
    let mut a = [0u64; 8];
    let mut b = [0u64; 8];
    let mut c = [0u64; 8];
    for i in 0..8 {
        a[i] = 0x0123_4567_89ab_cdefu64.wrapping_mul(i as u64 + 1);
        b[i] = 0xfedc_ba98_7654_3210u64.wrapping_mul(i as u64 + 3);
        c[i] = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 5);
    }
    let mut o1 = [0u64; 8];
    let mut o2 = [0u64; 8];
    c52_keccak_chi_rho8(black_box(&a), black_box(&b), black_box(&c), black_box(&mut o1));
    c52_ternary_xor3_8(black_box(&a), black_box(&b), black_box(&c), black_box(&mut o2));
    let h1 = o1.iter().fold(0u64, |acc, &x| acc.rotate_left(7) ^ x);
    let h2 = o2.iter().fold(0u64, |acc, &x| acc.rotate_left(7) ^ x);
    println!("{h1:#018x} {h2:#018x}");
}
