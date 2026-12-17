// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=c51_i128_lsb_check "%t.o" | %FileCheck --check-prefix=CHECK-A "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=c51_i128_lsb_branch "%t.o" | %FileCheck --check-prefix=CHECK-B "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-A-LABEL: <c51_i128_lsb_check>:
// CHECK-A: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_i128_lsb_check(x: u128, a: u64, b: u64) -> u64 {
    let bit = (x & 1u128) as u8;
    if bit == 0 {
        a.wrapping_add(1)
    } else {
        b.wrapping_add(2)
    }
}

// CHECK-B-LABEL: <c51_i128_lsb_branch>:
// CHECK-B: test
// CHECK-B: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_i128_lsb_branch(mut x: u128, steps: usize) -> u128 {
    let mut acc = 0u128;
    for _ in 0..steps {
        let low = (x & 1u128) as u8;
        if low != 0 {
            acc = acc.wrapping_add(x);
        } else {
            acc ^= x >> 1;
        }
        x = x.wrapping_mul(6364136223846793005u128).wrapping_add(1);
    }
    acc
}

fn main() {
    let mut sum = 0u64;
    for i in 0u128..16 {
        let x = (i << 96) | (i.wrapping_mul(0x1234_5678_9abc_def1));
        sum = sum.wrapping_add(c51_i128_lsb_check(black_box(x), black_box(10), black_box(20)));
    }
    let wide = c51_i128_lsb_branch(black_box(0xdead_beef_cafe_babe_0123_4567_89ab_cdef), black_box(32));
    println!("{sum:#018x} {wide:#034x}");
}
