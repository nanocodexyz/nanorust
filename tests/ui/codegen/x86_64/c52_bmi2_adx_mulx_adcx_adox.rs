// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+bmi2,+adx %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+bmi2,+adx %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c52_u256_mul_wide>:
// CHECK: mulxq
// CHECK: adcxq
// CHECK: adoxq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_u256_mul_wide(a: &[u64; 4], b: &[u64; 4]) -> [u64; 8] {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let s = u128::from(a[i]) * u128::from(b[j]) + u128::from(t[i + j]) + carry;
            t[i + j] = s as u64;
            carry = s >> 64;
        }
        t[i + 4] = carry as u64;
    }
    t
}

fn main() {
    let a = [
        0x1111_2222_3333_4444u64,
        0x5555_6666_7777_8888,
        0x9999_aaaa_bbbb_cccc,
        0xdddd_eeee_ffff_0001,
    ];
    let b = [
        0xfedc_ba98_7654_3211u64,
        0x0123_4567_89ab_cdef,
        0xa5a5_a5a5_5a5a_5a5a,
        0x9e37_79b9_7f4a_7c15,
    ];
    let out = c52_u256_mul_wide(black_box(&a), black_box(&b));
    let h = out.iter().fold(0u64, |acc, &x| acc.rotate_left(11) ^ x);
    println!("{h:#018x}");
}
