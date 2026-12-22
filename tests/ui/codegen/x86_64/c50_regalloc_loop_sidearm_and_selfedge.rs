// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

#[inline(never)]
fn slow_helper(x: u64, k: u64) -> u64 {
    black_box(x.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ k)
}

// CHECK-LABEL: <c50_vm_loop_selfedge>:
// CHECK: jmpq *
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_vm_loop_selfedge(
    code: &[u8],
    inv0: u64,
    inv1: u64,
    inv2: u64,
    inv3: u64,
    inv4: u64,
    mut budget: i64,
) -> u64 {
    let mut pc = 0usize;
    let mut acc = 1u64;
    while budget > 0 && pc < code.len() {
        let op = code[pc];
        match op {
            124 => acc = acc.wrapping_add(1),
            125 => acc = acc.wrapping_add(3),
            126 => acc = acc.wrapping_mul(5),
            127 => acc ^= 0x55,
            128 => acc = acc.rotate_left(3),
            129 => acc = acc.wrapping_sub(7),
            130 => acc = slow_helper(acc, inv0),
            131 => acc = slow_helper(acc, inv1),
            132 => acc = slow_helper(acc, inv2),
            133 => acc = slow_helper(acc, inv3),
            134 => acc = slow_helper(acc, inv4),
            _ => acc = acc.wrapping_add(u64::from(op)),
        }
        pc += 1;
        budget -= 1;
    }
    acc
}

fn main() {
    let mut prog = [0u8; 64];
    for (i, b) in prog.iter_mut().enumerate() {
        *b = match i % 12 {
            0..=10 => (124 + (i % 11)) as u8,
            _ => 200,
        };
    }
    let out = c50_vm_loop_selfedge(
        black_box(&prog),
        black_box(11),
        black_box(22),
        black_box(33),
        black_box(44),
        black_box(55),
        black_box(64),
    );
    println!("{out:#018x}");
}
