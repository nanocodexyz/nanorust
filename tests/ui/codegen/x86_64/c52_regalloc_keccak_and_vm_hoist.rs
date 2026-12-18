// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+bmi1,+bmi2 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+bmi1,+bmi2 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

#[inline(never)]
fn cold_vm_trap(a: u64, b: u64) -> u64 {
    black_box(a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b.rotate_left(19))
}

// CHECK-LABEL: <c52_vm_nanbox_hoist>:
// CHECK: movabsq $0x7ff8000000000000
// CHECK: jmpq *
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_vm_nanbox_hoist(code: &[u8], heap: &mut [u64; 8], mut fuel: i64) -> u64 {
    let mut pc = 0usize;
    let mut acc = 0u64;
    let mut aux = 7u64;
    const TAG_NAN: u64 = 0x7ff8_0000_0000_0000;
    const MASK48: u64 = 0x0000_ffff_ffff_ffff;
    while fuel > 0 && pc < code.len() {
        let op = code[pc];
        pc += 1;
        fuel -= 1;
        match op {
            0 => acc = (acc.wrapping_add(aux) & MASK48) | TAG_NAN,
            1 => acc = (acc.wrapping_sub(aux) & MASK48) | TAG_NAN,
            2 => aux = aux.wrapping_add(acc ^ TAG_NAN),
            3 => aux ^= heap[(acc & 7) as usize],
            4 => {
                heap[(aux & 7) as usize] = acc;
                acc = acc.wrapping_add(1);
            }
            5 => acc = ((acc.wrapping_add(88) ^ aux) & MASK48) | TAG_NAN,
            6 => acc = ((acc.wrapping_add(105) ^ aux) & MASK48) | TAG_NAN,
            7 => acc = ((acc.wrapping_add(122) ^ aux) & MASK48) | TAG_NAN,
            8 => acc = ((acc.wrapping_add(139) ^ aux) & MASK48) | TAG_NAN,
            9 => acc = ((acc.wrapping_add(156) ^ aux) & MASK48) | TAG_NAN,
            10 => acc = cold_vm_trap(acc, aux),
            11 => aux = cold_vm_trap(aux, acc),
            _ => acc = acc.wrapping_add(u64::from(op)),
        }
    }
    acc ^ aux
}

// CHECK-LABEL: <c52_leaf_redzone_no_pushm>:
// CHECK-NOT: subq {{.*}}, %rsp
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_leaf_redzone_no_pushm(inp: &[u64; 10], rounds: usize) -> u64 {
    let mut s = *inp;
    for r in 0..rounds {
        let k = (r as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        for i in 0..10 {
            let b = s[(i + 1) % 10];
            let c = s[(i + 2) % 10];
            s[i] = (s[i] ^ ((!b) & c)).rotate_left(((i * 7 + 3) % 63) as u32) ^ k;
        }
    }
    s.iter().fold(0u64, |acc, &x| acc ^ x)
}

fn main() {
    let mut code = [0u8; 128];
    for (i, b) in code.iter_mut().enumerate() {
        *b = if i % 32 == 31 { 10 + ((i / 32) & 1) as u8 } else { (i % 10) as u8 };
    }
    let mut heap = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let v = c52_vm_nanbox_hoist(black_box(&code), black_box(&mut heap), black_box(128));
    let inp = [1u64, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    let rz = c52_leaf_redzone_no_pushm(black_box(&inp), black_box(16));
    println!("{v:#018x} {rz:#018x}");
}
