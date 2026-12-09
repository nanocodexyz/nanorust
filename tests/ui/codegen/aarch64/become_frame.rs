// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=0 %backend --emit=obj -o %t.linux.o0.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.linux.o0.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.linux.o3.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.linux.o3.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=0 %backend --emit=obj -o %t.darwin.o0.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin.o0.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.darwin.o3.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin.o3.o | %FileCheck %s

#![feature(explicit_tail_calls)]
#![allow(incomplete_features)]

type Op = fn(usize, u64, &[u8]) -> u64;
static TABLE: [Op; 2] = [step_a, step_b];

#[inline(never)]
fn bump(pc: &mut usize, acc: &mut u64) {
    *pc += 1;
    *acc = acc.wrapping_add(core::hint::black_box(1));
}

// CHECK-LABEL: step_a>:
// CHECK: bl {{.*}}
// CHECK: mov x17,
// CHECK: ldp x29, x30,
// CHECK-NEXT: add sp, sp,
// CHECK-NEXT: br x17
// CHECK-NOT: blr
#[unsafe(no_mangle)]
#[inline(never)]
pub fn step_a(mut pc: usize, mut acc: u64, code: &[u8]) -> u64 {
    if pc == code.len() {
        return acc;
    }
    bump(&mut pc, &mut acc);
    let f = TABLE[code[pc - 1] as usize];
    become f(pc, acc, code)
}

// CHECK-LABEL: step_b>:
// CHECK: bl {{.*}}
// CHECK: mov x17,
// CHECK: ldp x29, x30,
// CHECK-NEXT: add sp, sp,
// CHECK-NEXT: br x17
// CHECK-NOT: blr
#[unsafe(no_mangle)]
#[inline(never)]
pub fn step_b(mut pc: usize, mut acc: u64, code: &[u8]) -> u64 {
    if pc == code.len() {
        return acc;
    }
    bump(&mut pc, &mut acc);
    acc = acc.wrapping_mul(3);
    let f = TABLE[code[pc - 1] as usize];
    become f(pc, acc, code)
}

#[inline(never)]
fn touch(x: &mut u64) -> bool {
    core::hint::black_box(x);
    false
}

#[inline(never)]
fn done(n: u64) -> u64 {
    n
}

// CHECK-LABEL: step_direct>:
// CHECK: bl {{.*}}
// CHECK: sub{{s?}} x{{[0-9]+}},
// CHECK: ldp x29, x30,
// CHECK-NEXT: add sp, sp,
// CHECK-NEXT: b {{.*}}
// CHECK-NOT: blr
#[unsafe(no_mangle)]
#[inline(never)]
pub fn step_direct(mut n: u64) -> u64 {
    if touch(&mut n) {
        become done(n);
    }
    if n == 0 {
        return 0;
    }
    become step_direct(n - 1)
}
