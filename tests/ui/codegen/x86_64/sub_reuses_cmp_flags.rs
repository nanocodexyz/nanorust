// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn %t.o | %FileCheck %s

// CHECK-LABEL: <sub_reuses_cmp_flags>:
// CHECK: subq
// CHECK-NOT: cmpq
// CHECK: cmov
// CHECK: retq
#[unsafe(no_mangle)]
pub fn sub_reuses_cmp_flags(a: u64, b: u64) -> (u64, u64) {
    let diff = a.wrapping_sub(b);
    let min = if a < b { a } else { b };
    (diff, min)
}
