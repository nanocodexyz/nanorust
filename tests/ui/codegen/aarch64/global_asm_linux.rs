// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: %llvm-objdump -t "%t.o" | %FileCheck "%s" --check-prefix=SYM

#![no_std]

use core::arch::global_asm;

global_asm!(
    ".globl nr_five",
    "nr_five:",
    "mov w0, #{val}",
    "ret",
    val = const 5,
);

unsafe extern "C" {
    fn nr_five() -> u32;
}

// SYM: g     F .text{{.*}} nr_five
// CHECK-LABEL: <nr_five>:
// CHECK: mov w0, #0x5
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn call_nr_five() -> u32 {
    unsafe { nr_five() }
}
