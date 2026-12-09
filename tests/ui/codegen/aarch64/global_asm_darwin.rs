// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: %llvm-objdump -t "%t.o" | %FileCheck "%s" --check-prefix=SYM

#![no_std]

use core::arch::global_asm;

global_asm!(
    ".globl _nr_five",
    "_nr_five:",
    "mov w0, #5",
    "ret",
);

unsafe extern "C" {
    fn nr_five() -> u32;
}

// SYM: g     F __TEXT,__text _nr_five
// CHECK-LABEL: <_nr_five>:
// CHECK: mov w0, #0x5
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn call_nr_five() -> u32 {
    unsafe { nr_five() }
}
