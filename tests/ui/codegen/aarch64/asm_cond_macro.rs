// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s"

#![no_std]

use core::arch::asm;

// CHECK-LABEL: <{{_?}}check_if_ifc>:
// CHECK: mov x0, #0x0
// CHECK: add x0, x0, #0x1
// CHECK: add x0, x0, #0x2
// CHECK: add x0, x0, #0x4
// CHECK: add x0, x0, #0x8
// CHECK: ret
#[unsafe(no_mangle)]
pub extern "C" fn check_if_ifc() -> u64 {
    let out: u64;
    unsafe {
        asm!(
            "mov x0, #0",
            ".macro ADD_CONST reg, imm=4",
            r"add \reg, \reg, #\imm",
            ".endm",
            ".if 0 != 3",
            "add x0, x0, #1",
            ".else",
            "add x0, x0, #99",
            ".endif",
            ".ifc v0,v0",
            "add x0, x0, #2",
            ".else",
            "add x0, x0, #88",
            ".endif",
            ".irp r, v0, v1",
            r".ifc \r, v0",
            "ADD_CONST x0",
            ".else",
            "ADD_CONST x0, 8",
            ".endif",
            ".endr",
            out("x0") out,
        );
    }
    out
}
