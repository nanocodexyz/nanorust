// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::asm;

// DARWIN-LABEL: <_if_expr.nanorust_asm.
// DARWIN: mov x0, #0x5
// DARWIN-NEXT: add x0, x0, #0x2
// LINUX-LABEL: <if_expr.nanorust_asm.
// LINUX: mov x0, #0x5
// LINUX-NEXT: add x0, x0, #0x2
#[unsafe(no_mangle)]
pub fn if_expr() -> u64 {
    let r: u64;
    unsafe {
        asm!(
            ".if 0 != 3",
            "mov {r}, #5",
            ".else",
            "mov {r}, #9",
            ".endif",
            ".if (1 << 2) - 4",
            "add {r}, {r}, #1",
            ".elseif 2 > 1 && 3",
            "add {r}, {r}, #2",
            ".endif",
            r = out(reg) r,
        );
    }
    r
}

// DARWIN-LABEL: <_if_strings.nanorust_asm.
// DARWIN: mov x0, #0x7
// DARWIN-NEXT: add x0, x0, #0x1
// LINUX-LABEL: <if_strings.nanorust_asm.
// LINUX: mov x0, #0x7
// LINUX-NEXT: add x0, x0, #0x1
#[unsafe(no_mangle)]
pub fn if_strings() -> u64 {
    let r: u64;
    unsafe {
        asm!(
            ".ifc v0,v0",
            "mov {r}, #7",
            ".endif",
            ".ifnc v0,v1",
            ".irp n,1",
            r"add {r}, {r}, #\n",
            ".endr",
            ".else",
            "add {r}, {r}, #3",
            ".endif",
            r = out(reg) r,
        );
    }
    r
}
