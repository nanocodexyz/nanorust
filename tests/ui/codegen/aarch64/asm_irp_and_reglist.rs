// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::asm;

// DARWIN-LABEL: <_irp_sum.nanorust_asm.
// DARWIN: mov x0, #0x0
// DARWIN-NEXT: add x0, x0, #0x1
// DARWIN-NEXT: add x0, x0, #0x2
// DARWIN-NEXT: add x0, x0, #0x3
// LINUX-LABEL: <irp_sum.nanorust_asm.
// LINUX: mov x0, #0x0
// LINUX-NEXT: add x0, x0, #0x1
// LINUX-NEXT: add x0, x0, #0x2
// LINUX-NEXT: add x0, x0, #0x3
#[unsafe(no_mangle)]
pub fn irp_sum() -> u64 {
    let r: u64;
    unsafe {
        asm!(
            "mov {r}, #0",
            ".irp n,1,2,3",
            r"add {r}, {r}, #\n",
            ".endr",
            r = out(reg) r,
        );
    }
    r
}

// DARWIN-LABEL: <_reglist_add.nanorust_asm.
// DARWIN: ld1.4s { v0, v1 }, [x0]
// DARWIN-NEXT: add.4s v0, v0, v1
// DARWIN-NEXT: mov.s w1, v0[0]
// LINUX-LABEL: <reglist_add.nanorust_asm.
// LINUX: ld1 { v0.4s, v1.4s }, [x0]
// LINUX-NEXT: add v0.4s, v0.4s, v1.4s
// LINUX-NEXT: mov w1, v0.s[0]
#[unsafe(no_mangle)]
pub unsafe fn reglist_add(state: *const u32) -> u32 {
    let out: u32;
    unsafe {
        asm!(
            "ld1.4s {{v0, v1}}, [{state}]",
            "add.4s v0, v0, v1",
            "mov {out:w}, v0.s[0]",
            state = in(reg) state,
            out = out(reg) out,
            out("v0") _,
            out("v1") _,
        );
    }
    out
}

// DARWIN-LABEL: <_reglist_trailing.nanorust_asm.
// DARWIN: ld1.4s { v0, v1 }, [x0]
// LINUX-LABEL: <reglist_trailing.nanorust_asm.
// LINUX: ld1 { v0.4s, v1.4s }, [x0]
#[unsafe(no_mangle)]
pub unsafe fn reglist_trailing(state: *const u32) -> u32 {
    let out: u32;
    unsafe {
        asm!(
            "ld1 {{v0, v1}}.4s, [{state}]",
            "add v0.4s, v0.4s, v1.4s",
            "mov {out:w}, v0.s[0]",
            state = in(reg) state,
            out = out(reg) out,
            out("v0") _,
            out("v1") _,
        );
    }
    out
}
