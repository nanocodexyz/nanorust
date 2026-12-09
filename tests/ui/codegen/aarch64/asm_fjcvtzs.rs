// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C target-feature=+jsconv -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+jsconv "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C target-feature=+jsconv -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+jsconv "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::asm;

// DARWIN-LABEL: <_js_trunc.nanorust_asm.
// DARWIN: fjcvtzs w0, d0
// LINUX-LABEL: <js_trunc.nanorust_asm.
// LINUX: fjcvtzs w0, d0
#[unsafe(no_mangle)]
#[target_feature(enable = "jsconv")]
pub unsafe fn js_trunc(x: f64) -> i32 {
    let r: i32;
    unsafe {
        asm!("fjcvtzs {r:w}, {x:d}", r = out(reg) r, x = in(vreg) x);
    }
    r
}
