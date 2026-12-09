// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

#[repr(align(65536))]
struct Big(u8);

// DARWIN-LABEL: <_align64k>:
// DARWIN: and x17, x16, #0xffffffffffff0000
// DARWIN: ldr xzr, [sp]
// DARWIN: ret
// LINUX-LABEL: <align64k>:
// LINUX: and x17, x16, #0xffffffffffff0000
// LINUX: ldr xzr, [sp]
// LINUX: ret
#[unsafe(no_mangle)]
pub fn align64k(v: u8) -> usize {
    let b = Big(v);
    let p = core::hint::black_box(&b as *const Big) as usize;
    let _ = core::hint::black_box(b.0);
    p & 65535
}
