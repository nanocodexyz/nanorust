// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// DARWIN-LABEL: <_load_x2>:
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}}, [x8]
// DARWIN: ret
// LINUX-LABEL: <load_x2>:
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}}, [x8]
// LINUX: ret
#[unsafe(no_mangle)]
pub unsafe fn load_x2(inp: *const u8) -> uint8x16x2_t {
    unsafe { vld1q_u8_x2(inp) }
}

// DARWIN-LABEL: <_store_x2>:
// DARWIN: dup.16b
// DARWIN: dup.16b
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// DARWIN: ret
// LINUX-LABEL: <store_x2>:
// LINUX: dup
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// LINUX: ret
#[unsafe(no_mangle)]
pub unsafe fn store_x2(out: *mut u8, a: u8, b: u8) {
    unsafe {
        let va = vdupq_n_u8(a);
        let vb = vdupq_n_u8(b);
        vst1q_u8_x2(out, uint8x16x2_t(va, vb));
    }
}

// DARWIN-LABEL: <_store_x4>:
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0, #0x20]
// DARWIN: ret
// LINUX-LABEL: <store_x4>:
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0, #0x20]
// LINUX: ret
#[unsafe(no_mangle)]
pub unsafe fn store_x4(out: *mut u8, v: uint8x16x4_t) {
    unsafe { vst1q_u8_x4(out, v); }
}
