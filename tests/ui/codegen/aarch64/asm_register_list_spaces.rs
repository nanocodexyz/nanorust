// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::asm;

// DARWIN: ld1.1d { v0, v1, v2, v3 }, [x0], #32
// DARWIN: ld1.1d { v4, v5, v6, v7 }, [x0], #32
// DARWIN: ld1r.2d { v26 }, [x1], #8
// DARWIN: eor3.16b v25, v20, v15, v10
// DARWIN: rax1.2d v30, v25, v27
// DARWIN: xar.2d v25, v1, v30, #0x3f
// DARWIN: bcax.16b v0, v25, v27, v26
// DARWIN: st1.1d { v0, v1, v2, v3 }, [x0], #32
// LINUX: ld1 { v0.1d, v1.1d, v2.1d, v3.1d }, [x0], #32
// LINUX: ld1 { v4.1d, v5.1d, v6.1d, v7.1d }, [x0], #32
// LINUX: ld1r { v26.2d }, [x1], #8
// LINUX: eor3 v25.16b, v20.16b, v15.16b, v10.16b
// LINUX: rax1 v30.2d, v25.2d, v27.2d
// LINUX: xar v25.2d, v1.2d, v30.2d, #0x3f
// LINUX: bcax v0.16b, v25.16b, v27.16b, v26.16b
// LINUX: st1 { v0.1d, v1.1d, v2.1d, v3.1d }, [x0], #32
#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn sha3_asm_spaces(state: *mut u64, rc: *const u64) {
    unsafe {
        asm!(
            "ld1.1d {{ v0- v3}}, [x0], #32",
            "ld1.1d {{ v4 - v7 }}, [x0], #32",
            "ld1r.2d {{ v26 }}, [x1], #8",
            "eor3.16b v25, v20, v15, v10",
            "rax1.2d v30, v25, v27",
            "xar.2d v25, v1, v30, #64 -  1",
            "bcax.16b v0, v25, v27, v26",
            "st1.1d {{ v0- v3}}, [x0], #32",
            in("x0") state,
            in("x1") rc,
            clobber_abi("C"),
            options(nostack),
        );
    }
}
