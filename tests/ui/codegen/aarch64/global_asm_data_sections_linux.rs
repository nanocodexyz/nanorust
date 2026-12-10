// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump -r "%t.o" | %FileCheck "%s" --check-prefix=REL
// RUN: %llvm-objdump -t "%t.o" | %FileCheck "%s" --check-prefix=SYM
// RUN: %llvm-objdump -s -j .rodata.nr_magic "%t.o" | %FileCheck "%s" --check-prefix=MAGIC

#![no_std]

use core::sync::atomic::{AtomicU32, Ordering};

#[unsafe(no_mangle)]
static INIT: AtomicU32 = AtomicU32::new(0);

#[unsafe(no_mangle)]
extern "C" fn nr_init() {
    INIT.store(7, Ordering::Relaxed);
}

core::arch::global_asm!(
    ".pushsection .init_array,\"aw\",@init_array",
    ".p2align 3",
    ".quad nr_init",
    ".popsection",
    ".section .rodata.nr_magic,\"a\",@progbits",
    ".globl nr_magic",
    "nr_magic:",
    ".long 0xdeadbeef",
    ".balign 8, 0xff",
    ".quad INIT+4",
    ".text",
);

// REL: RELOCATION RECORDS FOR [.init_array]:
// REL-NEXT: OFFSET
// REL-NEXT: 0000000000000000 R_AARCH64_ABS64 nr_init
// REL: RELOCATION RECORDS FOR [.rodata.nr_magic]:
// REL-NEXT: OFFSET
// REL-NEXT: 0000000000000008 R_AARCH64_ABS64 INIT+0x4
// SYM: g O .rodata.nr_magic 0000000000000010 nr_magic
// MAGIC: 0000 efbeadde ffffffff 00000000 00000000
#[unsafe(no_mangle)]
pub fn read_init() -> u32 {
    INIT.load(Ordering::Relaxed)
}
