// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --macho --private-headers "%t.o" | %FileCheck "%s" --check-prefix=SEC
// RUN: %llvm-objdump --macho -r "%t.o" | %FileCheck "%s" --check-prefix=REL

#![no_std]

use core::sync::atomic::{AtomicU32, Ordering};

#[unsafe(no_mangle)]
static INIT: AtomicU32 = AtomicU32::new(0);

#[unsafe(no_mangle)]
extern "C" fn nr_init() {
    INIT.store(7, Ordering::Relaxed);
}

core::arch::global_asm!(".section __DATA,__mod_init_func,mod_init_funcs", ".p2align 3", ".quad _nr_init", ".text");

// SEC: sectname __mod_init_func
// SEC-NEXT: segname __DATA
// SEC: size 0x0000000000000008
// SEC: align 2^3 (8)
// SEC: nreloc 1
// SEC-NEXT: type S_MOD_INIT_FUNC_POINTERS
// REL: Relocation information (__DATA,__mod_init_func) 1 entries
// REL-NEXT: address
// REL-NEXT: 00000000 False ?( 3) True UNSIGND False _nr_init
#[unsafe(no_mangle)]
pub fn read_init() -> u32 {
    INIT.load(Ordering::Relaxed)
}
