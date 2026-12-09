// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --macho --section-headers "%t.o" | %FileCheck "%s" --check-prefix=SEC
// RUN: %llvm-objdump -t "%t.o" | %FileCheck "%s" --check-prefix=SYM

#![no_std]

use core::sync::atomic::{AtomicU8, Ordering};

// SEC: __mysect 00000001 {{.*}} DATA
// SYM: __DATA,__mysect {{.*}}GUARD
#[used]
#[unsafe(link_section = "__DATA,__mysect,regular,no_dead_strip")]
static GUARD: AtomicU8 = AtomicU8::new(0);

#[unsafe(no_mangle)]
pub fn read_guard() -> u8 {
    GUARD.load(Ordering::Relaxed)
}
