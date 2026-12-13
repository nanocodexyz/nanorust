// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.darwin.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin.o | %FileCheck %s --check-prefixes=CHECK,LSE
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 -C target-feature=-lse %backend --emit=obj -o %t.darwin-llsc.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin-llsc.o | %FileCheck %s --check-prefixes=CHECK,LLSC
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 -C target-feature=+lse %backend --emit=obj -o %t.lse.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.lse.o | %FileCheck %s --check-prefixes=CHECK,LSE
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.llsc.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.llsc.o | %FileCheck %s --check-prefixes=CHECK,LLSC

#![no_std]

use core::sync::atomic::{AtomicU8, AtomicU16, AtomicU32, AtomicU64, Ordering};

// CHECK-LABEL: add64>:
// LSE-NEXT: ldaddal x1, x0, [x0]
// LLSC: ldaxr x
// LLSC: stlxr w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn add64(a: &AtomicU64, value: u64) -> u64 {
    a.fetch_add(value, Ordering::SeqCst)
}

// CHECK-LABEL: and32>:
// LSE-NEXT: mvn [[INVERTED:w[0-9]+]], w1
// LSE-NEXT: ldclrl [[INVERTED]], w0, [x0]
// LLSC: ldxr w
// LLSC: stlxr w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn and32(a: &AtomicU32, value: u32) -> u32 {
    a.fetch_and(value, Ordering::Release)
}

// CHECK-LABEL: cas16>:
// LSE-NOT: xr
// LSE: caslh w{{[0-9]+}}, w{{[0-9]+}}, [x0]
// LSE-NOT: xr
// LLSC: ldxrh w
// LLSC: stlxrh w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn cas16(a: &AtomicU16, old: u16, new: u16) -> u16 {
    match a.compare_exchange(old, new, Ordering::Release, Ordering::Relaxed) {
        Ok(value) | Err(value) => value,
    }
}

// CHECK-LABEL: cas32>:
// LSE-NOT: xr
// LSE: cas w{{[0-9]+}}, w{{[0-9]+}}, [x0]
// LSE-NOT: xr
// LLSC: ldxr w
// LLSC: stxr w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn cas32(a: &AtomicU32, old: u32, new: u32) -> u32 {
    match a.compare_exchange(old, new, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(value) | Err(value) => value,
    }
}

// CHECK-LABEL: cas64>:
// LSE-NOT: xr
// LSE: casal x{{[0-9]+}}, x{{[0-9]+}}, [x0]
// LSE-NOT: xr
// LLSC: ldaxr x
// LLSC: stlxr w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn cas64(a: &AtomicU64, old: u64, new: u64) -> bool {
    a.compare_exchange(old, new, Ordering::SeqCst, Ordering::SeqCst).is_ok()
}

// CHECK-LABEL: cas8>:
// LSE-NOT: xr
// LSE: casab w{{[0-9]+}}, w{{[0-9]+}}, [x0]
// LSE-NOT: xr
// LLSC: ldaxrb w
// LLSC: stxrb w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn cas8(a: &AtomicU8, old: u8, new: u8) -> bool {
    a.compare_exchange(old, new, Ordering::Acquire, Ordering::Acquire).is_ok()
}

// CHECK-LABEL: sub8>:
// LSE-NEXT: neg [[NEGATED:w[0-9]+]], w1
// LSE-NEXT: ldaddab [[NEGATED]], w0, [x0]
// LLSC: ldaxrb w
// LLSC: stxrb w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn sub8(a: &AtomicU8, value: u8) -> u8 {
    a.fetch_sub(value, Ordering::Acquire)
}

// CHECK-LABEL: swap64>:
// LSE-NEXT: swp x1, x0, [x0]
// LLSC: ldxr x
// LLSC: stxr w
// CHECK: ret
#[unsafe(no_mangle)]
pub fn swap64(a: &AtomicU64, value: u64) -> u64 {
    a.swap(value, Ordering::Relaxed)
}
