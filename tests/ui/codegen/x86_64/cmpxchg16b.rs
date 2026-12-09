// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d %t.o | FileCheck %s

use core::arch::asm;

// CHECK-LABEL: <cas16_att.nanorust_asm.
// CHECK: lock
// CHECK-NEXT: cmpxchg16b (%rsi)
#[unsafe(no_mangle)]
pub unsafe fn cas16_att(ptr: *mut [u64; 2], mut lo: u64, mut hi: u64, new_lo: u64, new_hi: u64) -> (u64, u64) {
    unsafe {
        asm!(
            "movq %rbx, {tmp}",
            "movq {new_lo}, %rbx",
            "lock cmpxchg16b (%rsi)",
            "movq {tmp}, %rbx",
            tmp = out(reg) _,
            new_lo = in(reg) new_lo,
            in("rcx") new_hi,
            in("rsi") ptr,
            inout("rax") lo,
            inout("rdx") hi,
            options(att_syntax),
        );
    }
    (lo, hi)
}

// CHECK-LABEL: <cas16_bare.nanorust_asm.
// CHECK-NOT: lock
// CHECK: cmpxchg16b (%rsi)
#[unsafe(no_mangle)]
pub unsafe fn cas16_bare(ptr: *mut [u64; 2], mut lo: u64, mut hi: u64, new_lo: u64, new_hi: u64) -> (u64, u64) {
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov rbx, {new_lo}",
            "cmpxchg16b [rsi]",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            new_lo = in(reg) new_lo,
            in("rcx") new_hi,
            in("rsi") ptr,
            inout("rax") lo,
            inout("rdx") hi,
        );
    }
    (lo, hi)
}

// CHECK-LABEL: <cas16_intel_oword.nanorust_asm.
// CHECK: lock
// CHECK-NEXT: cmpxchg16b (%rsi)
#[unsafe(no_mangle)]
pub unsafe fn cas16_intel_oword(ptr: *mut [u64; 2], mut lo: u64, mut hi: u64, new_lo: u64, new_hi: u64) -> (u64, u64) {
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov rbx, {new_lo}",
            "lock cmpxchg16b oword ptr [rsi]",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            new_lo = in(reg) new_lo,
            in("rcx") new_hi,
            in("rsi") ptr,
            inout("rax") lo,
            inout("rdx") hi,
        );
    }
    (lo, hi)
}

// CHECK-LABEL: <cas16_intel_xmmword.nanorust_asm.
// CHECK: lock
// CHECK-NEXT: cmpxchg16b (%rsi)
#[unsafe(no_mangle)]
pub unsafe fn cas16_intel_xmmword(ptr: *mut [u64; 2], mut lo: u64, mut hi: u64, new_lo: u64, new_hi: u64) -> (u64, u64) {
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov rbx, {new_lo}",
            "lock cmpxchg16b xmmword ptr [rsi]",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            new_lo = in(reg) new_lo,
            in("rcx") new_hi,
            in("rsi") ptr,
            inout("rax") lo,
            inout("rdx") hi,
        );
    }
    (lo, hi)
}
