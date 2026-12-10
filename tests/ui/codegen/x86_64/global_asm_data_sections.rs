// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t" "%s"
// RUN: "%t"

use std::arch::global_asm;
use std::sync::atomic::{AtomicU32, Ordering};

static INIT: AtomicU32 = AtomicU32::new(0);

#[unsafe(no_mangle)]
static NR_TABLE: [u64; 2] = [11, 22];

#[unsafe(no_mangle)]
extern "C" fn nr_init() {
    INIT.fetch_add(7, Ordering::Relaxed);
}

extern "C" fn nr_sym_init() {
    INIT.fetch_add(100, Ordering::Relaxed);
}

global_asm!(".section .init_array,\"aw\",@init_array", ".p2align 3", ".quad nr_init", ".text");

global_asm!(".pushsection .init_array", ".quad {f}", ".popsection", f = sym nr_sym_init);

global_asm!(
    ".pushsection .data.nr_counter,\"aw\",@progbits",
    ".globl nr_counter",
    ".p2align 3",
    "nr_counter:",
    ".quad 41",
    ".quad NR_TABLE+8",
    ".popsection",
    ".section .rodata.nr_magic,\"a\",@progbits",
    ".globl nr_magic",
    "nr_magic:",
    ".long 0xdeadbeef",
    ".byte 1, 2",
    ".balign 8, 0xff",
    ".quad -3",
    ".bss",
    ".globl nr_zeros",
    "nr_zeros:",
    ".zero 32",
    ".text",
);

unsafe extern "C" {
    static mut nr_counter: [u64; 2];
    static nr_magic: [u8; 16];
    static nr_zeros: [u8; 32];
}

fn main() {
    assert_eq!(INIT.load(Ordering::Relaxed), 107);
    let counter = unsafe { &mut *std::ptr::addr_of_mut!(nr_counter) };
    assert_eq!(counter[0], 41);
    assert_eq!(unsafe { *(counter[1] as *const u64) }, 22);
    counter[0] += 1;
    assert_eq!(std::hint::black_box(counter[0]), 42);
    let magic = unsafe { nr_magic };
    assert_eq!(magic, [0xef, 0xbe, 0xad, 0xde, 1, 2, 0xff, 0xff, 0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]);
    assert!(unsafe { nr_zeros }.iter().all(|&b| b == 0));
}
