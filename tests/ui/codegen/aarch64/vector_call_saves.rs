// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=0 %backend --emit=obj -o %t.linux.o0.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.linux.o0.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.linux.o3.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.linux.o3.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=0 %backend --emit=obj -o %t.darwin.o0.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin.o0.o | %FileCheck %s
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.darwin.o3.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.darwin.o3.o | %FileCheck %s

#![feature(rust_preserve_none_cc)]

unsafe extern "C" {
    fn sink(p: *mut [u8; 32]);
}

#[inline(never)]
pub extern "rust-preserve-none" fn pn_sink(p: *mut [u8; 32]) {
    unsafe { sink(p) }
}

// CHECK-LABEL: copy_call>:
// CHECK-NOT: d8
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x1]
// CHECK-NOT: d8
// CHECK: bl
// CHECK-NOT: d8
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn copy_call(dst: &mut [u8; 32], src: &[u8; 32]) {
    let mut t = *src;
    unsafe { sink(&mut t) };
    *dst = t;
}

// CHECK-LABEL: copy_preserve_none>:
// CHECK: stp d9, d8, [sp
// CHECK: bl
// CHECK: ldp d9, d8, [sp
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn copy_preserve_none(dst: &mut [u8; 32], src: &[u8; 32]) {
    let mut t = *src;
    pn_sink(&mut t);
    *dst = t;
}
