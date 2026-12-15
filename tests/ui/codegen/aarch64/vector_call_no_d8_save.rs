// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

use core::arch::aarch64::{vaddq_u8, vld1q_u8, vst1q_u8};

unsafe extern "C" {
    fn sink(p: *const u8);
}

// CHECK-LABEL: <_vector_live_across_call>:
// CHECK-NOT: d8
// CHECK: bl
// CHECK-NOT: d8
// CHECK: ret
#[unsafe(no_mangle)]
pub unsafe fn vector_live_across_call(a: *const u8, out: *mut u8) {
    unsafe {
        let v = vld1q_u8(a);
        sink(out);
        vst1q_u8(out, vaddq_u8(v, v));
    }
}
