// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"

#![no_std]

// CHECK-LABEL: <i67_scan>:
// CHECK: andl $0xfff,
// CHECK: cmpl $0xff0,
// CHECK: pcmpeqb
// CHECK: pmovmskb
#[unsafe(no_mangle)]
pub unsafe fn i67_scan(p: *const u8, n: usize) -> usize {
    let mut i = 0;
    while i < n {
        if unsafe { *p.add(i) } == 0x20 {
            break;
        }
        i += 1;
    }
    i
}
