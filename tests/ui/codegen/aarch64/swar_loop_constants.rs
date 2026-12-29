// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

// CHECK-LABEL: <_find_backslash>:
// CHECK: movk [[QUOTE:x[0-9]+]], #0x5c5c, lsl #48
// CHECK: movk [[ONES:x[0-9]+]], #0xfefe, lsl #48
// CHECK-NOT: movk
// CHECK: ldr [[WORD:x[0-9]+]], [x{{[0-9]+}}]
// CHECK-NEXT: eor [[X:x[0-9]+]], [[WORD]], [[QUOTE]]
// CHECK-NEXT: add {{x[0-9]+}}, [[X]], [[ONES]]
// CHECK-NOT: movk
#[unsafe(no_mangle)]
pub fn find_backslash(words: &[u64]) -> usize {
    for (index, &word) in words.iter().enumerate() {
        let x = word ^ 0x5c5c_5c5c_5c5c_5c5c;
        if x.wrapping_sub(0x0101_0101_0101_0101) & !x & 0x8080_8080_8080_8080 != 0 {
            return index;
        }
    }
    words.len()
}

// CHECK-LABEL: <_mix>:
// CHECK: movk [[PRIME:x[0-9]+]], #0x100, lsl #32
// CHECK-NOT: movk
// CHECK: mul {{x[0-9]+}}, {{x[0-9]+}}, [[PRIME]]
// CHECK-NOT: movk
// CHECK: ret
#[unsafe(no_mangle)]
pub fn mix(words: &[u64]) -> u64 {
    let mut acc = 0u64;
    for &word in words {
        acc = (acc ^ word).wrapping_mul(0x0000_0100_0000_01b3);
    }
    acc
}
