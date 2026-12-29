// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

// CHECK-LABEL: <_bit_const64>:
// CHECK-NEXT: tbnz x0, #0x28
#[unsafe(no_mangle)]
pub fn bit_const64(x: u64, flag: &mut u8) {
    if x & (1 << 40) == 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_bit_const8>:
// CHECK-NEXT: tbnz w0, #0x6
#[unsafe(no_mangle)]
pub fn bit_const8(x: u8, flag: &mut u8) {
    if x & 0x40 != 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_bit_kept>:
// CHECK: lsl [[BIT:w[0-9]+]]
// CHECK-NEXT: strb [[BIT]], [x2]
// CHECK-NEXT: and {{w[0-9]+}}, w0, [[BIT]]
#[unsafe(no_mangle)]
pub fn bit_kept(x: u8, n: u32, out: &mut u8, flag: &mut u8) {
    let bit = 1u8 << (n % 8);
    *out = bit;
    if x & bit != 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_bit_var16>:
// CHECK: and [[AMOUNT:w[0-9]+]], {{w[0-9]+}}, #0xf
// CHECK-NEXT: lsr [[SHIFTED:w[0-9]+]], w0, [[AMOUNT]]
// CHECK-NEXT: tbnz [[SHIFTED]], #0x0
#[unsafe(no_mangle)]
pub fn bit_var16(x: u16, n: u32, flag: &mut u8) {
    if x & (1u16 << (n & 31)) != 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_bit_var64>:
// CHECK-NEXT: lsr x[[SHIFTED:[0-9]+]], x0, x1
// CHECK-NEXT: tbnz w[[SHIFTED]], #0x0
#[unsafe(no_mangle)]
pub fn bit_var64(x: u64, n: u32, flag: &mut u8) {
    if x & (1 << n) != 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_jump_bit>:
// CHECK-NEXT: ubfx [[BYTE:x[0-9]+]], x1, #3, #5
// CHECK-NEXT: ldrb [[LOADED:w[0-9]+]], [x0, [[BYTE]]]
// CHECK-NEXT: and x[[AMOUNT:[0-9]+]], x1, #0x7
// CHECK-NEXT: lsr [[SHIFTED:w[0-9]+]], [[LOADED]], w[[AMOUNT]]
// CHECK-NEXT: tbnz [[SHIFTED]], #0x0
#[unsafe(no_mangle)]
pub fn jump_bit(table: &[u8; 32], pc: usize, flag: &mut u8) {
    if table[pc / 8 % 32] & (1 << (pc % 8)) != 0 {
        *flag = 1;
    }
}

// CHECK-LABEL: <_shift8_masked>:
// CHECK-NEXT: and [[AMOUNT:w[0-9]+]], w1, #0x7
// CHECK-NEXT: lsl w0, w0, [[AMOUNT]]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn shift8_masked(x: u8, n: u32) -> u8 {
    x << (n % 8)
}
