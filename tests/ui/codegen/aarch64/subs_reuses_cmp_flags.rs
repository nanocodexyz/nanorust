// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

// CHECK-LABEL: <_spend32>:
// CHECK-NEXT: subs w0, w0, #0xfff
// CHECK-NEXT: b.lo
#[unsafe(no_mangle)]
pub fn spend32(gas: u32, flag: &mut u8) -> u32 {
    let left = gas.wrapping_sub(4095);
    if gas < 4095 {
        *flag = 1;
    }
    left
}

// CHECK-LABEL: <_spend_imm>:
// CHECK-NEXT: subs x0, x0, #0x3
// CHECK-NEXT: b.lo
#[unsafe(no_mangle)]
pub fn spend_imm(gas: u64, flag: &mut u8) -> u64 {
    let left = gas.wrapping_sub(3);
    if gas < 3 {
        *flag = 1;
    }
    left
}

// CHECK-LABEL: <_spend_reg>:
// CHECK-NEXT: subs x0, x0, x1
// CHECK-NEXT: b.lo
#[unsafe(no_mangle)]
pub fn spend_reg(gas: u64, cost: u64, flag: &mut u8) -> u64 {
    let left = gas.wrapping_sub(cost);
    if gas < cost {
        *flag = 1;
    }
    left
}

// CHECK-LABEL: <_spend_stored>:
// CHECK-NEXT: sub [[LEFT:x[0-9]+]], x0, #0x3
// CHECK-NEXT: str [[LEFT]], [x1]
// CHECK-NEXT: cmp x0, #0x3
// CHECK-NEXT: b.lo
#[unsafe(no_mangle)]
pub fn spend_stored(gas: u64, out: &mut u64, flag: &mut u8) -> u64 {
    let left = gas.wrapping_sub(3);
    *out = left;
    if gas < 3 {
        *flag = 1;
    }
    gas
}

// CHECK-LABEL: <_step_neg>:
// CHECK-NEXT: adds x0, x0, #0x5
// CHECK-NEXT: b.eq
#[unsafe(no_mangle)]
pub fn step_neg(x: i64, flag: &mut u8) -> i64 {
    let next = x.wrapping_add(5);
    if x == -5 {
        *flag = 1;
    }
    next
}
