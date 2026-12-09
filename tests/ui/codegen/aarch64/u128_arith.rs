// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

// CHECK-LABEL: <_mac>:
// CHECK-NOT: madd
// CHECK: umulh
// CHECK: mul
// CHECK: adds
// CHECK: adc
// CHECK: ret

// CHECK-LABEL: <_mul_half_zero>:
// CHECK: umulh
// CHECK: madd
// CHECK-NOT: madd
// CHECK: mul
// CHECK: ret

// CHECK-LABEL: <_mulw>:
// CHECK-NOT: madd
// CHECK: umulh
// CHECK: mul
// CHECK: ret

// CHECK-LABEL: <_shl100>:
// CHECK: lsl x1, x0, #36
// CHECK: mov x0, #0x0
// CHECK: ret

// CHECK-LABEL: <_shl52>:
// CHECK: extr x1, x1, x0, #0xc
// CHECK: lsl x0, x0, #52
// CHECK: ret

// CHECK-LABEL: <_shl64>:
// CHECK: mov x1, x0
// CHECK: mov x0, #0x0
// CHECK: ret

// CHECK-LABEL: <_shr52>:
// CHECK: extr x0, x1, x0, #0x34
// CHECK-NEXT: ret

// CHECK-LABEL: <_sshr100>:
// CHECK: asr x0, x1, #36
// CHECK: asr x1, x1, #63
// CHECK: ret

// CHECK-LABEL: <_sshr52>:
// CHECK: extr x0, x1, x0, #0x34
// CHECK: asr x1, x1, #52
// CHECK: ret

// CHECK-LABEL: <_ushr52_full>:
// CHECK: extr x0, x1, x0, #0x34
// CHECK: lsr x1, x1, #52
// CHECK: ret

#[inline(never)]
#[unsafe(no_mangle)]
pub fn mulw(a: u64, b: u64) -> u128 {
    (a as u128) * (b as u128)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn shr52(x: u128) -> u64 {
    (x >> 52) as u64
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn mac(acc: u128, a: u64, b: u64) -> u128 {
    acc + (a as u128) * (b as u128)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn mul_half_zero(a: u128, b: u64) -> u128 {
    a.wrapping_mul(b as u128)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn shl52(x: u128) -> u128 {
    x << 52
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn shl64(x: u128) -> u128 {
    x << 64
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn shl100(x: u128) -> u128 {
    x << 100
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn ushr52_full(x: u128) -> u128 {
    x >> 52
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn sshr52(x: i128) -> i128 {
    x >> 52
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn sshr100(x: i128) -> i128 {
    x >> 100
}
