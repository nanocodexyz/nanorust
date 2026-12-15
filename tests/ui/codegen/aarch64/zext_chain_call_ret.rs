// REQUIRES: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

// Darwin extends a u8 return to 32 bits only; bits 32..63 of x0 are unspecified.
// `v as u32 as u64` must clear them even when the inner zext is skipped
// because `v` is a zeroext call result.

std::arch::global_asm!(
    ".globl _dirty_u8",
    ".p2align 2",
    "_dirty_u8:",
    "  movz x0, #0x5",
    "  movk x0, #0xdead, lsl #32",
    "  ret",
);

unsafe extern "C" {
    fn dirty_u8() -> u8;
}

#[inline(never)]
fn widen() -> u64 {
    let v = unsafe { dirty_u8() };
    let w = v as u32;
    w as u64
}

fn main() {
    assert_eq!(widen(), 5);
}
