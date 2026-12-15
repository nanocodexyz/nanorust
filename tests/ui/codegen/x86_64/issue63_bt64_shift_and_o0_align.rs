// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --crate-type=lib --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s" --check-prefix=ASM
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 -C panic=abort %backend --crate-type=lib --emit=obj -o "%t.o0.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --cfg run_main -o "%t.bin" "%s"
// RUN: "%t.bin"

// ASM-LABEL: <i63_br64_eq1>:
// ASM-NOT: and
// ASM-NOT: shr
// ASM: btq
#[unsafe(no_mangle)]
pub extern "C" fn i63_br64_eq1(
    x: u64,
    n: u32,
    f: extern "C" fn() -> u64,
    g: extern "C" fn() -> u64,
) -> u64 {
    if ((x >> (n & 63)) & 1) == 1 { f() } else { g() }
}

// ASM-LABEL: <i63_sel64_cast_u64>:
// ASM-NOT: and
// ASM-NOT: shr
// ASM: btq
// ASM: retq
#[unsafe(no_mangle)]
pub extern "C" fn i63_sel64_cast_u64(x: u64, n: u32, a: u64, b: u64) -> u64 {
    if (x >> ((n & 63) as u64)) & 1 != 0 { a } else { b }
}

// ASM-LABEL: <i63_sel64_eq1>:
// ASM-NOT: and
// ASM-NOT: shr
// ASM: btq
// ASM: retq
#[unsafe(no_mangle)]
pub extern "C" fn i63_sel64_eq1(x: u64, n: u32, a: u64, b: u64) -> u64 {
    if ((x >> (n & 63)) & 1) == 1 { a } else { b }
}

// ASM-LABEL: <i63_sel64_ne0>:
// ASM-NOT: and
// ASM-NOT: shr
// ASM: btq
// ASM: retq
#[unsafe(no_mangle)]
pub extern "C" fn i63_sel64_ne0(x: u64, n: u32, a: u64, b: u64) -> u64 {
    if (x >> (n & 63)) & 1 != 0 { a } else { b }
}

// ASM-LABEL: <i63_sel64_ne1>:
// ASM-NOT: and
// ASM-NOT: shr
// ASM: btq
// ASM: retq
#[unsafe(no_mangle)]
pub extern "C" fn i63_sel64_ne1(x: u64, n: u32, a: u64, b: u64) -> u64 {
    if ((x >> (n & 63)) & 1) != 1 { a } else { b }
}

#[repr(align(536870912))]
pub struct Align512M(pub u64);

#[unsafe(no_mangle)]
pub fn i63_o0_align_512m(x: u64) -> usize {
    let local = Align512M(x);
    core::hint::black_box(&local as *const Align512M as usize)
}

#[cfg(run_main)]
extern "C" fn ret_one() -> u64 { 111 }
#[cfg(run_main)]
extern "C" fn ret_two() -> u64 { 222 }

#[cfg(run_main)]
fn main() {
    for bit in 0u32..64 {
        let x = 1u64 << bit;
        let other = (bit + 7) & 63;
        assert_eq!(i63_sel64_ne0(x, bit, 10, 20), 10);
        assert_eq!(i63_sel64_ne0(x, other, 10, 20), 20);
        assert_eq!(i63_sel64_eq1(x, bit, 10, 20), 10);
        assert_eq!(i63_sel64_eq1(x, other, 10, 20), 20);
        assert_eq!(i63_sel64_ne1(x, bit, 10, 20), 20);
        assert_eq!(i63_sel64_ne1(x, other, 10, 20), 10);
        assert_eq!(i63_sel64_cast_u64(x, bit + 128, 10, 20), 10);
        assert_eq!(i63_sel64_cast_u64(x, other + 128, 10, 20), 20);
        assert_eq!(i63_br64_eq1(x, bit, ret_one, ret_two), 111);
        assert_eq!(i63_br64_eq1(x, other, ret_one, ret_two), 222);
    }
}
