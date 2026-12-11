// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib --crate-name nanorust_kernels -O -o "%t/libnanorust_kernels.rlib" "%S/../../../../crates/kernels/src/lib.rs"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t/nir" %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -Ccodegen-units=1 --extern nanorust_kernels="%t/libnanorust_kernels.rlib" --emit=obj="%t/caller.o" "%s" --crate-name kernel_u256_ops
// RUN: cat "%t/nir"/*.nir | %FileCheck "%s"

use nanorust_kernels::u256;

// CHECK-LABEL: func {{f[0-9]+}} "div_rem_words"
// CHECK: = kernel.u256.div_rem v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn div_rem_words(out: &mut [u64; 8], a: &[u64; 4], b: &[u64; 4]) {
    *out = u256::div_rem(*a, *b);
}

// CHECK-LABEL: func {{f[0-9]+}} "eq_words"
// CHECK: = kernel.u256.eq v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn eq_words(a: &[u64; 4], b: &[u64; 4]) -> bool {
    u256::eq(*a, *b)
}

// CHECK-LABEL: func {{f[0-9]+}} "is_zero_words"
// CHECK: = kernel.u256.is_zero v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn is_zero_words(a: &[u64; 4]) -> bool {
    u256::is_zero(*a)
}

// CHECK-LABEL: func {{f[0-9]+}} "lt_words"
// CHECK: = kernel.u256.lt v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn lt_words(a: &[u64; 4], b: &[u64; 4]) -> bool {
    u256::lt(*a, *b)
}

// CHECK-LABEL: func {{f[0-9]+}} "mul_words"
// CHECK: = kernel.u256.mul v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn mul_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = u256::mul(*a, *b);
}

// CHECK-LABEL: func {{f[0-9]+}} "sar_words"
// CHECK: = kernel.u256.sar v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn sar_words(out: &mut [u64; 4], a: &[u64; 4], shift: u64) {
    *out = u256::sar(*a, shift);
}

// CHECK-LABEL: func {{f[0-9]+}} "shl_words"
// CHECK: = kernel.u256.shl v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn shl_words(out: &mut [u64; 4], a: &[u64; 4], shift: u64) {
    *out = u256::shl(*a, shift);
}

// CHECK-LABEL: func {{f[0-9]+}} "shr_words"
// CHECK: = kernel.u256.shr v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn shr_words(out: &mut [u64; 4], a: &[u64; 4], shift: u64) {
    *out = u256::shr(*a, shift);
}

// CHECK-LABEL: func {{f[0-9]+}} "sub_words"
// CHECK: = kernel.u256.sub v
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn sub_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = u256::sub(*a, *b);
}

// CHECK-LABEL: func {{f[0-9]+}} "__nanorust_kernel_u256_div_rem" weak hidden c ({{(i64, ){7}i64}}) -> ({{(i64, ){7}i64}}) inline_never {
// CHECK: udiv.i64
// CHECK: umulhi.i64
