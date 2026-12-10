// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib --crate-name nanorust_kernels -O --emit=link="%t/libnanorust_kernels.rlib" "%S/../../../../crates/kernels/src/lib.rs"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t/nir" %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -Ccodegen-units=1 --extern nanorust_kernels="%t/libnanorust_kernels.rlib" --emit=obj="%t/caller.o" "%s" --crate-name kernel_u256_add
// RUN: cat "%t/nir"/*.nir | %FileCheck "%s"

// CHECK-LABEL: func {{f[0-9]+}} "add_words"
// CHECK: = kernel.u256.add
// CHECK-NOT: call
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn add_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = nanorust_kernels::u256::add(*a, *b);
}
