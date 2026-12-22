// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib --crate-name nanorust_kernels -O -o "%t/libnanorust_kernels.rlib" "%S/Inputs/foreign_kernels.rs" 2> "%t/lib.err"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t/nir" %rustc %backend --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -Ccodegen-units=1 --extern nanorust_kernels="%t/libnanorust_kernels.rlib" --emit=obj="%t/caller.o" "%s" --crate-name kernel_foreign 2> "%t/caller.err"
// RUN: cat "%t/nir"/*.nir | %FileCheck "%s"
// RUN: %FileCheck --check-prefix=WARN "%s" --input-file="%t/caller.err"

// WARN: warning: nanorust: `nanorust_kernels::u256::add` declares kernel u256.add, but its source is not the kernel crate this backend was built with; compiling it as ordinary code

// CHECK-LABEL: func {{f[0-9]+}} "add_words"
// CHECK-NOT: kernel.u256
// CHECK: invoke [[ADD:f[0-9]+]](
// CHECK: return
#[unsafe(no_mangle)]
pub extern "C" fn add_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = nanorust_kernels::u256::add(*a, *b);
}

// CHECK-LABEL: func {{f[0-9]+}} "sub_words"
// CHECK-NOT: kernel.u256
// CHECK: invoke [[SUB:f[0-9]+]](
// CHECK: return
// CHECK: func [[ADD]] "{{.*}}nanorust_kernels4u2563add" import
// CHECK: func [[SUB]] "{{.*}}nanorust_kernels4u2563sub" import
#[unsafe(no_mangle)]
pub extern "C" fn sub_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = nanorust_kernels::u256::sub(*a, *b);
}
