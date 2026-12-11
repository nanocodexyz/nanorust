// RUN: env NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t.nir" %rustc %backend --edition=2024 --crate-type=lib -Ccodegen-units=1 -Cpanic=abort -Copt-level=3 --emit=obj="%t.o" "%s" --crate-name blackbox_test
// RUN: cat "%t.nir"/*.nir | %FileCheck "%s"

// CHECK-LABEL: func {{f[0-9]+}} "black_box_scalar"
// CHECK: load{{.*}}volatile
// CHECK: store{{.*}}volatile
// CHECK: return
#[unsafe(no_mangle)]
pub fn black_box_scalar(x: u64) -> u64 {
    core::hint::black_box(x)
}
