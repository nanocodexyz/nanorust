// RUN: env NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t.nir" %rustc %backend --edition=2024 --crate-type=lib -Ccodegen-units=1 -Cpanic=abort -Coverflow-checks=off --emit=obj="%t.o" "%s" --crate-name wrapping_add
// RUN: cat "%t.nir"/*.nir | %FileCheck "%s"

// CHECK-LABEL: func {{f[0-9]+}} "wrapping_add"
// CHECK: [[SUM:v[0-9]+]] = iadd.i64
// CHECK: return [[SUM]]
#[unsafe(no_mangle)]
pub extern "C" fn wrapping_add(lhs: u64, rhs: u64) -> u64 {
    lhs + rhs
}
