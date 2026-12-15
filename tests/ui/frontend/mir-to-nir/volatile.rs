// RUN: env NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t.nir" %rustc %backend --edition=2024 --crate-type=lib -Ccodegen-units=1 -Cpanic=abort -Copt-level=3 --emit=obj="%t.o" "%s" --crate-name volatile_test
// RUN: cat "%t.nir"/*.nir | %FileCheck "%s"

// CHECK-LABEL: func {{f[0-9]+}} "pulse"
// CHECK: store{{.*}}volatile
// CHECK: store{{.*}}volatile
// CHECK: return

// CHECK-LABEL: func {{f[0-9]+}} "read_twice"
// CHECK: load.i32{{.*}}volatile
// CHECK: load.i32{{.*}}volatile
// CHECK: iadd.i32
// CHECK: return

// CHECK-LABEL: func {{f[0-9]+}} "touch"
// CHECK: load.i32{{.*}}volatile
// CHECK: return
#[unsafe(no_mangle)]
pub unsafe fn read_twice(p: *const i32) -> i32 {
    unsafe {
        let a = core::ptr::read_volatile(p);
        let b = core::ptr::read_volatile(p);
        a + b
    }
}

#[unsafe(no_mangle)]
pub unsafe fn pulse(p: *mut u8) {
    unsafe {
        core::ptr::write_volatile(p, 1);
        core::ptr::write_volatile(p, 0);
    }
}

#[unsafe(no_mangle)]
pub unsafe fn touch(p: *const i32) {
    unsafe {
        core::ptr::read_volatile(p);
    }
}
