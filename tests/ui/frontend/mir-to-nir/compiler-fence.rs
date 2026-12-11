// RUN: env NANORUST_LOWER_ONLY=1 NANORUST_DUMP_IR="%t.nir" %rustc %backend --edition=2024 --crate-type=lib -Ccodegen-units=1 -Cpanic=abort -Copt-level=3 --emit=obj="%t.o" "%s" --crate-name fence_test
// RUN: cat "%t.nir"/*.nir | %FileCheck "%s"

// CHECK-LABEL: func {{f[0-9]+}} "{{.*}}compiler_fence" local
// CHECK: fence compiler
// CHECK: return

// CHECK-LABEL: func {{f[0-9]+}} "{{.*}}atomic5fence" local
// CHECK: fence seq_cst
// CHECK: return

// CHECK-LABEL: func {{f[0-9]+}} "asm_ptr_escape"
// CHECK: memset
// CHECK: store{{.*}}volatile
// CHECK: fence compiler
// CHECK: return
#[unsafe(no_mangle)]
pub fn hardware_fence() {
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

#[unsafe(no_mangle)]
pub fn compiler_fence_barrier() {
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[unsafe(no_mangle)]
pub fn asm_ptr_escape(x: u8) {
    let mut buf = [x; 16];
    unsafe {
        core::arch::asm!("/* {0} */", in(reg) buf.as_mut_ptr());
    }
}
