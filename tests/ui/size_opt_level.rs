// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=s %backend --emit=obj -o "%t.os.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=z %backend --emit=obj -o "%t.oz.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o3.o" "%s"
// RUN: readelf -SW "%t.os.o" | %FileCheck --check-prefix=OBJ-SIZE "%s"
// RUN: readelf -SW "%t.oz.o" | %FileCheck --check-prefix=OBJ-SIZE "%s"
// RUN: readelf -SW "%t.o3.o" | %FileCheck --check-prefix=OBJ-SPEED "%s"
// RUN: python3 -c "import os, shutil, subprocess, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=s %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.os" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=z %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.oz" "%s"
// RUN: "%t.os" | %FileCheck --check-prefix=RUN-OUT "%s"
// RUN: "%t.oz" | %FileCheck --check-prefix=RUN-OUT "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.nanorust.text' not in out and '.nanorust.rodata' not in out and '.nanorust.data' not in out and '.nanorust.opt.size' not in out, out" "%t.os"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.nanorust.text' not in out and '.nanorust.rodata' not in out and '.nanorust.data' not in out and '.nanorust.opt.size' not in out, out" "%t.oz"

// OBJ-SIZE-DAG: .text.size_add_one {{.*}} AX {{.*}} 1
// OBJ-SIZE-DAG: .rodata.str1.1{{.*}} AMS {{.*}} 1
// OBJ-SIZE-DAG: .nanorust.opt.size PROGBITS {{.*}} 000000 00 E 0 0 1
// OBJ-SPEED-DAG: .text.size_add_one {{.*}} AX {{.*}} 16
// OBJ-SPEED-NOT: .nanorust.opt.size
// RUN-OUT: sum=46 msg=size-ok

use core::ffi::CStr;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn size_add_one(x: u64) -> u64 {
    x.wrapping_add(1)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn size_add_two(x: u64) -> u64 {
    x.wrapping_add(2)
}

#[inline(never)]
fn get_msg() -> &'static CStr {
    c"size-ok"
}

fn main() {
    let a = core::hint::black_box(size_add_one(10));
    let b = core::hint::black_box(size_add_two(33));
    let msg = get_msg().to_str().unwrap();
    println!("sum={} msg={}", a + b, msg);
}
