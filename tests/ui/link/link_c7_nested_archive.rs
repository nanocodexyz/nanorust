// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"

// Create a C object that defines a symbol, pack it into a nested archive structure
// (simulating a native static lib bundled inside an rlib)
// RUN: echo 'int nested_c7_value(void) { return 99; }' | cc -xc -c -o "%t.inner.o" -
// RUN: ar rcs "%t.inner.a" "%t.inner.o"
// RUN: echo '.text' | as -o "%t.stub.o" -
// RUN: ar rcs "%t.outer.a" "%t.stub.o" "%t.inner.a"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg="%t.outer.a" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"

// CHECK: nested=99

unsafe extern "C" {
    fn nested_c7_value() -> i32;
}

fn main() {
    let v = unsafe { nested_c7_value() };
    println!("nested={v}");
}
