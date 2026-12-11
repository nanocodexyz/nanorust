// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"

// Create two C objects with cross-references: rev_b calls rev_a, but liba.a comes before libb.a
// RUN: echo 'int rev_c7_a(void) { return 77; }' | cc -xc -c -o "%t.a.o" -
// RUN: echo 'extern int rev_c7_a(void); int rev_c7_b(void) { return rev_c7_a() + 1; }' | cc -xc -c -o "%t.b.o" -
// RUN: ar rcs "%t.liba.a" "%t.a.o"
// RUN: ar rcs "%t.libb.a" "%t.b.o"
// Link with liba BEFORE libb (reverse dependency order) — nanorust-ld must handle this
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg="%t.liba.a" -Clink-arg="%t.libb.a" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"

// CHECK: reverse=78

unsafe extern "C" {
    fn rev_c7_b() -> i32;
}

fn main() {
    let v = unsafe { rev_c7_b() };
    println!("reverse={v}");
}
