// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"

// Create three objects with cyclic cross-refs: a->b->c->a chain (effectively cyclic archives)
// RUN: echo 'extern int cyc_c7_c(void); int cyc_c7_a(void) { return cyc_c7_c() + 1; }' | cc -xc -c -o "%t.a.o" -
// RUN: echo 'extern int cyc_c7_a(void); int cyc_c7_b(void) { return cyc_c7_a() + 10; }' | cc -xc -c -o "%t.b.o" -
// RUN: echo 'int cyc_c7_c(void) { return 100; }' | cc -xc -c -o "%t.c.o" -
// RUN: ar rcs "%t.liba.a" "%t.a.o"
// RUN: ar rcs "%t.libb.a" "%t.b.o"
// RUN: ar rcs "%t.libc.a" "%t.c.o"
// Link in arbitrary order — nanorust-ld must resolve all transitively
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg="%t.libb.a" -Clink-arg="%t.liba.a" -Clink-arg="%t.libc.a" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"

// CHECK: cyclic=111

unsafe extern "C" {
    fn cyc_c7_b() -> i32;
}

fn main() {
    let v = unsafe { cyc_c7_b() };
    println!("cyclic={v}");
}
