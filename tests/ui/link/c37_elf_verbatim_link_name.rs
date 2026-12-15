// UNSUPPORTED: darwin
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: echo 'int c37_verbatim_add(int a, int b) { return a + b; }' | cc -xc -c -o "%t.leaf.o" -
// RUN: ar rcs "%t.leaf.a" "%t.leaf.o"
// RUN: echo 'extern int c37_verbatim_add(int a, int b); int c37_hop_call(int x) { return c37_verbatim_add(x, 58); }' | cc -xc -c -o "%t.hop.o" -
// RUN: ar rcs "%t.hop.a" "%t.hop.o"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend --emit=obj -o "%t.obj.o" "%s"
// RUN: python3 -c "import sys; b=open(sys.argv[1],'rb').read(); assert b'\x01c37_verbatim_add' not in b, 'found raw SOH prefix in ELF object'; assert b'c37_verbatim_add' in b, 'missing stripped symbol'" "%t.obj.o"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg="%t.hop.a" -Clink-arg="%t.leaf.a" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"

// CHECK: verbatim_add=42
// CHECK: hop_call=100

unsafe extern "C" {
    #[link_name = "\u{1}c37_verbatim_add"]
    fn add_via_soh(a: i32, b: i32) -> i32;

    #[link_name = "\u{1}c37_hop_call"]
    fn hop_via_soh(x: i32) -> i32;
}

fn main() {
    let a = unsafe { add_via_soh(19, 23) };
    let b = unsafe { hop_via_soh(42) };
    println!("verbatim_add={a}");
    println!("hop_call={b}");
}
