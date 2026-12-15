// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.exec" "%s"
// RUN: "%t.exec" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.symtab' not in out, out" "%t.exec"

// CHECK: result=42

#[inline(never)]
fn compute_a(x: u64) -> u64 {
    if x == 0 {
        panic!("compute_a: zero input");
    }
    x.wrapping_mul(6).wrapping_add(6)
}

#[inline(never)]
fn compute_b(x: u64) -> u64 {
    if x == 0 {
        panic!("compute_b: zero input");
    }
    x.wrapping_mul(6).wrapping_add(6)
}

fn main() {
    let x = core::hint::black_box(6u64);
    let a = compute_a(x);
    let _ = compute_b(x);
    println!("result={a}");
}
