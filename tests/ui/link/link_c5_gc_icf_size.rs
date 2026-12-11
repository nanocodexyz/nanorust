// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.stripped" "%s"
// RUN: "%t.stripped" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.symtab' not in out, out; assert '.rustc' not in out, out" "%t.stripped"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.unstripped" "%s"
// RUN: python3 -c "import os, sys; s=os.path.getsize(sys.argv[1]); u=os.path.getsize(sys.argv[2]); assert s < u, f'stripped {s} >= unstripped {u}'" "%t.stripped" "%t.unstripped"

// CHECK: gc_icf=55

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn link_c5_gc_icf_dup_a(x: u64) -> u64 {
    x.wrapping_mul(5).wrapping_add(5)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn link_c5_gc_icf_dup_b(x: u64) -> u64 {
    x.wrapping_mul(5).wrapping_add(5)
}

fn main() {
    let x = core::hint::black_box(10u64);
    println!("gc_icf={}", link_c5_gc_icf_dup_a(x));
}
