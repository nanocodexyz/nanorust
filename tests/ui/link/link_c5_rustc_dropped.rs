// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.rustc' not in out, 'found .rustc in linked binary: ' + out" "%t.bin"

// CHECK: rc_drop=42

#[unsafe(no_mangle)]
pub extern "C" fn link_c5_rc_drop_fn(x: u64) -> u64 {
    x.wrapping_mul(6).wrapping_add(6)
}

fn main() {
    println!("rc_drop={}", core::hint::black_box(link_c5_rc_drop_fn(6)));
}
