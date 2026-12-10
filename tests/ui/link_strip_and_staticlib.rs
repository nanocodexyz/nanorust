// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 --crate-type=rlib -C opt-level=s -C lto=off %backend -o "%t.rlib" "%s"
// RUN: python3 -c "import os, subprocess, sys; d=sys.argv[2]+'.rlib_x'; os.makedirs(d, exist_ok=True); subprocess.check_call(['ar','x',sys.argv[1]], cwd=d); objs=[os.path.join(d,f) for f in os.listdir(d) if f.endswith('.o')]; out=''.join(subprocess.check_output(['readelf','-SW',o],text=True) for o in objs); assert '.nanorust.ir' in out, out" "%t.rlib" "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 --crate-type=staticlib -C opt-level=s -C strip=debuginfo %backend -o "%t.a" "%s"
// RUN: python3 -c "import os, subprocess, sys; d=sys.argv[2]+'.a_x'; os.makedirs(d, exist_ok=True); subprocess.check_call(['ar','x',sys.argv[1]], cwd=d); objs=[os.path.join(d,f) for f in os.listdir(d) if f.endswith('.o')]; assert objs; out=''.join(subprocess.check_output(['readelf','-SW',o],text=True) for o in objs); bad=[s for s in ('.nanorust.ir','.llvmbc','.llvmcmd','.nanorust.opt.size','.debug_info','.debug_line') if s in out]; assert not bad, bad" "%t.a" "%t"
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 --cfg test_bin -C opt-level=s -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.stripped" "%s"
// RUN: "%t.stripped" | %FileCheck --check-prefix=STRIP-OUT "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.symtab' not in out and '.strtab' not in out, out" "%t.stripped"

// STRIP-OUT: stripped=99

#[unsafe(no_mangle)]
pub extern "C" fn link_entry(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(9)
}

#[cfg(test_bin)]
fn main() {
    println!("stripped={}", core::hint::black_box(link_entry(30)));
}
