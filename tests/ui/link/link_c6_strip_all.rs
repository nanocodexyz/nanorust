// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-s -o "%t.stripped" "%s"
// RUN: "%t.stripped" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.symtab' not in out, out; assert '.strtab' not in out or '.dynstr' in out, out" "%t.stripped"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.unstripped" "%s"
// RUN: python3 -c "import os, sys; s=os.path.getsize(sys.argv[1]); u=os.path.getsize(sys.argv[2]); r=s/u; assert r < 0.95, f'stripped/unstripped ratio {r:.3f} >= 0.95 (stripped={s}, unstripped={u})'" "%t.stripped" "%t.unstripped"

// CHECK: strip_all_ok=1

fn main() {
    println!("strip_all_ok=1");
}
