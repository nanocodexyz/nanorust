// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"

// CHECK: lazy_archive_ok=42

fn main() {
    println!("lazy_archive_ok=42");
}
