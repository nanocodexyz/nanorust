// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.exec" "%s"
// RUN: "%t.exec" | %FileCheck "%s"

// CHECK: hello=10

#[inline(never)]
fn fmt_a(x: u64) -> String {
    format!("value is {x}")
}

#[inline(never)]
fn fmt_b(x: u64) -> String {
    format!("value is {x}")
}

fn main() {
    let x = core::hint::black_box(10u64);
    let a = fmt_a(x);
    let b = fmt_b(x);
    assert_eq!(a, b);
    println!("hello={x}");
}
