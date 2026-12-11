// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.a" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.b" "%s"
// RUN: "%t.a" | %FileCheck "%s"
// RUN: python3 -c "import sys; a=open(sys.argv[1],'rb').read(); b=open(sys.argv[2],'rb').read(); assert a == b, 'non-deterministic link output'; needle=b'UNIQUE_C9_SUBSTR_TOKEN_7391'; assert a.count(needle) == 1, f'expected 1 copy of {needle!r}, got {a.count(needle)}'" "%t.a" "%t.b"

// CHECK: ok=3

#[inline(never)]
fn full_str() -> &'static str {
    "PREFIX__UNIQUE_C9_SUBSTR_TOKEN_7391__SUFFIX"
}

#[inline(never)]
fn mid_str() -> &'static str {
    "UNIQUE_C9_SUBSTR_TOKEN_7391"
}

#[inline(never)]
fn suf_str() -> &'static str {
    "UNIQUE_C9_SUBSTR_TOKEN_7391__SUFFIX"
}

fn main() {
    let a = core::hint::black_box(full_str());
    let b = core::hint::black_box(mid_str());
    let c = core::hint::black_box(suf_str());
    assert!(a.contains(b));
    assert!(a.ends_with(c));
    assert_eq!(b.len(), 27);
    println!("ok=3");
}
