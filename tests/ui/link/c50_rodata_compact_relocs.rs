// UNSUPPORTED: darwin
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.a" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.b" "%s"
// RUN: "%t.a" | %FileCheck "%s"
// RUN: python3 -c "import sys; a=open(sys.argv[1],'rb').read(); b=open(sys.argv[2],'rb').read(); assert a == b, 'non-deterministic link output'; needle=b'C50_RODATA_COMPACT_TOKEN_8842'; assert a.count(needle) == 1, f'expected 1 copy of {needle!r}, got {a.count(needle)}'" "%t.a" "%t.b"

// CHECK: rodata_compact_ok=true

#[repr(align(32))]
struct AlignedTable([u64; 4]);

static ALIGNED_A: AlignedTable = AlignedTable([0x1122334455667788, 0x99aabbccddeeff00, 3, 4]);
static ALIGNED_B: AlignedTable = AlignedTable([0x1122334455667788, 0x99aabbccddeeff00, 3, 5]);

#[inline(never)]
fn whole_token() -> &'static str {
    "HEAD__C50_RODATA_COMPACT_TOKEN_8842__TAIL"
}

#[inline(never)]
fn mid_token() -> &'static str {
    "C50_RODATA_COMPACT_TOKEN_8842"
}

#[inline(never)]
fn tail_token() -> &'static str {
    "C50_RODATA_COMPACT_TOKEN_8842__TAIL"
}

#[inline(never)]
fn head_token() -> &'static str {
    "HEAD__C50_RODATA_COMPACT_TOKEN_8842"
}

#[inline(never)]
fn aligned_sum() -> u64 {
    let a = core::hint::black_box(&ALIGNED_A);
    let b = core::hint::black_box(&ALIGNED_B);
    assert_eq!((a as *const AlignedTable as usize) % 32, 0);
    assert_eq!((b as *const AlignedTable as usize) % 32, 0);
    a.0[0].wrapping_add(a.0[3]).wrapping_add(b.0[3])
}

fn main() {
    let w = core::hint::black_box(whole_token());
    let m = core::hint::black_box(mid_token());
    let t = core::hint::black_box(tail_token());
    let h = core::hint::black_box(head_token());
    assert!(w.starts_with(h));
    assert!(w.ends_with(t));
    assert!(w.contains(m));
    assert_eq!(m.len(), 29);
    assert_eq!(aligned_sum(), 0x1122334455667788u64.wrapping_add(9));
    println!("rodata_compact_ok=true");
}
