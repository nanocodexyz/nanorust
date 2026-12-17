// UNSUPPORTED: darwin
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=1 -Clink-arg=-Wl,--icf=safe -o "%t.t1" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=4 -Clink-arg=-Wl,--icf=safe -o "%t.t4" "%s"
// RUN: python3 -c "import sys; assert open(sys.argv[1],'rb').read() == open(sys.argv[2],'rb').read(), 'T=1 vs T=4 layout bucket determinism mismatch'" "%t.t1" "%t.t4"
// RUN: "%t.t4" | %FileCheck "%s"

// CHECK: layout_bucket_ok=true

#[repr(align(64))]
struct CacheLine([u64; 8]);

#[repr(align(16))]
struct Align16([u64; 2]);

static CL_RO: CacheLine = CacheLine([1, 2, 3, 4, 5, 6, 7, 8]);
static A16_RO: Align16 = Align16([10, 20]);
static mut CL_BSS: CacheLine = CacheLine([0; 8]);

#[inline(never)]
#[cold]
fn cold_panic_path(x: u64) -> u64 {
    if x == u64::MAX {
        panic!("unexpected sentinel {x}");
    }
    x.wrapping_add(1)
}

#[inline(never)]
fn hot_compute(x: u64) -> u64 {
    let cl = core::hint::black_box(&CL_RO);
    let a16 = core::hint::black_box(&A16_RO);
    assert_eq!((cl as *const CacheLine as usize) % 64, 0);
    assert_eq!((a16 as *const Align16 as usize) % 16, 0);
    let mut acc = x;
    for &v in &cl.0 {
        acc = acc.wrapping_add(v);
    }
    acc.wrapping_add(a16.0[0]).wrapping_add(a16.0[1])
}

fn main() {
    let bss_ptr = core::ptr::addr_of!(CL_BSS) as usize;
    assert_eq!(bss_ptr % 64, 0);
    let v = hot_compute(core::hint::black_box(7));
    let c = cold_panic_path(v);
    assert_eq!(v, 73);
    assert_eq!(c, 74);
    println!("layout_bucket_ok=true");
}
