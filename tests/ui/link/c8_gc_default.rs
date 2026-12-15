// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.gc" "%s"
// RUN: "%t.gc" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--no-gc-sections -o "%t.nogc" "%s"
// RUN: python3 -c "import os, sys; gc=os.path.getsize(sys.argv[1]); nogc=os.path.getsize(sys.argv[2]); r=gc/nogc; assert r < 0.99, f'gc/nogc ratio {r:.3f} >= 0.99 (gc={gc}, nogc={nogc})'" "%t.gc" "%t.nogc"

// CHECK: gc_default=42

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_gc_dead_a(x: u64) -> u64 {
    x.wrapping_mul(7).wrapping_add(42)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_gc_dead_b(x: u64) -> u64 {
    x.wrapping_mul(11).wrapping_add(99)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_gc_dead_c(x: u64) -> u64 {
    x.wrapping_mul(13).wrapping_add(77)
}

fn main() {
    let x = core::hint::black_box(0u64);
    println!("gc_default={}", c8_gc_dead_a(x));
}
