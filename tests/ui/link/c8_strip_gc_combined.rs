// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.strip_gc" "%s"
// RUN: "%t.strip_gc" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['readelf','-SW',sys.argv[1]],text=True); assert '.symtab' not in out, out" "%t.strip_gc"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 -C strip=symbols %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--no-gc-sections -Clink-arg=-Wl,--no-icf -o "%t.strip_nogc" "%s"
// RUN: python3 -c "import os, sys; a=os.path.getsize(sys.argv[1]); b=os.path.getsize(sys.argv[2]); r=a/b; assert r < 0.99, f'strip+gc/strip-only ratio {r:.3f} >= 0.99 (a={a}, b={b})'" "%t.strip_gc" "%t.strip_nogc"

// CHECK: strip_gc=42

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_strip_gc_used(x: u64) -> u64 {
    x.wrapping_mul(6).wrapping_add(42)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_strip_gc_dead1(x: u64) -> u64 {
    x.wrapping_mul(7).wrapping_add(100)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_strip_gc_dead2(x: u64) -> u64 {
    x.wrapping_mul(8).wrapping_add(200)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_strip_gc_dead3(x: u64) -> u64 {
    x.wrapping_mul(9).wrapping_add(300)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn c8_strip_gc_dead4(x: u64) -> u64 {
    x.wrapping_mul(10).wrapping_add(400)
}

fn main() {
    let x = core::hint::black_box(0u64);
    println!("strip_gc={}", c8_strip_gc_used(x));
}
