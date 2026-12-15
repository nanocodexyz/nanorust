// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.noicf" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=safe -o "%t.safe" "%s"
// RUN: "%t.safe" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; s=lambda p,n: next((int(l.split(']')[1].split()[4],16) for l in subprocess.check_output(['readelf','-SW',p],text=True).splitlines() if f'] {n} ' in l),0); t0,t1=s(sys.argv[1],'.text'),s(sys.argv[2],'.text'); e0,e1=s(sys.argv[1],'.eh_frame'),s(sys.argv[2],'.eh_frame'); assert t1<t0, f'text {t1} vs {t0}'; assert e1<=e0, f'eh {e1} vs {e0}'" "%t.noicf" "%t.safe"

// CHECK: sum=18

use std::fmt;

struct TagA(u64);
struct TagB(u64);
struct TagC(u64);

impl fmt::Display for TagA {
    #[inline(never)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "val={}", self.0)
    }
}
impl fmt::Display for TagB {
    #[inline(never)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "val={}", self.0)
    }
}
impl fmt::Display for TagC {
    #[inline(never)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "val={}", self.0)
    }
}

#[inline(never)]
fn render(d: &dyn fmt::Display) -> usize {
    format!("{d}").len()
}

fn main() {
    let a = TagA(core::hint::black_box(10));
    let b = TagB(core::hint::black_box(20));
    let c = TagC(core::hint::black_box(30));
    let total = render(&a) + render(&b) + render(&c);
    println!("sum={total}");
}
