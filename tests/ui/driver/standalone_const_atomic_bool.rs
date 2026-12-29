// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="atomic-probe"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/build.rs"
// RUN: printf '#[cfg(atomic_ok)]\nfn main() { println!("passed"); }\n#[cfg(not(atomic_ok))]\nfn main() { panic!("missing build script output"); }\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust build --standalone -j 1
// RUN: "%t.dir/target/debug/atomic-probe" | %FileCheck "%s"
// CHECK: passed

use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release, SeqCst};

static ENABLED: AtomicBool = AtomicBool::new(false);
static READY: AtomicBool = AtomicBool::new(true);

fn main() {
    assert!(!ENABLED.load(Relaxed));
    ENABLED.store(true, Relaxed);
    assert!(ENABLED.load(Relaxed));
    assert!(READY.load(Acquire));
    READY.store(false, Release);
    assert!(!READY.load(SeqCst));
    ENABLED.store(false, SeqCst);
    if !ENABLED.load(Acquire) {
        println!("cargo:rustc-cfg=atomic_ok");
    }
}
