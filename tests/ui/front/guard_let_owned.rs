// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="guard_let_owned"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/guard_let_owned"

use std::sync::atomic::{AtomicU32, Ordering};

static DROPS: AtomicU32 = AtomicU32::new(0);

struct Payload(u32);

impl Drop for Payload {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

fn probe(n: u32) -> Result<Payload, Payload> {
    if n == 1 { Err(Payload(1)) } else { Ok(Payload(n)) }
}

fn select(n: u32, accept: bool) -> u32 {
    match n {
        0 => 0,
        _ if let Ok(value) = probe(n) && accept => value.0,
        _ => 99,
    }
}

fn main() {
    assert!(select(1, true) == 99);
    assert!(DROPS.load(Ordering::SeqCst) == 1);
    assert!(select(2, false) == 99);
    assert!(DROPS.load(Ordering::SeqCst) == 3);
    assert!(select(4, true) == 4);
    assert!(DROPS.load(Ordering::SeqCst) == 7);
}
