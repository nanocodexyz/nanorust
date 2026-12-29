// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tls_refcell_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tls_refcell_drop"

use std::cell::RefCell;
use std::sync::atomic::{AtomicU32, Ordering};

static DROPS: AtomicU32 = AtomicU32::new(0);
static INITS: AtomicU32 = AtomicU32::new(0);

struct Item([u64; 3]);

impl Drop for Item {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0[0] as u32, Ordering::SeqCst);
    }
}

fn init() -> RefCell<Item> {
    INITS.fetch_add(1, Ordering::SeqCst);
    RefCell::new(Item([1, 2, 3]))
}

thread_local! {
    static FIRST: RefCell<Item> = init();
    static SECOND: RefCell<Item> = init();
}

fn main() {
    FIRST.set(Item([4, 5, 6]));
    assert!(INITS.load(Ordering::SeqCst) == 0);
    FIRST.set(Item([8, 9, 10]));
    assert!(DROPS.load(Ordering::SeqCst) == 4);
    let old = SECOND.replace(Item([16, 17, 18]));
    assert!(INITS.load(Ordering::SeqCst) == 1 && old.0[2] == 3);
    assert!(DROPS.load(Ordering::SeqCst) == 4);
    assert!(FIRST.with_borrow(|x| x.0[1]) == 9);
    assert!(SECOND.with_borrow(|x| x.0[1]) == 17);
    let capture = Item([32, 33, 34]);
    assert!(SECOND.with_borrow(move |x| {
        let _ = &capture;
        x.0[1] + capture.0[1]
    }) == 50);
    assert!(DROPS.load(Ordering::SeqCst) == 36);
    drop(old);
    assert!(DROPS.load(Ordering::SeqCst) == 37);
}
