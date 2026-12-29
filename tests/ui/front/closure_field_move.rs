// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="closure_field_move"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/closure_field_move"
// RUN: sed 's/assert!(consume() == "first");/let _a = consume(); let _b = consume();/' "%t.dir/src/main.rs" > "%t.dir/bad.rs" && mv "%t.dir/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=TWICE
// TWICE: use of moved value `consume`
// RUN: grep -v '^//' "%s" | sed 's/assert!(consume() == "first");/let _bad = pair.0;/' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=FIELD
// FIELD: use of moved value `pair`

use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Item(usize);
impl Drop for Item {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

struct Batch {
    tag: usize,
    payload: Item,
    spare: Item,
    entries: Vec<(usize, Item)>,
}

fn once(run: bool, action: impl FnOnce() -> Result<usize, ()>) -> Result<usize, ()> {
    if !run {
        return Ok(0);
    }
    action()
}

struct Sink(usize);

impl Sink {
    fn finish(&self, item: Item) -> Result<usize, ()> {
        Ok(self.0 + item.0)
    }

    fn send(&self, run: bool, fail: bool) -> Result<usize, ()> {
        let batch = Batch {
            tag: 8,
            payload: Item(1),
            spare: Item(1000),
            entries: vec![(3, Item(10)), (4, Item(100))],
        };
        let tag = batch.tag;
        let result = once(run, || {
            let mut sum = 0;
            for (id, value) in batch.entries {
                sum += id + value.0;
                if fail {
                    return Err(());
                }
            }
            assert!(sum == 117);
            self.finish(batch.payload)
        });
        assert!(DROPS.load(Ordering::SeqCst) == 111);
        assert!(batch.tag == tag);
        assert!(batch.spare.0 == 1000);
        result
    }
}

fn main() {
    let pair = (String::from("first"), String::from("next"));
    let consume = || {
        assert!(pair.1.len() == 4);
        pair.0
    };
    assert!(consume() == "first");
    assert!(pair.1 == "next");
    let copy = || pair.1.len();
    assert!(copy() == 4);
    assert!(copy() == 4);

    let sink = Sink(2);
    assert!(sink.send(true, false).unwrap() == 3);
    assert!(DROPS.load(Ordering::SeqCst) == 1111);
    DROPS.store(0, Ordering::SeqCst);
    assert!(sink.send(false, false).unwrap() == 0);
    assert!(DROPS.load(Ordering::SeqCst) == 1111);
    DROPS.store(0, Ordering::SeqCst);
    assert!(sink.send(true, true).is_err());
    assert!(DROPS.load(Ordering::SeqCst) == 1111);
}
