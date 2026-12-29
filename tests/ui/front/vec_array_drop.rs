// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="vec_array_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/vec_array_drop"

use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Item(u32);

impl Drop for Item {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct Ticket;

impl Drop for Ticket {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let items = vec![Item(11), Item(22)];
    let failed: Result<[Item; 3], Vec<Item>> = items.try_into();
    let items = match failed {
        Err(items) => items,
        Ok(_) => panic!(),
    };
    assert!(DROPS.load(Ordering::SeqCst) == 0);
    assert!(items.len() == 2);
    assert!(items[0].0 == 11);
    let pair = match <[Item; 2]>::try_from(items) {
        Ok(pair) => pair,
        Err(_) => panic!(),
    };
    assert!(pair[1].0 == 22);
    assert!(DROPS.load(Ordering::SeqCst) == 0);
    drop(pair);
    assert!(DROPS.load(Ordering::SeqCst) == 2);

    let mut tickets = Vec::new();
    tickets.push(Ticket);
    let result: Result<[Ticket; 2], Vec<Ticket>> = tickets.try_into();
    assert!(result.is_err());
    assert!(DROPS.load(Ordering::SeqCst) == 2);
    drop(result);
    assert!(DROPS.load(Ordering::SeqCst) == 3);
}
