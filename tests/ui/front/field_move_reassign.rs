// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="field_move_reassign"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/field_move_reassign"

use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Guard(usize);

impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

struct Client {
    guard: Guard,
    label: Option<String>,
}

impl Client {
    fn named(mut self, name: String) -> Self {
        self.label = Some(name);
        self
    }
}

struct Owner {
    client: Client,
    other: Guard,
}

impl Owner {
    fn rename(mut self) -> Self {
        self.client = self.client.named(String::from("fresh"));
        self
    }
}

fn conditional(take: bool) {
    let mut pair = (Guard(1), Guard(10));
    if take {
        drop(pair.0);
    }
    pair.0 = Guard(100);
    assert!(DROPS.load(Ordering::SeqCst) == 1);
    drop(pair);
    assert!(DROPS.load(Ordering::SeqCst) == 111);
}

fn main() {
    let owner = Owner {
        client: Client {
            guard: Guard(1),
            label: None,
        },
        other: Guard(10),
    };
    let mut owner = owner.rename();
    assert!(DROPS.load(Ordering::SeqCst) == 0);
    assert!(owner.client.guard.0 == 1);
    assert!(owner.client.label.as_deref() == Some("fresh"));
    let old = owner.client;
    owner.client = old.named(String::from("again"));
    assert!(DROPS.load(Ordering::SeqCst) == 0);
    owner.client = Client {
        guard: Guard(100),
        label: None,
    };
    assert!(DROPS.load(Ordering::SeqCst) == 1);
    drop(owner);
    assert!(DROPS.load(Ordering::SeqCst) == 111);
    DROPS.store(0, Ordering::SeqCst);
    conditional(false);
    DROPS.store(0, Ordering::SeqCst);
    conditional(true);
}
