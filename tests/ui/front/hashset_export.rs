// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/keys/src"
// RUN: printf '[package]\nname="hashset_export"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nkeys={path="keys"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="keys"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/keys/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/keys/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashset_export"

use std::hash::Hasher;
use std::sync::atomic::{AtomicUsize, Ordering};

static WRITES: AtomicUsize = AtomicUsize::new(0);

pub fn writes() -> usize {
    WRITES.load(Ordering::Relaxed)
}

#[derive(Hash, PartialEq, Eq)]
pub struct Key(pub u32);

#[derive(Default)]
pub struct Collide(u64);

impl Hasher for Collide {
    fn write(&mut self, _: &[u8]) {
        panic!("expected write_u32");
    }
    fn write_u32(&mut self, value: u32) {
        WRITES.fetch_add(1, Ordering::Relaxed);
        self.0 = u64::from(value % 3);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

// client
use keys::{Collide, Key};
use std::collections::HashSet;
use std::hash::BuildHasherDefault;

fn main() {
    let mut keys: HashSet<Key, BuildHasherDefault<Collide>> = HashSet::default();
    for i in 0..48u32 {
        assert!(keys.insert(Key(i)));
        assert!(!keys.insert(Key(i)));
    }
    assert!(keys.len() == 48);
    for i in 0..48u32 {
        assert!(keys.contains(&Key(i)));
    }
    assert!(!keys.contains(&Key(48)));
    assert!(keys::writes() >= 145);
}
