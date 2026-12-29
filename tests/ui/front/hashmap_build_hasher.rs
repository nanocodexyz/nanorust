// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/keys/src"
// RUN: printf '[package]\nname="hashmap_build_hasher"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nkeys={path="keys"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="keys"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/keys/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/keys/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashmap_build_hasher"

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

static WRITES: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);

pub fn drops() -> usize {
    DROPS.load(Ordering::Relaxed)
}

pub fn writes() -> usize {
    WRITES.load(Ordering::Relaxed)
}

pub struct Seed(pub u64);
pub struct State(u64);

impl BuildHasher for Seed {
    type Hasher = State;

    fn build_hasher(&self) -> State {
        State(self.0)
    }
}

impl Drop for State {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

impl Hasher for State {
    fn write(&mut self, _: &[u8]) {
        panic!("expected write_u64");
    }

    fn write_u64(&mut self, key: u64) {
        WRITES.fetch_add(1, Ordering::Relaxed);
        self.0 ^= key % 3;
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Default)]
struct Private;

impl BuildHasher for Private {
    type Hasher = State;

    fn build_hasher(&self) -> State {
        State(23)
    }
}

#[derive(Default)]
pub struct Index {
    values: HashMap<u64, u64, Private>,
}

impl Index {
    pub fn insert(&mut self, key: u64, value: u64) {
        self.values.insert(key, value);
    }

    pub fn after(&self, position: u64, keys: impl IntoIterator<Item = u64>) -> bool {
        let newer = |map: &HashMap<u64, u64, Private>, k: u64| map.get(&k).is_some_and(|v| *v > position);
        keys.into_iter().any(|key| newer(&self.values, key))
    }
}

// client
use keys::Seed;
use std::collections::HashMap;
use std::hash::BuildHasher;

fn main() {
    assert!(Seed(64).hash_one(5u64) == 66);
    let mut map = HashMap::<u64, u64, Seed>::with_hasher(Seed(13));
    for i in 0..48u64 {
        map.insert(i, i + 1);
    }
    let before = keys::writes();
    let lookup = |m: &HashMap<u64, u64, Seed>, i: u64| m.get(&i).copied();
    for i in 0..48u64 {
        assert!(lookup(&map, i) == Some(i + 1));
    }
    assert!(keys::writes() >= before + 48);
    assert!(map.remove(&10) == Some(11));
    assert!(!map.contains_key(&10));
    *map.entry(10).or_insert(21) += 1;
    assert!(lookup(&map, 10) == Some(22));
    let mut index = keys::Index::default();
    index.insert(3, 5);
    index.insert(6, 8);
    assert!(index.after(5, [3, 6]));
    assert!(!index.after(8, [3, 6]));
    assert!(keys::drops() == keys::writes());
}
