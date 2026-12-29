// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hashmap_capacity"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashmap_capacity"

use std::collections::{HashMap, HashSet};

fn main() {
    let mut map = HashMap::<u32, u64>::new();
    assert!(map.capacity() == 0);
    map.reserve(10);
    let reserved = map.capacity();
    assert!(reserved >= 10);
    for i in 0..10u32 {
        map.insert(i, i as u64);
        assert!(map.capacity() == reserved);
    }
    map.insert(1, 99);
    assert!(map.capacity() == reserved);
    map.clear();
    assert!(map.capacity() == reserved);
    let other = HashMap::<u32, u64>::with_capacity(3);
    assert!(other.capacity() >= 3);

    let mut set = HashSet::<u32>::new();
    assert!(set.capacity() == 0);
    set.reserve(8);
    let reserved = set.capacity();
    assert!(reserved >= 8);
    set.insert(3);
    assert!(set.capacity() == reserved);
}
