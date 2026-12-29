// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="btree_set_pop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/btree_set_pop"

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Key([u8; 32]);

fn main() {
    let mut queue: BTreeSet<(u64, Key)> = BTreeSet::new();
    assert!(queue.pop_last().is_none());
    for i in 0u8..96 {
        queue.insert((u64::from(i / 3), Key([i; 32])));
    }
    for i in 0u8..96 {
        let (rank, key) = queue.pop_last().unwrap();
        let expected = 95 - i;
        assert!(rank == u64::from(expected / 3) && key == Key([expected; 32]));
        assert!(queue.len() == expected as usize);
    }
    assert!(queue.pop_last().is_none());
    let mut words = BTreeSet::new();
    words.insert("a".to_string());
    words.insert("b".to_string());
    let last = words.pop_last().unwrap();
    let first = words.pop_first().unwrap();
    drop(words);
    assert!(first == "a" && last == "b");

    let mut map = BTreeMap::new();
    map.insert(7u32, "seven".to_string());
    let (key, value) = map.pop_last().unwrap();
    assert!(key == 7 && value == "seven" && map.pop_first().is_none());
}
