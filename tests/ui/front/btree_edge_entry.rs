// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="btree_edge_entry"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/btree_edge_entry"

use std::collections::BTreeMap;
use std::sync::Arc;

fn main() {
    let mut map: BTreeMap<(u64, u64), Arc<u64>> = BTreeMap::new();
    assert!(map.first_entry().is_none());
    for i in 0u64..160 {
        map.insert((i / 4, i), Arc::new(i + 100));
    }
    {
        let first = map.first_entry().unwrap();
        assert!(first.key().1 == 0);
        assert!(**first.get() == 100);
    }
    assert!(map.len() == 160);
    let last = map.last_entry().unwrap();
    assert!(last.key().1 == 159);
    assert!(*last.remove() == 259);
    let mut n = 0u64;
    while let Some(entry) = map.first_entry() {
        assert!(entry.key().1 == n);
        assert!(*entry.remove() == n + 100);
        n += 1;
    }
    assert!(n == 159);
    assert!(map.is_empty());
    assert!(map.last_entry().is_none());

    let mut words = BTreeMap::new();
    for i in 0u32..40 {
        words.insert(i, i + 1);
    }
    for i in 0u32..40 {
        let k = (i * 13 + 5) % 40;
        match words.entry(k) {
            std::collections::btree_map::Entry::Occupied(entry) => assert!(entry.remove() == k + 1),
            std::collections::btree_map::Entry::Vacant(_) => panic!("missing key"),
        }
    }
    assert!(words.is_empty());

    let mut owned = BTreeMap::new();
    owned.insert(String::from("a"), String::from("only"));
    let value = owned.first_entry().unwrap().remove();
    drop(owned);
    assert!(value == "only");
}
