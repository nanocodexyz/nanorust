// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="btree_range_extend"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/btree_range_extend"

use std::collections::BTreeMap;
use std::ops::Bound::{self, Excluded, Included, Unbounded};

fn has_tracked_under(index: &BTreeMap<String, u32>, prefix: &str) -> bool {
    let bound = prefix.to_string();
    let prefix_slash = format!("{prefix}/");
    for key in index.range((Excluded(bound), Unbounded)).map(|(key, _)| key) {
        if key.as_str().starts_with(&prefix_slash) {
            return true;
        }
        if !key.as_str().starts_with(prefix) {
            break;
        }
    }
    false
}

fn span(map: &BTreeMap<u32, u32>, start: Bound<u32>, end: Bound<u32>) -> u32 {
    let mut sum = 0;
    for (key, value) in map.range((start, end)) {
        sum += *key + *value;
    }
    sum
}

fn main() {
    let mut index: BTreeMap<String, u32> = BTreeMap::new();
    assert!(!has_tracked_under(&index, "a"));
    index.extend(vec![("a".to_string(), 1), ("a-".to_string(), 2), ("a/b".to_string(), 3)]);
    assert!(has_tracked_under(&index, "a"));
    assert!(!has_tracked_under(&index, "a/b"));
    assert!(!has_tracked_under(&index, "z"));

    let mut map: BTreeMap<u32, u32> = BTreeMap::new();
    map.extend(Vec::<(u32, u32)>::new());
    assert!(map.is_empty());
    let mut pairs = Vec::new();
    for i in 0u32..32 {
        pairs.push((i, i));
    }
    map.extend(pairs);
    assert!(span(&map, Excluded(5), Included(12)) == 126);
    assert!(span(&map, Included(5), Excluded(12)) == 112);
    assert!(span(&map, Unbounded, Excluded(3)) == 6);
    assert!(span(&map, Excluded(30), Unbounded) == 62);
    assert!(span(&map, Included(5), Excluded(5)) == 0);
    assert!(span(&map, Included(5), Included(5)) == 10);
    map.extend(vec![(3, 4), (3, 5)]);
    assert!(map.len() == 32 && map.get(&3) == Some(&5));
    let mut rev = map.range((Excluded(5), Included(12))).map(|(k, _)| *k);
    assert!(rev.next_back() == Some(12));
    assert!(rev.next() == Some(6));
}
