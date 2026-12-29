// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="btree_set_intersection"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/btree_set_intersection"

use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Key([u8; 32]);

fn common(left: &BTreeSet<Key>, right: &BTreeSet<Key>) -> Vec<(u64, Key)> {
    left.intersection(right).map(|key| (u64::from(key.0[0]), *key)).collect()
}

fn main() {
    let mut left = BTreeSet::new();
    let mut right = BTreeSet::new();
    assert!(common(&left, &right).is_empty());
    for i in 0u8..96 {
        if i % 2 == 0 {
            left.insert(Key([i; 32]));
        }
        if i % 3 == 0 {
            right.insert(Key([i; 32]));
        }
    }
    let a = common(&left, &right);
    let b = common(&right, &left);
    assert!(a.len() == 16 && a == b);
    for i in 0usize..16 {
        let (value, key) = a[i];
        assert!(value == (i * 6) as u64 && key == Key([(i * 6) as u8; 32]));
    }
    let mut iter = left.intersection(&right);
    let first = iter.next().unwrap();
    assert!(iter.next() == Some(&Key([6; 32])));
    assert!(*first == Key([0; 32]));
    let mut disjoint = BTreeSet::new();
    disjoint.insert(Key([1; 32]));
    let mut empty = disjoint.intersection(&right);
    assert!(empty.next().is_none() && empty.next().is_none());
    assert!(common(&left, &left).len() == 48);
}
