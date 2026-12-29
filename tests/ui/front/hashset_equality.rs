// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hashset_equality"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashset_equality"

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

#[derive(Default)]
struct Collide;

impl Hasher for Collide {
    fn write(&mut self, _: &[u8]) {}
    fn finish(&self) -> u64 {
        0
    }
}

#[derive(Default)]
struct Builder;

impl BuildHasher for Builder {
    type Hasher = Collide;
    fn build_hasher(&self) -> Collide {
        Collide
    }
}

#[derive(Default, PartialEq, Eq)]
struct Keys {
    files: HashSet<u64, Builder>,
    directories: HashSet<u64, Builder>,
}

fn main() {
    let mut a = Keys::default();
    let mut b = Keys::default();
    assert!(a == b);
    a.files.insert(1);
    assert!(a != b);
    a.files.insert(2);
    b.files.insert(2);
    b.files.insert(1);
    b.files.insert(1);
    assert!(a == b);
    assert!(!(b != a));
    b.files.remove(&1);
    b.files.insert(3);
    assert!(a != b);
    assert!(!(b == a));
    b.files.remove(&3);
    b.files.insert(1);
    assert!(a == b);
    b.directories.insert(9);
    assert!(a != b);

    let mut x = HashSet::<u32>::new();
    let mut y = HashSet::<u32>::new();
    for i in 0..32u32 {
        x.insert(i);
        y.insert(31 - i);
    }
    assert!(x == y);
    y.remove(&17);
    y.insert(45);
    assert!(x != y);
    assert!(!(x == y));
    let mut left = HashMap::<u32, u32>::new();
    let mut right = HashMap::<u32, u32>::new();
    left.insert(1, 2);
    right.insert(1, 3);
    assert!(left != right);
}
