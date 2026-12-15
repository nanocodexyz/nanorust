// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c23_cold_front_btree"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c23_cold_front_btree"

use core::cell::Cell;
use core::fmt::{self, Write};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Num(i32);

impl fmt::Debug for Num {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

struct Track<'a> {
    id: u32,
    drops: &'a Cell<u32>,
    sum: &'a Cell<u32>,
}

impl<'a> Drop for Track<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
        self.sum.set(self.sum.get() + self.id);
    }
}

fn check_basic_and_splits() {
    let mut m: BTreeMap<u64, u64> = BTreeMap::new();
    assert!(m.is_empty());
    assert_eq!(m.len(), 0);
    assert_eq!(m.get(&1), None);
    assert_eq!(m.remove(&1), None);

    let mut x: u64 = 123456789;
    let mut keys: Vec<u64> = Vec::new();
    let mut i: u64 = 0;
    while i < 220 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let k = (x >> 16) % 10000;
        let existed = m.contains_key(&k);
        let old = m.insert(k, k * 3 + 7);
        if existed {
            assert_eq!(old, Some(k * 3 + 7));
        } else {
            assert_eq!(old, None);
            keys.push(k);
        }
        i += 1;
    }
    assert_eq!(m.len(), keys.len());
    assert!(!m.is_empty());

    let mut j = 0;
    while j < keys.len() {
        let k = keys[j];
        assert!(m.contains_key(&k));
        assert_eq!(m.get(&k), Some(&(k * 3 + 7)));
        assert_eq!(m[&k], k * 3 + 7);
        if let Some(v) = m.get_mut(&k) {
            *v = k * 5 + 1;
        } else {
            panic!("missing key");
        }
        assert_eq!(m[&k], k * 5 + 1);
        j += 1;
    }

    let cloned = m.clone();
    assert_eq!(m, cloned);
    assert_eq!(cloned.len(), m.len());

    let mut sorted = keys.clone();
    sorted.sort();

    let mut seen: Vec<u64> = Vec::new();
    let mut r = m.range(..);
    while let Some((&k, &v)) = r.next() {
        assert_eq!(v, k * 5 + 1);
        seen.push(k);
    }
    assert_eq!(seen, sorted);

    let mut rev_seen: Vec<u64> = Vec::new();
    let mut rb = m.range(..);
    while let Some((&k, &v)) = rb.next_back() {
        assert_eq!(v, k * 5 + 1);
        rev_seen.push(k);
    }
    rev_seen.reverse();
    assert_eq!(rev_seen, sorted);

    let lo = sorted[20];
    let hi = sorted[sorted.len() - 20];

    let mut s1: Vec<u64> = Vec::new();
    let mut r1 = m.range(lo..hi);
    while let Some((&k, _)) = r1.next() {
        s1.push(k);
    }
    assert_eq!(s1.as_slice(), &sorted[20..sorted.len() - 20]);

    let mut s2: Vec<u64> = Vec::new();
    let mut r2 = m.range(lo..=hi);
    while let Some((&k, _)) = r2.next_back() {
        s2.push(k);
    }
    s2.reverse();
    assert_eq!(s2.as_slice(), &sorted[20..=sorted.len() - 20]);

    let mut s3: Vec<u64> = Vec::new();
    let mut r3 = m.range(..=lo);
    while let Some((&k, _)) = r3.next() {
        s3.push(k);
    }
    assert_eq!(s3.as_slice(), &sorted[..=20]);

    let mut s4: Vec<u64> = Vec::new();
    let mut r4 = m.range(hi..);
    while let Some((&k, _)) = r4.next() {
        s4.push(k);
    }
    assert_eq!(s4.as_slice(), &sorted[sorted.len() - 20..]);

    let mid_k = sorted[sorted.len() / 2];
    let mut r5 = m.range(..=mid_k);
    assert_eq!(r5.next_back().map(|(&k, _)| k), Some(mid_k));

    let mut k_idx = 0;
    while k_idx < keys.len() {
        let k = keys[k_idx];
        assert_eq!(m.remove(&k), Some(k * 5 + 1));
        assert_eq!(m.get(&k), None);
        assert_eq!(m.remove(&k), None);
        k_idx += 1;
        assert_eq!(m.len(), keys.len() - k_idx);
        if k_idx % 25 == 0 {
            let mut rem_idx = k_idx;
            while rem_idx < keys.len() {
                let rk = keys[rem_idx];
                assert_eq!(m.get(&rk), Some(&(rk * 5 + 1)));
                rem_idx += 1;
            }
        }
    }
    assert!(m.is_empty());
    assert_eq!(m.len(), 0);
    assert_eq!(cloned.len(), keys.len());
    assert!(m != cloned);
}

fn check_ascending_and_descending_removes() {
    let mut m: BTreeMap<i32, i32> = BTreeMap::default();
    let mut i = 0;
    while i < 180 {
        assert_eq!(m.insert(i, i * 10), None);
        i += 1;
    }
    let mut i = 0;
    while i < 180 {
        assert_eq!(m.remove(&i), Some(i * 10));
        i += 1;
    }
    assert!(m.is_empty());

    let mut i = 179;
    while i >= 0 {
        assert_eq!(m.insert(i, -i), None);
        i -= 1;
    }
    let mut i = 179;
    while i >= 0 {
        assert_eq!(m.remove(&i), Some(-i));
        i -= 1;
    }
    assert!(m.is_empty());
}

fn check_string_keys_fmt_and_set() {
    let mut m: BTreeMap<String, Num> = BTreeMap::new();
    m.insert(String::from("charlie"), Num(3));
    m.insert(String::from("alpha"), Num(1));
    m.insert(String::from("bravo"), Num(2));
    assert_eq!(m.get("alpha"), Some(&Num(1)));
    assert_eq!(m.get("bravo"), Some(&Num(2)));
    assert_eq!(m.get("charlie"), Some(&Num(3)));
    assert_eq!(m.get("delta"), None);
    assert_eq!(m["bravo"], Num(2));
    let mut dbg = String::new();
    write!(&mut dbg, "{:?}", m).unwrap();
    assert_eq!(dbg, "{\"alpha\": 1, \"bravo\": 2, \"charlie\": 3}");

    let mut s: BTreeSet<i32> = BTreeSet::new();
    for i in (0..60).rev() {
        assert!(s.insert(i));
    }
    assert_eq!(s.len(), 60);
    assert!(!s.insert(42));
    assert!(s.contains(&0));
    assert!(s.contains(&59));
    assert!(!s.contains(&60));
    assert_eq!(s.first(), Some(&0));
    assert_eq!(s.last(), Some(&59));
    assert!(s.remove(&42));
    assert!(!s.contains(&42));
    assert!(!s.remove(&42));
    assert_eq!(s.len(), 59);
    let mut s2 = s.clone();
    assert_eq!(s, s2);
    s2.insert(999);
    assert_ne!(s, s2);
    let mut small: BTreeSet<Num> = BTreeSet::new();
    small.insert(Num(3));
    small.insert(Num(1));
    small.insert(Num(2));
    let mut sdbg = String::new();
    write!(&mut sdbg, "{:?}", small).unwrap();
    assert_eq!(sdbg, "{1, 2, 3}");
}

fn check_drop_accounting() {
    let drops = Cell::new(0u32);
    let sum = Cell::new(0u32);
    {
        let mut m: BTreeMap<u32, Track<'_>> = BTreeMap::new();
        let mut i = 1u32;
        while i <= 100 {
            let old = m.insert(i, Track { id: i, drops: &drops, sum: &sum });
            assert!(old.is_none());
            i += 1;
        }
        assert_eq!(drops.get(), 0);

        let replaced = m.insert(50, Track { id: 500, drops: &drops, sum: &sum });
        assert!(replaced.is_some());
        drop(replaced);
        assert_eq!(drops.get(), 1);
        assert_eq!(sum.get(), 50);

        let removed = m.remove(&25);
        assert!(removed.is_some());
        drop(removed);
        assert_eq!(drops.get(), 2);
        assert_eq!(sum.get(), 75);

        m.clear();
        assert_eq!(drops.get(), 101);
        assert_eq!(sum.get(), (100 * 101) / 2 + 500);

        let mut j = 1u32;
        while j <= 40 {
            m.insert(j, Track { id: j * 2, drops: &drops, sum: &sum });
            j += 1;
        }
    }
    assert_eq!(drops.get(), 141);
    assert_eq!(sum.get(), (100 * 101) / 2 + 500 + 2 * (40 * 41) / 2);
}

fn main() {
    check_basic_and_splits();
    check_ascending_and_descending_removes();
    check_string_keys_fmt_and_set();
    check_drop_accounting();
    println!("c23 btree ok");
}
