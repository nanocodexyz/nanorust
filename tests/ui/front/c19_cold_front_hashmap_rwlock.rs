// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c19_cold_front_hashmap_rwlock"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c19_cold_front_hashmap_rwlock"

use core::cell::Cell;
use core::hash::{BuildHasherDefault, Hasher};
use std::collections::HashMap;
use std::sync::{Mutex, RwLock};

#[derive(Default)]
struct SimpleHasher {
    state: u64,
}

impl Hasher for SimpleHasher {
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.state;
        for &b in bytes {
            h = h.wrapping_mul(0x517cc1b727220a95).wrapping_add(b as u64 + 1);
        }
        self.state = h;
    }

    fn finish(&self) -> u64 {
        self.state ^ (self.state >> 32)
    }
}

struct DropCount<'a> {
    val: u64,
    drops: &'a Cell<u32>,
}

impl<'a> Drop for DropCount<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

fn make_key(n: u32) -> String {
    let mut s = String::from("k");
    let d2 = ((n / 10) % 10) as u8;
    let d1 = (n % 10) as u8;
    s.push((b'0' + d2) as char);
    s.push((b'0' + d1) as char);
    s
}

fn test_hashmap_u64() {
    let mut m: HashMap<u64, u64, BuildHasherDefault<SimpleHasher>> = HashMap::default();
    assert!(m.is_empty());
    assert_eq!(m.len(), 0);
    for i in 0u64..64 {
        assert!(m.insert(i * 3 + 1, i * 100 + 7).is_none());
    }
    assert_eq!(m.len(), 64);
    assert!(!m.is_empty());
    for i in 0u64..64 {
        let k = i * 3 + 1;
        assert!(m.contains_key(&k));
        assert_eq!(*m.get(&k).unwrap(), i * 100 + 7);
    }
    assert!(!m.contains_key(&2u64));
    assert!(m.get(&2u64).is_none());

    let prev = m.insert(10, 9999);
    assert!(matches!(prev, Some(307)));
    assert_eq!(m.len(), 64);
    assert_eq!(*m.get(&10u64).unwrap(), 9999);

    if let Some(v) = m.get_mut(&10u64) {
        *v += 1;
    }
    assert_eq!(*m.get(&10u64).unwrap(), 10000);

    for i in 0u64..32 {
        let k = i * 3 + 1;
        let removed = m.remove(&k);
        assert!(removed.is_some());
        assert!(!m.contains_key(&k));
    }
    assert_eq!(m.len(), 32);
    for i in 0u64..32 {
        let k = i * 3 + 1;
        assert!(m.insert(k, i + 500).is_none());
    }
    assert_eq!(m.len(), 64);
    for i in 0u64..32 {
        let k = i * 3 + 1;
        assert_eq!(*m.get(&k).unwrap(), i + 500);
    }
    m.clear();
    assert!(m.is_empty());
    assert_eq!(m.len(), 0);
    assert!(m.get(&1u64).is_none());
}

fn test_hashmap_string_borrow_and_drop() {
    let drops = Cell::new(0u32);
    {
        let mut m: HashMap<String, DropCount<'_>, BuildHasherDefault<SimpleHasher>> =
            HashMap::with_capacity_and_hasher(4, BuildHasherDefault::default());
        for i in 0u32..48 {
            let old = m.insert(make_key(i), DropCount { val: i as u64 * 11, drops: &drops });
            assert!(old.is_none());
        }
        assert_eq!(m.len(), 48);
        assert_eq!(drops.get(), 0);
        assert!(m.contains_key("k00"));
        assert!(m.contains_key("k47"));
        assert!(!m.contains_key("k99"));
        assert_eq!(m.get("k19").unwrap().val, 19 * 11);

        let replaced = m.insert(String::from("k19"), DropCount { val: 777, drops: &drops });
        assert_eq!(replaced.as_ref().unwrap().val, 19 * 11);
        drop(replaced);
        assert_eq!(drops.get(), 1);
        assert_eq!(m.len(), 48);
        assert_eq!(m.get("k19").unwrap().val, 777);

        let rem = m.remove("k05").unwrap();
        assert_eq!(rem.val, 55);
        drop(rem);
        assert_eq!(drops.get(), 2);
        assert_eq!(m.len(), 47);
        assert!(!m.contains_key("k05"));
    }
    assert_eq!(drops.get(), 49);
}

fn test_rwlock_and_mutex() {
    let rw = RwLock::new(10u64);
    {
        let r1 = rw.read().unwrap();
        let r2 = rw.read().unwrap();
        assert_eq!(*r1 + *r2, 20);
    }
    {
        let mut w = rw.write().unwrap();
        *w += 32;
    }
    {
        let r3 = rw.read().unwrap();
        assert_eq!(*r3, 42);
    }
    assert_eq!(rw.into_inner().unwrap(), 42);

    let rw_drops = Cell::new(0u32);
    {
        let rw2 = RwLock::new(DropCount { val: 9, drops: &rw_drops });
        assert_eq!(rw2.read().unwrap().val, 9);
        rw2.write().unwrap().val = 15;
        assert_eq!(rw2.read().unwrap().val, 15);
        assert_eq!(rw_drops.get(), 0);
    }
    assert_eq!(rw_drops.get(), 1);

    let mx = Mutex::new(100u64);
    {
        let mut g = mx.lock().unwrap();
        *g += 23;
    }
    assert_eq!(*mx.lock().unwrap(), 123);
    assert_eq!(mx.into_inner().unwrap(), 123);

    let mx_drops = Cell::new(0u32);
    {
        let mx2 = Mutex::new(DropCount { val: 3, drops: &mx_drops });
        mx2.lock().unwrap().val = 8;
        assert_eq!(mx2.lock().unwrap().val, 8);
        assert_eq!(mx_drops.get(), 0);
    }
    assert_eq!(mx_drops.get(), 1);
}

fn test_str_get_exact_size_and_partial_ord() {
    let s = "aé€😀";
    assert_eq!(s.len(), 10);
    assert_eq!(s.get(0..1).unwrap(), "a");
    assert_eq!(s.get(1..3).unwrap(), "é");
    assert_eq!(s.get(3..6).unwrap(), "€");
    assert_eq!(s.get(6..10).unwrap(), "😀");
    assert!(s.get(1..2).is_none());
    assert!(s.get(3..5).is_none());
    assert!(s.get(6..9).is_none());
    assert!(s.get(4..2).is_none());
    assert!(s.get(0..11).is_none());
    assert_eq!(s.get(3..).unwrap(), "€😀");
    assert!(s.get(2..).is_none());
    assert_eq!(s.get(..3).unwrap(), "aé");
    assert!(s.get(..2).is_none());
    assert_eq!(s.get(..).unwrap(), "aé€😀");
    assert_eq!(s.get(0..=0).unwrap(), "a");
    assert_eq!(s.get(1..=2).unwrap(), "é");
    assert!(s.get(1..=1).is_none());
    assert!(s.get(0..=10).is_none());

    let r = 3usize..11usize;
    assert_eq!(r.len(), 8);
    let arr = [10i32, 20, 30, 40];
    let sl_it = arr.iter();
    assert_eq!(sl_it.len(), 4);
    let arr_it = arr.into_iter();
    assert_eq!(arr_it.len(), 4);

    let a = "alpha";
    let b = "beta";
    let ap = "alph";
    assert!(a < b);
    assert!(a <= b);
    assert!(b > a);
    assert!(b >= a);
    assert!(ap < a);
    assert!(a <= a);
    assert!(a >= a);
    assert!(!(a < a));
    assert!(!(a > a));

    let sa = String::from("alpha");
    let sb = String::from("beta");
    assert!(sa < sb);
    assert!(sb > sa);
    assert!(sa <= sa);

    let nan = f64::NAN;
    let one = 1.0f64;
    let two = 2.0f64;
    assert!(one < two);
    assert!(one <= two);
    assert!(two > one);
    assert!(two >= one);
    assert!(!(nan < one));
    assert!(!(nan <= one));
    assert!(!(nan > one));
    assert!(!(nan >= one));
}

fn main() {
    test_hashmap_u64();
    test_hashmap_string_borrow_and_drop();
    test_rwlock_and_mutex();
    test_str_get_exact_size_and_partial_ord();
}
