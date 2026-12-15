// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c28_cold_front_lto_opt_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c28_cold_front_lto_opt_stdlib"

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{BuildHasher, Hash, Hasher};
use std::mem::discriminant;
use std::ops::{Deref, DerefMut};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Default)]
struct FxBuild;

#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = ((h << 5) | (h >> 59)) ^ (b as u64);
            h = h.wrapping_mul(0x517cc1b727220a95);
        }
        self.0 = h;
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

impl BuildHasher for FxBuild {
    type Hasher = FxHasher;

    fn build_hasher(&self) -> FxHasher {
        FxHasher(0)
    }
}

static DROPS: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Tracked(u32);

impl Drop for Tracked {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

trait Worker {
    fn id(&self) -> u32;
}

struct DynWorker {
    val: u32,
}

impl Worker for DynWorker {
    fn id(&self) -> u32 {
        self.val
    }
}

impl Drop for DynWorker {
    fn drop(&mut self) {
        DROPS.fetch_add(100, Ordering::Relaxed);
    }
}

enum OpKind {
    Add(u32),
    Sub(u32),
    Mul(u64, u64),
}

struct Wrap(Vec<u32>);

impl Deref for Wrap {
    type Target = [u32];

    fn deref(&self) -> &[u32] {
        &self.0
    }
}

impl DerefMut for Wrap {
    fn deref_mut(&mut self) -> &mut [u32] {
        &mut self.0
    }
}

fn assert_u32_slice(a: &[u32], b: &[u32]) {
    assert_eq!(a.len(), b.len());
    for i in 0..a.len() {
        assert_eq!(a[i], b[i]);
    }
}

fn test_btree_iter_extend_entry() {
    let mut m: BTreeMap<String, u32> = BTreeMap::new();
    for i in 0u32..32 {
        let mut k = String::from("k");
        k.push((b'0' + (i / 10) as u8) as char);
        k.push((b'0' + (i % 10) as u8) as char);
        m.insert(k, i * 10);
    }
    let vals: Vec<u32> = m.values().copied().collect();
    assert_eq!(vals.len(), 32);
    assert_eq!(vals[0], 0);
    assert_eq!(vals[31], 310);

    for v in m.values_mut() {
        *v += 1;
    }
    assert!(matches!(m.get("k00").copied(), Some(1)));
    assert!(matches!(m.get("k31").copied(), Some(311)));

    let keys: Vec<&str> = m.keys().map(|s| s.as_str()).collect();
    assert_eq!(keys.len(), 32);
    assert!(keys[0] == "k00");
    assert!(keys[31] == "k31");

    let mut m2: BTreeMap<String, u32> = BTreeMap::new();
    m2.extend(m.iter().map(|(k, v)| (k.clone(), *v + 5)));
    assert_eq!(m2.len(), 32);
    assert!(matches!(m2.get("k10").copied(), Some(106)));

    let mut set: BTreeSet<&str> = BTreeSet::new();
    set.insert("beta");
    set.insert("alpha");
    set.insert("gamma");
    let mut seen_ref: Vec<&str> = Vec::new();
    for s in &set {
        seen_ref.push(*s);
    }
    assert_eq!(seen_ref.len(), 3);
    assert!(seen_ref[0] == "alpha");
    assert!(seen_ref[1] == "beta");
    assert!(seen_ref[2] == "gamma");
    let seen_iter: Vec<&str> = set.iter().copied().collect();
    assert_eq!(seen_iter.len(), 3);
    assert!(seen_iter[0] == "alpha");
    assert!(seen_iter[2] == "gamma");

    DROPS.store(0, Ordering::Relaxed);
    {
        let mut owned: BTreeMap<u32, Tracked> = BTreeMap::new();
        for i in 0u32..40 {
            owned.insert(i, Tracked(i));
        }
        let mut it = owned.into_iter();
        let p0 = it.next().unwrap();
        assert_eq!(p0.0, 0);
        assert_eq!(p0.1.0, 0);
        let p1 = it.next().unwrap();
        assert_eq!(p1.0, 1);
        assert_eq!(p1.1.0, 1);
        let b0 = it.next_back().unwrap();
        assert_eq!(b0.0, 39);
        assert_eq!(b0.1.0, 39);
        let b1 = it.next_back().unwrap();
        assert_eq!(b1.0, 38);
        assert_eq!(b1.1.0, 38);
        drop(it);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 40);

    let mut full: BTreeMap<u64, u32> = BTreeMap::new();
    for i in 0u64..35 {
        full.insert(i * 3, i as u32);
    }
    let drained: Vec<(u64, u32)> = full.into_iter().collect();
    assert_eq!(drained.len(), 35);
    assert_eq!(drained[0].0, 0);
    assert_eq!(drained[0].1, 0);
    assert_eq!(drained[34].0, 102);
    assert_eq!(drained[34].1, 34);

    let mut em: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for i in 0u64..30 {
        em.entry(i).or_default().push(i as usize);
        em.entry(i).or_default().push(i as usize + 100);
    }
    assert_eq!(em.len(), 30);
    let e0 = em.get(&0).unwrap();
    assert_eq!(e0.len(), 2);
    assert_eq!(e0[0], 0);
    assert_eq!(e0[1], 100);
    let e29 = em.get(&29).unwrap();
    assert_eq!(e29.len(), 2);
    assert_eq!(e29[0], 29);
    assert_eq!(e29[1], 129);

    let mut em2: BTreeMap<u32, u32> = BTreeMap::new();
    let v1 = em2.entry(7).or_insert(10);
    *v1 += 5;
    let v2 = em2.entry(7).or_insert(99);
    assert_eq!(*v2, 15);
    em2.entry(7).and_modify(|x| *x += 2).or_insert(0);
    assert!(matches!(em2.get(&7).copied(), Some(17)));
    em2.entry(8).and_modify(|x| *x += 2).or_insert_with(|| 42);
    assert!(matches!(em2.get(&8).copied(), Some(42)));
    em2.entry(9).or_insert_with_key(|k| *k * 3);
    assert!(matches!(em2.get(&9).copied(), Some(27)));
}

fn test_cow_hashmap_hashing_and_box() {
    let mut hm: HashMap<Cow<'_, str>, u32, FxBuild> = HashMap::with_hasher(FxBuild);
    assert!(hm.insert(Cow::Borrowed("alpha"), 1).is_none());
    assert!(hm.insert(Cow::Owned(String::from("beta")), 2).is_none());
    assert!(matches!(hm.insert(Cow::Owned(String::from("alpha")), 11), Some(1)));
    assert!(hm.contains_key("alpha"));
    assert!(hm.contains_key("beta"));
    assert!(!hm.contains_key("gamma"));
    assert!(matches!(hm.get("alpha").copied(), Some(11)));
    assert!(matches!(hm.get("beta").copied(), Some(2)));

    let bh = FxBuild;
    let h_arr = bh.hash_one([10u32, 20u32, 30u32]);
    let h_slice = bh.hash_one(&[10u32, 20u32, 30u32][..]);
    assert_eq!(h_arr, h_slice);

    let h_cow_b = bh.hash_one(Cow::Borrowed("hello"));
    let owned_cow: Cow<'_, str> = Cow::Owned(String::from("hello"));
    let h_cow_o: u64 = bh.hash_one(owned_cow);
    let h_str = bh.hash_one("hello");
    assert_eq!(h_cow_b, h_str);
    assert_eq!(h_cow_o, h_str);

    let d1 = discriminant(&OpKind::Add(1));
    let d2 = discriminant(&OpKind::Add(99));
    let d3 = discriminant(&OpKind::Sub(1));
    let d4 = discriminant(&OpKind::Mul(1, 2));
    assert_eq!(bh.hash_one(d1), bh.hash_one(d2));
    assert_ne!(bh.hash_one(d1), bh.hash_one(d3));
    assert_ne!(bh.hash_one(d3), bh.hash_one(d4));

    let b = Box::new(123u64);
    let r: &u64 = b.as_ref();
    assert_eq!(*r, 123);

    DROPS.store(0, Ordering::Relaxed);
    {
        let dyn_b: Box<dyn Worker> = Box::new(DynWorker { val: 77 });
        assert_eq!(dyn_b.id(), 77);
        let opt_b: Option<Box<dyn Worker>> = Some(Box::new(DynWorker { val: 88 }));
        assert!(matches!(opt_b.as_ref().map(|w| w.id()), Some(88)));
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 200);
}

fn test_ranges_windows_chunks_exact() {
    let rf: Vec<u32> = (10u32..).take(5).collect();
    assert_u32_slice(&rf, &[10, 11, 12, 13, 14]);

    let ri: Vec<u128> = (u128::MAX - 2..=u128::MAX).collect();
    assert_eq!(ri.len(), 3);
    assert_eq!(ri[0], u128::MAX - 2);
    assert_eq!(ri[2], u128::MAX);

    let r128: Vec<u128> = (100u128..104u128).collect();
    assert_eq!(r128.len(), 4);
    assert_eq!(r128[0], 100);
    assert_eq!(r128[3], 103);

    let data = [1u32, 2, 3, 4, 5];
    let wins: Vec<&[u32]> = data.windows(3).collect();
    assert_eq!(wins.len(), 3);
    assert_u32_slice(wins[0], &[1, 2, 3]);
    assert_u32_slice(wins[1], &[2, 3, 4]);
    assert_u32_slice(wins[2], &[3, 4, 5]);
    let mut wb = data.windows(2);
    assert_u32_slice(wb.next_back().unwrap(), &[4, 5]);
    assert_u32_slice(wb.next().unwrap(), &[1, 2]);

    let mut bytes = [1u8, 2, 3, 4, 5, 6, 7];
    let mut cem = bytes.chunks_exact_mut(3);
    while let Some(chunk) = cem.next() {
        for b in chunk.iter_mut() {
            *b *= 10;
        }
    }
    let rem = cem.into_remainder();
    assert_eq!(rem.len(), 1);
    assert_eq!(rem[0], 7);
    rem[0] = 99;
    assert_eq!(bytes[0], 10);
    assert_eq!(bytes[5], 60);
    assert_eq!(bytes[6], 99);
}

fn test_vec_methods_and_splice() {
    let mut vv: Vec<Vec<u32>> = Vec::new();
    vv.resize_with(4, Vec::new);
    assert_eq!(vv.len(), 4);
    vv[2].push(42);
    assert_u32_slice(&vv[2], &[42]);

    let mut seq: Vec<u32> = Vec::new();
    let mut next_val = 10u32;
    seq.resize_with(5, || {
        let out = next_val;
        next_val += 3;
        out
    });
    assert_u32_slice(&seq, &[10, 13, 16, 19, 22]);

    DROPS.store(0, Ordering::Relaxed);
    {
        let mut tv = vec![Tracked(1), Tracked(2), Tracked(3), Tracked(4)];
        tv.resize_with(2, || Tracked(99));
        assert_eq!(DROPS.load(Ordering::Relaxed), 2);
        assert_eq!(tv.len(), 2);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 4);

    let mut sp = vec![10u32, 20, 30, 40, 50];
    let tail = sp.split_off(2);
    assert_u32_slice(&sp, &[10, 20]);
    assert_u32_slice(&tail, &[30, 40, 50]);
    let empty = sp.split_off(2);
    assert!(empty.is_empty());

    DROPS.store(0, Ordering::Relaxed);
    {
        let mut dv = vec![
            (1u32, Tracked(10)),
            (1u32, Tracked(20)),
            (2u32, Tracked(30)),
            (2u32, Tracked(40)),
            (2u32, Tracked(50)),
            (3u32, Tracked(60)),
        ];
        dv.dedup_by(|cur, prev| {
            if cur.0 == prev.0 {
                prev.1.0 += cur.1.0;
                true
            } else {
                false
            }
        });
        assert_eq!(DROPS.load(Ordering::Relaxed), 3);
        assert_eq!(dv.len(), 3);
        assert_eq!(dv[0].1.0, 30);
        assert_eq!(dv[1].1.0, 120);
        assert_eq!(dv[2].1.0, 60);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 6);

    let mut dk: Vec<(u32, u32)> = vec![(1, 10), (1, 20), (2, 30), (2, 40), (3, 50)];
    dk.dedup_by_key(|item| item.0);
    assert_eq!(dk.len(), 3);
    assert_eq!(dk[0].1, 10);
    assert_eq!(dk[1].1, 30);
    assert_eq!(dk[2].1, 50);

    let mut s1 = vec![1u32, 2, 3, 4, 5];
    let rep1: Vec<u32> = vec![99];
    let removed1: Vec<u32> = s1.splice(1usize..4usize, rep1).collect();
    assert_u32_slice(&removed1, &[2, 3, 4]);
    assert_u32_slice(&s1, &[1, 99, 5]);

    let mut s2 = vec![1u32, 2, 3, 4];
    let rep2: Vec<u32> = vec![20, 30];
    s2.splice(1usize..3usize, rep2);
    assert_u32_slice(&s2, &[1, 20, 30, 4]);

    let mut s3 = vec![1u32, 2, 3, 4];
    let rep3: Vec<u32> = vec![10, 11, 12, 13, 14, 15];
    let removed3: Vec<u32> = s3.splice(1usize..2usize, rep3).collect();
    assert_u32_slice(&removed3, &[2]);
    assert_u32_slice(&s3, &[1, 10, 11, 12, 13, 14, 15, 3, 4]);

    let mut s4 = vec![1u32, 2, 3];
    let rep4: Vec<u32> = vec![30, 40, 50];
    s4.splice(2usize..3usize, rep4);
    assert_u32_slice(&s4, &[1, 2, 30, 40, 50]);

    DROPS.store(0, Ordering::Relaxed);
    {
        let mut s5 = vec![Tracked(1), Tracked(2), Tracked(3), Tracked(4)];
        {
            let rep5 = vec![Tracked(20), Tracked(21), Tracked(22)];
            let mut it = s5.splice(1usize..3usize, rep5);
            let first = it.next().unwrap();
            assert_eq!(first.0, 2);
            drop(first);
        }
        assert_eq!(DROPS.load(Ordering::Relaxed), 2);
        assert_eq!(s5.len(), 5);
        assert_eq!(s5[0].0, 1);
        assert_eq!(s5[1].0, 20);
        assert_eq!(s5[3].0, 22);
        assert_eq!(s5[4].0, 4);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 7);
}

fn test_option_result_oncelock_str_iter() {
    let mut ow: Option<Wrap> = Some(Wrap(vec![3, 4, 5]));
    assert_u32_slice(ow.as_deref().unwrap(), &[3, 4, 5]);
    if let Some(sl) = ow.as_deref_mut() {
        sl[1] = 40;
    }
    assert_u32_slice(ow.as_deref().unwrap(), &[3, 40, 5]);
    let none_w: Option<Wrap> = None;
    assert!(none_w.as_deref().is_none());

    DROPS.store(0, Ordering::Relaxed);
    let ok_r: Result<Vec<u32>, Tracked> = Ok(vec![7, 8]);
    assert_u32_slice(&ok_r.unwrap_or_default(), &[7, 8]);
    let err_r: Result<Vec<u32>, Tracked> = Err(Tracked(1));
    assert!(err_r.unwrap_or_default().is_empty());
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);

    let cell: OnceLock<(u32, u32)> = OnceLock::new();
    assert!(cell.set((11, 22)).is_ok());
    let dup = cell.set((33, 44));
    assert!(dup.is_err());
    let got = cell.into_inner().unwrap();
    assert_eq!(got.0, 11);
    assert_eq!(got.1, 22);
    let empty_cell: OnceLock<u32> = OnceLock::new();
    assert!(empty_cell.into_inner().is_none());

    let path = "a::b::c::d";
    assert!(matches!(path.find("::"), Some(1)));
    assert!(matches!(path.rfind("::"), Some(7)));
    assert!(matches!(path.rfind('c'), Some(6)));
    assert_eq!(path.rfind("").unwrap(), path.len());
    assert!(path.rfind("zz").is_none());
    let (l1, r1) = path.rsplit_once("::").unwrap();
    assert!(l1 == "a::b::c");
    assert!(r1 == "d");
    let (l2, r2) = path.rsplit_once(':').unwrap();
    assert!(l2 == "a::b::c:");
    assert!(r2 == "d");
    assert!("foo-bar-foo".replace("foo", "baz").as_str() == "baz-bar-baz");
    assert!("a,b,c".replace(',', ";").as_str() == "a;b;c");

    let nums = [2u32, 4, 6, 8];
    assert!(nums.iter().all(|&x| x % 2 == 0));
    assert!(!nums.iter().all(|&x| x < 6));
    assert!(nums.iter().any(|&x| x == 6));
    assert!(!nums.iter().any(|&x| x == 5));
    assert!(matches!(nums.iter().nth(2).copied(), Some(6)));
    assert!(nums.iter().nth(9).is_none());
}

fn main() {
    test_btree_iter_extend_entry();
    test_cow_hashmap_hashing_and_box();
    test_ranges_windows_chunks_exact();
    test_vec_methods_and_splice();
    test_option_result_oncelock_str_iter();
    println!("c28-lto-opt-stdlib-ok");
}
