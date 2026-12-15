// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c27_cold_front_backend_ir_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: env C27_TEST_ENV=1 "%t.dir/crate/target/debug/c27_cold_front_backend_ir_stdlib"

use std::borrow::Cow;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

#[derive(Default)]
struct FnvHasher(u64);

impl Hasher for FnvHasher {
    fn write(&mut self, bytes: &[u8]) {
        let mut h = if self.0 == 0 { 0xcbf29ce484222325 } else { self.0 };
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        self.0 = h;
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

fn hash_of<T: Hash>(v: &T) -> u64 {
    let mut h = FnvHasher::default();
    v.hash(&mut h);
    h.finish()
}

fn test_scoped_threads_and_builder() {
    let acc = AtomicUsize::new(0);
    let sum = std::thread::scope(|s| {
        let h1 = s.spawn(|| {
            acc.fetch_add(10, Ordering::Relaxed);
            20usize
        });
        let h2 = s.spawn(|| {
            acc.fetch_add(15, Ordering::Relaxed);
            22usize
        });
        s.spawn(|| {
            acc.fetch_add(17, Ordering::Relaxed);
        });
        h1.join().unwrap() + h2.join().unwrap()
    });
    assert_eq!(sum, 42);
    assert_eq!(acc.load(Ordering::Acquire), 42);

    let builder_res = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| 123u64 * 2)
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(builder_res, 246);
}

fn test_sync_primitives() {
    let cell: OnceLock<u64> = OnceLock::new();
    let calls = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                let v = *cell.get_or_init(|| {
                    calls.fetch_add(1, Ordering::Relaxed);
                    999
                });
                assert_eq!(v, 999);
            });
        }
    });
    assert_eq!(calls.load(Ordering::Acquire), 1);

    let lock = Mutex::new(10u32);
    {
        let g = lock.try_lock().unwrap();
        assert_eq!(*g, 10);
        assert!(lock.try_lock().is_err());
    }
    assert_eq!(*lock.try_lock().unwrap(), 10);

    let pair = (Mutex::new(false), Condvar::new());
    std::thread::scope(|s| {
        s.spawn(|| {
            let mut ready = pair.0.lock().unwrap();
            *ready = true;
            pair.1.notify_one();
        });
        let mut ready = pair.0.lock().unwrap();
        while !*ready {
            ready = pair.1.wait(ready).unwrap();
        }
        assert!(*ready);
    });

    let poisoned = Mutex::new(77u32);
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut g = poisoned.lock().unwrap();
        *g = 88;
        panic!("poison mutex");
    }));
    let err = poisoned.lock().unwrap_err();
    let recovered = err.into_inner();
    assert_eq!(*recovered, 88);
}

fn test_maps_sets_and_hashing() {
    let mut bmap: BTreeMap<&str, u32> = BTreeMap::new();
    assert!(bmap.insert("beta", 2).is_none());
    assert!(bmap.insert("alpha", 1).is_none());
    assert!(bmap.insert("gamma", 3).is_none());
    assert_eq!(bmap.get("beta").copied().unwrap(), 2);
    assert!(bmap.get("missing").is_none());

    let mut keys = Vec::new();
    let mut vals = Vec::new();
    for (&k, &v) in &bmap {
        keys.push(k);
        vals.push(v);
    }
    assert_eq!(keys.len(), 3);
    assert!(keys[0] == "alpha");
    assert!(keys[1] == "beta");
    assert!(keys[2] == "gamma");
    assert_eq!(vals.len(), 3);
    assert_eq!(vals[0], 1);
    assert_eq!(vals[1], 2);
    assert_eq!(vals[2], 3);

    let mut smap: BTreeMap<String, u32> = BTreeMap::new();
    smap.insert(String::from("b"), 20);
    smap.insert(String::from("a"), 10);
    let mut s_sum = 0u32;
    for (_, &v) in &smap {
        s_sum += v;
    }
    assert_eq!(s_sum, 30);

    let mut hset: HashSet<&str, BuildHasherDefault<FnvHasher>> =
        HashSet::with_capacity_and_hasher(4, BuildHasherDefault::default());
    assert!(hset.is_empty());
    assert!(hset.insert("one"));
    assert!(hset.insert("two"));
    assert!(!hset.insert("one"));
    assert!(hset.contains("one"));
    assert!(hset.contains("two"));
    assert!(!hset.contains("three"));
    assert_eq!(hset.len(), 2);

    let mut hmap: HashMap<&str, usize, BuildHasherDefault<FnvHasher>> =
        HashMap::with_capacity_and_hasher(4, BuildHasherDefault::default());
    hmap.insert("k1", 11);
    *hmap.entry("k2").or_insert(22) += 1;
    assert_eq!(hmap.get("k1").copied().unwrap(), 11);
    assert_eq!(hmap.get("k2").copied().unwrap(), 23);

    let v1 = vec![1u32, 2, 3];
    let v2 = vec![1u32, 2, 3];
    let v3 = vec![1u32, 2, 4];
    assert_eq!(hash_of(&v1), hash_of(&v2));
    assert_ne!(hash_of(&v1), hash_of(&v3));

    let o1: Option<u32> = None;
    let o2: Option<u32> = Some(0);
    let o3: Option<u32> = Some(0);
    assert_ne!(hash_of(&o1), hash_of(&o2));
    assert_eq!(hash_of(&o2), hash_of(&o3));
}

fn test_iterators_slices_and_ptrs() {
    let mut dst = vec![0u32, 0, 0];
    let src = vec![10u32, 20, 30, 40];
    for (d, s) in dst.iter_mut().zip(src) {
        *d = s + 1;
    }
    assert!(dst.as_slice() == &[11u32, 21, 31][..]);

    let a_names = vec![String::from("f0"), String::from("f1")];
    let a_ids = vec![100u32, 101];
    let b_names = vec![String::from("d0")];
    let b_ids = vec![200u32];
    let first = a_names.iter().map(|s| s.as_str()).zip(a_ids.iter());
    let second = b_names.iter().map(|s| s.as_str()).zip(b_ids.iter());
    let mut pairs: Vec<(&str, u32)> = Vec::new();
    for (n, &id) in first.chain(second) {
        pairs.push((n, id));
    }
    assert_eq!(pairs.len(), 3);
    assert!(pairs[0].0 == "f0");
    assert_eq!(pairs[0].1, 100);
    assert!(pairs[1].0 == "f1");
    assert_eq!(pairs[1].1, 101);
    assert!(pairs[2].0 == "d0");
    assert_eq!(pairs[2].1, 200);

    let parts: Vec<(usize, Vec<u32>)> = vec![(0, vec![1, 2]), (1, vec![3]), (2, vec![4, 5])];
    let flat: Vec<u32> = parts.into_iter().flat_map(|(_, xs)| xs).collect();
    assert!(flat.as_slice() == &[1u32, 2, 3, 4, 5][..]);

    let mut data = vec![1u32, 2, 3, 4, 5];
    for (ci, chunk) in data.chunks_mut(2).enumerate() {
        for x in chunk.iter_mut() {
            *x += (ci as u32) * 10;
        }
    }
    assert!(data.as_slice() == &[1u32, 2, 13, 14, 25][..]);

    let slabs: Vec<Vec<u8>> = vec![vec![1, 2], vec![], vec![3, 4, 5]];
    let total: usize = slabs.iter().map(Vec::len).sum();
    assert_eq!(total, 5);

    let mut bytes = [10u8, 20, 30, 40, 50];
    let base = bytes.as_mut_ptr();
    let mid = unsafe { base.add(3) };
    let diff = unsafe { mid.offset_from(base) };
    assert_eq!(diff, 3);
    assert_eq!(unsafe { base.offset_from(mid) }, -3);
}

fn test_strings_cow_cells_option_env() {
    let s = "aé中😀z";
    let chars: Vec<char> = s.chars().collect();
    assert!(chars.as_slice() == &['a', 'é', '中', '😀', 'z'][..]);

    assert!(&s[1..3] == "é");
    assert!(&s[3..] == "中😀z");
    assert!(&s[..1] == "a");

    let sp1 = "key=val=2".split_once('=').unwrap();
    assert!(sp1.0 == "key" && sp1.1 == "val=2");
    assert!("nope".split_once('=').is_none());
    let sp2 = "abécd".split_once('é').unwrap();
    assert!(sp2.0 == "ab" && sp2.1 == "cd");

    assert_eq!("42".parse::<u32>().unwrap(), 42);
    assert_eq!("340282366920938463463374607431768211455".parse::<u128>().unwrap(), u128::MAX);
    assert_eq!("-170141183460469231731687303715884105728".parse::<i128>().unwrap(), i128::MIN);
    assert!("".parse::<u32>().is_err());
    assert!("12x".parse::<u32>().is_err());
    assert!("4294967296".parse::<u32>().is_err());

    let c_bor: Cow<'_, str> = Cow::Borrowed("hello");
    let c_own: Cow<'_, str> = Cow::Owned(String::from("world"));
    assert!(c_bor.to_string().as_str() == "hello");
    assert!(c_own.to_string().as_str() == "world");

    let rc = RefCell::new(5u32);
    {
        let mut b1 = rc.try_borrow_mut().unwrap();
        *b1 = 9;
        assert!(rc.try_borrow_mut().is_err());
    }
    assert_eq!(rc.into_inner(), 9);
    assert_eq!(Cell::new(77u32).into_inner(), 77);
    let cells = vec![UnsafeCell::new(1u32), UnsafeCell::new(2), UnsafeCell::new(3)];
    let vals: Vec<u32> = cells.into_iter().map(UnsafeCell::into_inner).collect();
    assert_eq!(vals.len(), 3);
    assert_eq!(vals[0], 1);
    assert_eq!(vals[1], 2);
    assert_eq!(vals[2], 3);

    let mut opt: Option<u32> = None;
    let mut ran = 0u32;
    let r1 = opt.get_or_insert_with(|| {
        ran += 1;
        55
    });
    assert_eq!(*r1, 55);
    let r2 = opt.get_or_insert_with(|| {
        ran += 1;
        99
    });
    assert_eq!(*r2, 55);
    assert_eq!(ran, 1);

    assert!(std::env::var_os("C27_TEST_ENV").is_some_and(|v| v == "1"));
    assert!(std::env::var_os("C27_TEST_ENV_MISSING_XYZ").is_none());
}

fn main() {
    test_scoped_threads_and_builder();
    test_sync_primitives();
    test_maps_sets_and_hashing();
    test_iterators_slices_and_ptrs();
    test_strings_cow_cells_option_env();
    println!("c27-backend-ir-stdlib-ok");
}
