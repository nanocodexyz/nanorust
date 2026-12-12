// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c21_cold_front_fncache_ops"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c21_cold_front_fncache_ops"

use core::cell::Cell;
use core::cmp::Ordering;
use std::panic::{AssertUnwindSafe, catch_unwind};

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

#[derive(Copy, Clone, PartialEq, Eq)]
enum Arr {
    B8,
    B16,
    H4,
}

const ARR_B8: Arr = Arr::B8;
const ARR_B16: Arr = Arr::B16;
const PAIR_ZERO: (u32, u32) = (10, 20);
const BYTES_TAG: [u8; 3] = [1, 2, 3];

#[derive(Copy, Clone, PartialEq, Eq)]
struct Tag {
    a: u16,
    b: u16,
}

const TAG_OK: Tag = Tag { a: 7, b: 9 };

fn classify_arr(a: Arr) -> u32 {
    match a {
        ARR_B8 | ARR_B16 => 1,
        _ => 2,
    }
}

fn classify_struct(p: (u32, u32), b: [u8; 3], t: Tag) -> u32 {
    let mut r = 0;
    if matches!(p, PAIR_ZERO) {
        r += 1;
    }
    if matches!(b, BYTES_TAG) {
        r += 2;
    }
    if matches!(t, TAG_OK) {
        r += 4;
    }
    r
}

fn main() {
    let drops = Cell::new(0u32);
    let sum = Cell::new(0u32);

    {
        let v = vec![
            Track { id: 1, drops: &drops, sum: &sum },
            Track { id: 2, drops: &drops, sum: &sum },
            Track { id: 3, drops: &drops, sum: &sum },
            Track { id: 4, drops: &drops, sum: &sum },
        ];
        let mut it = v.into_iter();
        assert_eq!(it.len(), 4);
        let first = it.next().unwrap();
        assert_eq!(first.id, 1);
        drop(first);
        assert_eq!(drops.get(), 1);
        let last = it.next_back().unwrap();
        assert_eq!(last.id, 4);
        drop(last);
        assert_eq!(drops.get(), 2);
        assert_eq!(it.len(), 2);
    }
    assert_eq!(drops.get(), 4);
    assert_eq!(sum.get(), 10);

    let zst_v: Vec<()> = vec![(), (), ()];
    let mut zst_it = zst_v.into_iter();
    assert_eq!(zst_it.len(), 3);
    assert!(zst_it.next().is_some());
    assert!(zst_it.next_back().is_some());
    assert_eq!(zst_it.len(), 1);
    drop(zst_it);

    let a: [u64; 2] = [1, 5];
    let b: [u64; 2] = [1, 9];
    assert_eq!(a.cmp(&b), Ordering::Less);
    assert_eq!(b.cmp(&a), Ordering::Greater);
    assert_eq!(a.cmp(&a), Ordering::Equal);
    assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
    let ba: [u8; 4] = [1, 2, 3, 4];
    let bb: [u8; 4] = [1, 2, 4, 0];
    assert_eq!(ba.cmp(&bb), Ordering::Less);
    assert_eq!(Ordering::Equal.then_with(|| 3u32.cmp(&5u32)), Ordering::Less);
    assert_eq!(Ordering::Greater.then_with(|| panic!("must not run")), Ordering::Greater);

    let mut data = [10u32, 20, 30, 40, 50];
    let s1 = data.get(1..3).unwrap();
    assert_eq!(s1.len(), 2);
    assert_eq!(s1[0], 20);
    assert_eq!(s1[1], 30);
    let s2 = data.get(..2).unwrap();
    assert_eq!(s2.len(), 2);
    assert_eq!(s2[0], 10);
    assert_eq!(s2[1], 20);
    let s3 = data.get(3..).unwrap();
    assert_eq!(s3.len(), 2);
    assert_eq!(s3[0], 40);
    assert_eq!(s3[1], 50);
    assert_eq!(data.get(..).unwrap().len(), 5);
    let s4 = data.get(1..=3).unwrap();
    assert_eq!(s4.len(), 3);
    assert_eq!(s4[0], 20);
    assert_eq!(s4[2], 40);
    assert!(data.get(3..1).is_none());
    assert!(data.get(2..6).is_none());
    assert!(data.get(2..=5).is_none());
    if let Some(sub) = data.get_mut(1..=2) {
        sub[0] = 21;
        sub[1] = 31;
    }
    assert_eq!(data, [10, 21, 31, 40, 50]);

    let m = (0u32..5).map(|x| x * 2);
    assert_eq!(m.len(), 5);
    let e = data.iter().enumerate();
    assert_eq!(e.len(), 5);
    let rv = (0u32..7).rev();
    assert_eq!(rv.len(), 7);
    let zp = (0u32..4).zip(10u32..20);
    assert_eq!(zp.len(), 4);

    let ok = catch_unwind(AssertUnwindSafe(|| 42u32));
    assert!(matches!(ok, Ok(42)));
    let err_str = catch_unwind(AssertUnwindSafe(|| -> u32 {
        panic!("boom static");
    }));
    assert!(err_str.is_err());
    drop(err_str);

    let err_fmt = catch_unwind(AssertUnwindSafe(|| -> u32 {
        let n = 99u32;
        panic!("boom {n}");
    }));
    assert!(err_fmt.is_err());
    drop(err_fmt);

    assert_eq!(classify_arr(Arr::B8), 1);
    assert_eq!(classify_arr(Arr::B16), 1);
    assert_eq!(classify_arr(Arr::H4), 2);
    assert_eq!(classify_struct((10, 20), [1, 2, 3], Tag { a: 7, b: 9 }), 7);
    assert_eq!(classify_struct((10, 21), [1, 2, 3], Tag { a: 7, b: 8 }), 2);
}
