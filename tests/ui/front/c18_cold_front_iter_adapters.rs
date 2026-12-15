// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c18_cold_front_iter_adapters"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c18_cold_front_iter_adapters"

use core::cell::Cell;
use core::cmp::Ordering;
use core::mem::MaybeUninit;

struct DropCount<'a> {
    id: u32,
    drops: &'a Cell<u32>,
}

impl<'a> Drop for DropCount<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

#[derive(PartialEq, Eq)]
struct Pair {
    a: i32,
    b: u32,
}

#[derive(Clone, Copy, Eq)]
struct Keyed {
    key: i32,
    seq: u32,
}

impl PartialEq for Keyed {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl PartialOrd for Keyed {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Keyed {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key.cmp(&other.key)
    }
}

fn test_array_into_iter_and_drop() {
    let mut sum = 0i32;
    for x in [10, 20, 30, 40] {
        sum += x;
    }
    assert_eq!(sum, 100);

    let mut rev_out = Vec::new();
    for x in [1i32, 2, 3, 4].into_iter().rev() {
        rev_out.push(x);
    }
    assert_eq!(rev_out, vec![4, 3, 2, 1]);

    let drops = Cell::new(0u32);
    {
        let arr = [
            DropCount { id: 1, drops: &drops },
            DropCount { id: 2, drops: &drops },
            DropCount { id: 3, drops: &drops },
            DropCount { id: 4, drops: &drops },
        ];
        let mut seen = 0u32;
        for item in arr {
            seen += item.id;
            if item.id == 1 {
                break;
            }
        }
        assert_eq!(seen, 1);
    }
    assert_eq!(drops.get(), 4);

    let drops2 = Cell::new(0u32);
    {
        let mut it = [
            DropCount { id: 10, drops: &drops2 },
            DropCount { id: 20, drops: &drops2 },
            DropCount { id: 30, drops: &drops2 },
            DropCount { id: 40, drops: &drops2 },
        ]
        .into_iter();
        let a = it.next().unwrap();
        let b = it.next_back().unwrap();
        assert_eq!(a.id, 10);
        assert_eq!(b.id, 40);
    }
    assert_eq!(drops2.get(), 4);
}

fn test_option_flatten_chain_skip_from_fn() {
    let mut flat = Vec::new();
    for x in [Some(3i32), None, Some(7), None, Some(11)]
        .into_iter()
        .flatten()
    {
        flat.push(x);
    }
    assert_eq!(flat, vec![3, 7, 11]);

    let mut chained = Vec::new();
    for x in [1i32, 2].into_iter().chain([3, 4, 5].into_iter()) {
        chained.push(x);
    }
    assert_eq!(chained, vec![1, 2, 3, 4, 5]);

    let mut chained_rev = Vec::new();
    for x in [1i32, 2].into_iter().chain([3, 4].into_iter()).rev() {
        chained_rev.push(x);
    }
    assert_eq!(chained_rev, vec![4, 3, 2, 1]);

    let mut skipped = Vec::new();
    for x in [10i32, 20, 30, 40, 50].into_iter().skip(2) {
        skipped.push(x);
    }
    assert_eq!(skipped, vec![30, 40, 50]);

    let drops = Cell::new(0u32);
    {
        let arr = [
            DropCount { id: 1, drops: &drops },
            DropCount { id: 2, drops: &drops },
            DropCount { id: 3, drops: &drops },
        ];
        let mut sum = 0u32;
        for d in arr.into_iter().skip(2) {
            sum += d.id;
        }
        assert_eq!(sum, 3);
    }
    assert_eq!(drops.get(), 3);

    let mut n = 0i32;
    let mut gen_out = Vec::new();
    for x in core::iter::from_fn(|| {
        if n < 4 {
            n += 1;
            Some(n * 10)
        } else {
            None
        }
    }) {
        gen_out.push(x);
    }
    assert_eq!(gen_out, vec![10, 20, 30, 40]);
}

fn test_vec_extend_and_ref_eq_and_maybe_uninit() {
    let mut v = vec![1i32, 2];
    v.extend(Some(3));
    v.extend(None::<i32>);
    v.extend([4, 5]);
    let src = [6i32, 7];
    v.extend(src.iter());
    assert_eq!(v, vec![1, 2, 3, 4, 5, 6, 7]);

    let p1 = Pair { a: 5, b: 9 };
    let p2 = Pair { a: 5, b: 9 };
    let p3 = Pair { a: 5, b: 10 };
    assert!(Some(&p1) == Some(&p2));
    assert!(Some(&p1) != Some(&p3));
    assert!(None::<&Pair> != Some(&p1));

    let mut slot: MaybeUninit<Pair> = MaybeUninit::uninit();
    let written = slot.write(Pair { a: 42, b: 7 });
    assert_eq!(written.a, 42);
    assert_eq!(written.b, 7);
    let r = unsafe { slot.assume_init_ref() };
    assert_eq!(r.a + r.b as i32, 49);
}

fn test_tuple_eq_cmp_and_sorting() {
    assert!((1i32, 2u64, true) == (1, 2, true));
    assert!((1i32, 2u64, true) != (1, 3, true));
    assert_eq!((1i32, 10i32).cmp(&(1, 20)), Ordering::Less);
    assert_eq!((2i32, 0i32).cmp(&(1, 99)), Ordering::Greater);
    assert_eq!((1i32, 5i32).cmp(&(1, 5)), Ordering::Equal);

    let mut empty: [i32; 0] = [];
    empty.sort_unstable();
    let mut one = [7i32];
    one.sort_unstable();
    assert_eq!(one, [7]);

    let mut nums = vec![9i32, 1, 5, 3, 9, 2, 8, 4, 7, 6, 0, 5];
    nums.sort_unstable();
    assert_eq!(nums, vec![0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9]);

    let mut tups = vec![(2i32, 9i32), (1, 5), (2, 1), (1, 3), (1, 5)];
    tups.sort_unstable();
    assert_eq!(tups, vec![(1, 3), (1, 5), (1, 5), (2, 1), (2, 9)]);

    let mut by_key = vec![(10i32, 2i32), (5, 1), (20, 1), (3, 2)];
    by_key.sort_unstable_by_key(|x| (x.1, x.0));
    assert_eq!(by_key, vec![(5, 1), (20, 1), (3, 2), (10, 2)]);

    let mut stable = vec![
        Keyed { key: 2, seq: 0 },
        Keyed { key: 1, seq: 1 },
        Keyed { key: 2, seq: 2 },
        Keyed { key: 1, seq: 3 },
        Keyed { key: 2, seq: 4 },
        Keyed { key: 0, seq: 5 },
    ];
    stable.sort();
    let seqs: Vec<(i32, u32)> = stable.iter().map(|k| (k.key, k.seq)).collect();
    assert_eq!(seqs, vec![(0, 5), (1, 1), (1, 3), (2, 0), (2, 2), (2, 4)]);
}

fn main() {
    test_array_into_iter_and_drop();
    test_option_flatten_chain_skip_from_fn();
    test_vec_extend_and_ref_eq_and_maybe_uninit();
    test_tuple_eq_cmp_and_sorting();
}
