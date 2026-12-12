// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c25_cold_front_aarch64_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c25_cold_front_aarch64_stdlib"

use core::cmp::{Ordering, Reverse};
use core::hash::{Hash, Hasher};
use std::collections::BinaryHeap;

#[derive(Default)]
struct SimpleHasher {
    state: u64,
}

impl Hasher for SimpleHasher {
    fn finish(&self) -> u64 {
        self.state
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.state = self.state.wrapping_mul(131).wrapping_add(b as u64);
        }
    }

    fn write_u32(&mut self, i: u32) {
        self.state = self.state.wrapping_mul(257).wrapping_add(i as u64);
    }

    fn write_usize(&mut self, i: usize) {
        self.state = self.state.wrapping_mul(521).wrapping_add(i as u64);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Reg(u8);

#[derive(Clone, Copy, PartialEq, Eq)]
struct BlockId(usize);

impl BlockId {
    fn new(index: usize) -> Self {
        Self(index)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Edit {
    inst: u32,
    after: bool,
    stage: u8,
}

fn test_hash() {
    let mut h1 = SimpleHasher::default();
    let u: usize = 42;
    let v: u32 = 99;
    let s: &str = "aarch64";
    <usize as Hash>::hash(&u, &mut h1);
    <u32 as Hash>::hash(&v, &mut h1);
    <&str as Hash>::hash(&s, &mut h1);

    let mut h2 = SimpleHasher::default();
    h2.write_usize(42);
    h2.write_u32(99);
    h2.write(b"aarch64");
    h2.write(&[0xff]);
    assert!(h1.finish() == h2.finish());
    assert!(h1.finish() != 0);
}

fn test_array_from_fn_and_map() {
    let arr: [u32; 6] = core::array::from_fn(|i| (i as u32) * 3 + 1);
    assert!(arr[0] == 1 && arr[1] == 4 && arr[2] == 7 && arr[3] == 10 && arr[4] == 13 && arr[5] == 16);

    let bytes: [u8; 4] = core::array::from_fn(|i| (i as u8) + 10);
    let doubled: [u8; 4] = bytes.map(|b| b.wrapping_mul(2));
    assert!(doubled[0] == 20 && doubled[1] == 22 && doubled[2] == 24 && doubled[3] == 26);

    let widened: [u32; 4] = doubled.map(|b| (b as u32) + 100);
    assert!(widened[0] == 120 && widened[1] == 122 && widened[2] == 124 && widened[3] == 126);
}

fn test_vec_extend_map_fn() {
    let mut blocks: Vec<BlockId> = Vec::new();
    blocks.extend((0..5).map(BlockId::new));
    assert!(blocks.len() == 5);
    assert!(blocks[0].0 == 0 && blocks[4].0 == 4);

    let mut vals: Vec<u32> = vec![10];
    vals.extend((1..4).map(|x| (x as u32) * 10 + 5));
    assert!(vals.len() == 4 && vals[0] == 10 && vals[1] == 15 && vals[2] == 25 && vals[3] == 35);
}

fn test_flatten_option_iter_mut() {
    let mut slots: [Option<u32>; 5] = [Some(1), None, Some(20), None, Some(300)];
    for val in slots.iter_mut().flatten() {
        *val += 5;
    }
    assert!(slots[0] == Some(6) && slots[1].is_none() && slots[2] == Some(25) && slots[3].is_none() && slots[4] == Some(305));

    let mut sum = 0u32;
    for &val in slots.iter().flatten() {
        sum += val;
    }
    assert!(sum == 336);
}

fn test_rev_enumerate() {
    let pairs: [(u8, u8); 4] = [(10, 1), (20, 2), (30, 3), (40, 4)];
    let mut collected: Vec<(usize, u8, u8)> = Vec::new();
    for (idx, &(a, b)) in pairs.iter().enumerate().rev() {
        collected.push((idx, a, b));
    }
    assert!(collected.len() == 4);
    assert!(collected[0].0 == 3 && collected[0].1 == 40 && collected[0].2 == 4);
    assert!(collected[1].0 == 2 && collected[1].1 == 30 && collected[1].2 == 3);
    assert!(collected[2].0 == 1 && collected[2].1 == 20 && collected[2].2 == 2);
    assert!(collected[3].0 == 0 && collected[3].1 == 10 && collected[3].2 == 1);
}

fn test_option_partial_ord_and_is_some() {
    let a: Option<Reg> = None;
    let b: Option<Reg> = Some(Reg(2));
    let c: Option<Reg> = Some(Reg(7));
    assert!(a.partial_cmp(&b) == Some(Ordering::Less));
    assert!(b.partial_cmp(&c) == Some(Ordering::Less));
    assert!(c.partial_cmp(&b) == Some(Ordering::Greater));
    assert!(b.partial_cmp(&Some(Reg(2))) == Some(Ordering::Equal));

    let all_some: [Option<u8>; 4] = [Some(1), Some(2), Some(3), Some(4)];
    let mixed: [Option<u8>; 4] = [None, Some(9), None, None];
    let all_none: [Option<u8>; 3] = [None, None, None];
    assert!(all_some.iter().all(Option::is_some));
    assert!(!mixed.iter().all(Option::is_some));
    assert!(mixed.iter().any(Option::is_some));
    assert!(!all_none.iter().any(Option::is_some));
    assert!(mixed.iter().any(Option::is_none));
    assert!(!all_some.iter().any(Option::is_none));
}

fn test_rposition() {
    let items: [u32; 6] = [5, 10, 15, 10, 20, 5];
    assert!(items.iter().rposition(|&x| x == 10) == Some(3));
    assert!(items.iter().rposition(|&x| x == 5) == Some(5));
    assert!(items.iter().rposition(|&x| x == 15) == Some(2));
    assert!(items.iter().rposition(|&x| x == 99).is_none());
    let empty: [u32; 0] = [];
    assert!(empty.iter().rposition(|&x| x == 0).is_none());
}

fn test_binary_heap() {
    let mut heap: BinaryHeap<Reverse<(u32, u32, u32)>> = BinaryHeap::new();
    assert!(heap.is_empty());
    assert!(heap.len() == 0);
    assert!(heap.peek().is_none());
    assert!(heap.pop().is_none());

    heap.push(Reverse((5, 1, 10)));
    heap.push(Reverse((2, 9, 20)));
    heap.push(Reverse((5, 0, 30)));
    heap.push(Reverse((1, 4, 40)));
    heap.push(Reverse((2, 3, 50)));
    heap.push(Reverse((8, 0, 60)));
    heap.push(Reverse((1, 2, 70)));

    assert!(!heap.is_empty());
    assert!(heap.len() == 7);
    let top = heap.peek().unwrap().0;
    assert!(top.0 == 1 && top.1 == 2 && top.2 == 70);

    let mut out: Vec<(u32, u32, u32)> = Vec::new();
    while let Some(Reverse(item)) = heap.pop() {
        out.push(item);
    }
    assert!(heap.is_empty());
    assert!(out.len() == 7);
    assert!(out[0].0 == 1 && out[0].1 == 2 && out[0].2 == 70);
    assert!(out[1].0 == 1 && out[1].1 == 4 && out[1].2 == 40);
    assert!(out[2].0 == 2 && out[2].1 == 3 && out[2].2 == 50);
    assert!(out[3].0 == 2 && out[3].1 == 9 && out[3].2 == 20);
    assert!(out[4].0 == 5 && out[4].1 == 0 && out[4].2 == 30);
    assert!(out[5].0 == 5 && out[5].1 == 1 && out[5].2 == 10);
    assert!(out[6].0 == 8 && out[6].1 == 0 && out[6].2 == 60);

    let mut max_heap: BinaryHeap<u32> = BinaryHeap::with_capacity(8);
    max_heap.push(3);
    max_heap.push(9);
    max_heap.push(1);
    max_heap.push(7);
    assert!(*max_heap.peek().unwrap() == 9);
    max_heap.clear();
    assert!(max_heap.is_empty());
    assert!(max_heap.peek().is_none());
    max_heap.push(42);
    assert!(max_heap.pop() == Some(42));
}

fn test_replacen() {
    assert!("r0, r1, r2".replacen('r', "ur", 1) == "ur0, r1, r2");
    assert!("r0, r1, r2".replacen('r', "ur", 2) == "ur0, ur1, r2");
    assert!("r0, r1, r2".replacen('r', "ur", 0) == "r0, r1, r2");
    assert!("abc".replacen('z', "x", 5) == "abc");
    assert!("foo-bar-foo".replacen("foo", "baz", 1) == "baz-bar-foo");
}

fn test_vec_dedup_and_swap_remove() {
    let mut v: Vec<u32> = vec![1, 1, 2, 3, 3, 3, 2, 2, 4];
    v.dedup();
    assert!(v.len() == 5 && v[0] == 1 && v[1] == 2 && v[2] == 3 && v[3] == 2 && v[4] == 4);

    let mut pairs: Vec<(u32, u32)> = vec![(1, 2), (1, 2), (1, 3), (2, 0), (2, 0)];
    pairs.dedup();
    assert!(pairs.len() == 3);
    assert!(pairs[0].0 == 1 && pairs[0].1 == 2);
    assert!(pairs[1].0 == 1 && pairs[1].1 == 3);
    assert!(pairs[2].0 == 2 && pairs[2].1 == 0);

    let mut sr: Vec<u32> = vec![10, 20, 30, 40];
    assert!(sr.swap_remove(1) == 20);
    assert!(sr.len() == 3 && sr[0] == 10 && sr[1] == 40 && sr[2] == 30);
    assert!(sr.swap_remove(2) == 30);
    assert!(sr.len() == 2 && sr[0] == 10 && sr[1] == 40);
}

fn test_range_u128_contains() {
    let lo: u128 = (1u128 << 80) + 10;
    let hi: u128 = (1u128 << 80) + 100;
    let mid: u128 = (1u128 << 80) + 55;
    let r = lo..hi;
    assert!(r.contains(&lo));
    assert!(r.contains(&mid));
    assert!(!r.contains(&hi));
    assert!(!r.contains(&(lo - 1)));

    let sr = -100i128..50i128;
    assert!(sr.contains(&-100i128));
    assert!(sr.contains(&0i128));
    assert!(!sr.contains(&50i128));
}

fn test_slice_sorted_and_select_nth() {
    let sorted: [(u32, u32); 4] = [(1, 0), (1, 5), (2, 0), (3, 1)];
    let unsorted: [(u32, u32); 4] = [(1, 0), (2, 5), (2, 1), (3, 1)];
    assert!(sorted.is_sorted());
    assert!(!unsorted.is_sorted());

    let edits_ok = [
        Edit { inst: 1, after: false, stage: 0 },
        Edit { inst: 1, after: true, stage: 0 },
        Edit { inst: 2, after: false, stage: 1 },
    ];
    let edits_bad = [
        Edit { inst: 2, after: false, stage: 0 },
        Edit { inst: 1, after: true, stage: 0 },
    ];
    assert!(edits_ok.is_sorted_by_key(|e| (e.inst, e.after, e.stage)));
    assert!(!edits_bad.is_sorted_by_key(|e| (e.inst, e.after, e.stage)));

    let mut ranked: Vec<(u32, u32)> = vec![(5, 1), (1, 9), (3, 2), (1, 4), (4, 0), (2, 7)];
    let (left, mid, right) = ranked.select_nth_unstable(2);
    assert!(left.len() == 2);
    assert!(mid.0 == 2 && mid.1 == 7);
    assert!(right.len() == 3);
    for &x in left.iter() {
        assert!(x.0 < mid.0 || (x.0 == mid.0 && x.1 <= mid.1));
    }
    for &x in right.iter() {
        assert!(x.0 > mid.0 || (x.0 == mid.0 && x.1 >= mid.1));
    }
}

fn main() {
    test_hash();
    test_array_from_fn_and_map();
    test_vec_extend_map_fn();
    test_flatten_option_iter_mut();
    test_rev_enumerate();
    test_option_partial_ord_and_is_some();
    test_rposition();
    test_binary_heap();
    test_replacen();
    test_vec_dedup_and_swap_remove();
    test_range_u128_contains();
    test_slice_sorted_and_select_nth();
    println!("c25_cold_front_aarch64_stdlib ok");
}
