// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_w2_closures_index_iter_clone_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w2_closures_index_iter_clone_bin" | FileCheck "%s"
// CHECK: c55-w2-closures-index-ok

use std::cell::Cell;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::ops::{Index, IndexMut};
use std::sync::OnceLock;

thread_local! {
    static TLS_VAL: Cell<u64> = const { Cell::new(7) };
}

static ONCE_VAL: OnceLock<u64> = OnceLock::new();

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Idx(u32);

struct IdxVec<I, T> {
    data: Vec<T>,
    _marker: PhantomData<fn(I) -> I>,
}

impl<I, T> IdxVec<I, T> {
    fn new() -> Self {
        Self {
            data: Vec::new(),
            _marker: PhantomData,
        }
    }
    fn push(&mut self, v: T) -> usize {
        let i = self.data.len();
        self.data.push(v);
        i
    }
}

impl<T> Index<Idx> for IdxVec<Idx, T> {
    type Output = T;
    fn index(&self, i: Idx) -> &T {
        &self.data[i.0 as usize]
    }
}

impl<T> IndexMut<Idx> for IdxVec<Idx, T> {
    fn index_mut(&mut self, i: Idx) -> &mut T {
        &mut self.data[i.0 as usize]
    }
}

struct Folder {
    base: u32,
}

impl Folder {
    fn fold(&self, x: u32, y: u32) -> u32 {
        self.base + x + y
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Reg(u8);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tag {
    A,
    B,
    C,
}

fn clone_from_mut(v: &mut Vec<u32>) -> Vec<u32> {
    v.clone()
}

fn main() {
    let tls_got = TLS_VAL.with(|c| {
        let old = c.get();
        c.set(old + 5);
        c.get()
    });
    assert_eq!(tls_got, 12);

    let once_got = *ONCE_VAL.get_or_init(|| 99u64);
    assert_eq!(once_got, 99);

    let scoped_sum: u64 = std::thread::scope(|s| {
        let h1 = s.spawn(|| 10u64 + 20u64);
        let h2 = s.spawn(|| 30u64 + 40u64);
        h1.join().unwrap() + h2.join().unwrap()
    });
    assert_eq!(scoped_sum, 100);

    let mut iv = IdxVec::new();
    iv.push(None);
    iv.push(None);
    iv[Idx(1)] = Some(55u32);
    assert_eq!(iv[Idx(1)], Some(55));

    let f = Folder { base: 3 };
    assert_eq!(f.fold(4, 5), 12);

    let parts: [&[u32]; 2] = [&[1, 2], &[3, 4]];
    let flat: Vec<u32> = parts.concat();
    assert_eq!(flat, vec![1, 2, 3, 4]);

    let mut src = vec![7u32, 8, 9];
    let copy: Vec<u32> = clone_from_mut(&mut src);
    assert_eq!(copy, vec![7, 8, 9]);

    let regs_arr = [Reg(1), Reg(2), Reg(3)];
    let regs_vec = vec![Reg(1), Reg(2), Reg(3)];
    assert!(!(regs_arr[..3] != regs_vec));
    let tags_vec = vec![Tag::A, Tag::B];
    assert!(tags_vec == [Tag::A, Tag::B]);
    assert!(tags_vec != [Tag::A, Tag::C]);

    let mut m: BTreeMap<&str, u64> = BTreeMap::new();
    m.insert("alpha", 11);
    m.insert("beta", 22);
    assert_eq!(m["alpha"] + m["beta"], 33);
    let mut rev_vals: Vec<u64> = Vec::new();
    let mut rb = m.range(..);
    while let Some((&_k, &v)) = rb.next_back() {
        rev_vals.push(v);
    }
    assert_eq!(rev_vals, vec![22, 11]);

    println!("c55-w2-closures-index-ok");
}
