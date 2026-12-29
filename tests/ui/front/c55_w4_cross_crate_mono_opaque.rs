// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/app/src"
// RUN: printf '[package]\nname = "c55_w4_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: sed -n 's|^//DEP: ||p; s|^//DEP:$||p' "%s" > "%t/dep/src/lib.rs"
// RUN: printf '[package]\nname = "c55_w4_app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nc55_w4_dep = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/t1" NANORUST_STORE="$2/s1" "$1" build -j 1 --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/t1/debug/c55_w4_app" | FileCheck "%s"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off CARGO_TARGET_DIR="$2/t4" NANORUST_STORE="$2/s4" "$1" build -j 4 --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/t4/debug/c55_w4_app" | FileCheck "%s"
// CHECK: c55-w4-mono-opaque-ok sum1=123 sum2=615 small=42 range=Span { span: 3..11 }
//DEP: use std::marker::PhantomData;
//DEP:
//DEP: pub trait Idx: Copy + Eq {
//DEP:     fn new(v: usize) -> Self;
//DEP:     fn index(self) -> usize;
//DEP: }
//DEP:
//DEP: pub struct IdxVec<I: Idx, T> {
//DEP:     raw: Vec<T>,
//DEP:     _m: PhantomData<fn(&I) -> I>,
//DEP: }
//DEP:
//DEP: impl<I: Idx, T> IdxVec<I, T> {
//DEP:     pub fn new() -> Self {
//DEP:         Self {
//DEP:             raw: Vec::new(),
//DEP:             _m: PhantomData,
//DEP:         }
//DEP:     }
//DEP:
//DEP:     pub fn push(&mut self, v: T) -> I {
//DEP:         let idx = I::new(self.raw.len());
//DEP:         self.raw.push(v);
//DEP:         idx
//DEP:     }
//DEP:
//DEP:     pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
//DEP:         self.raw.iter().enumerate().map(|(index, value)| (I::new(index), value))
//DEP:     }
//DEP:
//DEP:     pub fn iter_enumerated_mut(&mut self) -> impl DoubleEndedIterator<Item = (I, &mut T)> + ExactSizeIterator {
//DEP:         self.raw.iter_mut().enumerate().map(|(index, value)| (I::new(index), value))
//DEP:     }
//DEP: }
//DEP:
//DEP: pub struct SmallList<T: Copy, const N: usize> {
//DEP:     inline: [T; N],
//DEP:     len: usize,
//DEP:     heap: Vec<T>,
//DEP: }
//DEP:
//DEP: impl<T: Copy, const N: usize> SmallList<T, N> {
//DEP:     pub fn new(fill: T) -> SmallList<T, N> {
//DEP:         SmallList {
//DEP:             inline: [fill; N],
//DEP:             len: 0,
//DEP:             heap: Vec::new(),
//DEP:         }
//DEP:     }
//DEP:
//DEP:     pub fn push(&mut self, item: T) {
//DEP:         if self.heap.is_empty() && self.len < N {
//DEP:             self.inline[self.len] = item;
//DEP:         } else {
//DEP:             if self.heap.is_empty() {
//DEP:                 self.heap.extend_from_slice(&self.inline[..self.len]);
//DEP:             }
//DEP:             self.heap.push(item);
//DEP:         }
//DEP:         self.len += 1;
//DEP:     }
//DEP:
//DEP:     pub fn as_slice(&self) -> &[T] {
//DEP:         if self.heap.is_empty() {
//DEP:             &self.inline[..self.len]
//DEP:         } else {
//DEP:             &self.heap
//DEP:         }
//DEP:     }
//DEP: }

use c55_w4_dep::{Idx, IdxVec, SmallList};

#[derive(Clone, Copy, PartialEq, Eq)]
struct AId(u32);

impl Idx for AId {
    fn new(v: usize) -> Self {
        AId(v as u32)
    }
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct BId(u32);

impl Idx for BId {
    fn new(v: usize) -> Self {
        BId((v + 10) as u32)
    }
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy)]
enum Loc {
    Reg(u8),
    Stack(u32),
}

#[derive(Debug)]
struct Span {
    span: core::ops::Range<usize>,
}

fn main() {
    let mut va: IdxVec<AId, i32> = IdxVec::new();
    va.push(10);
    va.push(20);
    va.push(30);
    for (id, v) in va.iter_enumerated_mut() {
        *v += (id.index() as i32) * 10 + 1;
    }
    let mut sum1: i32 = 0;
    for (id, v) in va.iter_enumerated() {
        sum1 += (id.index() as i32) * 10 + *v;
    }

    let mut vb: IdxVec<BId, u64> = IdxVec::new();
    vb.push(100);
    vb.push(200);
    for (id, v) in vb.iter_enumerated_mut() {
        *v += (id.index() as u64) * 5;
    }
    let mut sum2: u64 = 0;
    for (id, v) in vb.iter_enumerated() {
        sum2 += (id.index() as u64) * 10 + *v;
    }

    let mut sl: SmallList<Loc, 16> = SmallList::new(Loc::Stack(0));
    sl.push(Loc::Reg(12));
    sl.push(Loc::Stack(30));
    let mut small = 0u32;
    for loc in sl.as_slice() {
        match *loc {
            Loc::Reg(r) => small += r as u32,
            Loc::Stack(s) => small += s,
        }
    }

    let sp = Span { span: 3..11 };
    let dbg = format!("{sp:?}");
    println!("c55-w4-mono-opaque-ok sum1={sum1} sum2={sum2} small={small} range={dbg}");
}
