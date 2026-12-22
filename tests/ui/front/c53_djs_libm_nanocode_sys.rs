// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c53_djs_libm_nanocode_sys_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c53_djs_libm_nanocode_sys_bin" | FileCheck "%s"
// CHECK: c53-nanocode-sys-ok

use std::borrow::Cow;
use std::cell::UnsafeCell;
use std::mem::{ManuallyDrop, MaybeUninit};

struct Guard {
    value: u32,
}

struct Table {
    items: [u32; 4],
}

struct Holder {
    table: Box<Table>,
}

impl Holder {
    fn bump(&mut self, idx: usize, delta: u32) {
        let t = &mut *self.table;
        t.items[idx] += delta;
    }
}

trait MyStream {
    fn poll_item(&mut self) -> Option<u32>;
}

trait MyStreamExt: MyStream {
    fn next(&mut self) -> Option<u32> {
        self.poll_item()
    }
}

impl<S: MyStream> MyStreamExt for S {}

struct CounterStream(u32);

impl MyStream for CounterStream {
    fn poll_item(&mut self) -> Option<u32> {
        if self.0 == 0 {
            None
        } else {
            self.0 -= 1;
            Some(self.0 + 1)
        }
    }
}

fn has_next<S: MyStream>(s: &mut S) -> bool {
    s.next().is_some()
}

trait MyFuture {
    type Output;
    fn finish(self) -> Self::Output;
}

struct ReadyVal(u32);

impl MyFuture for ReadyVal {
    type Output = u32;
    fn finish(self) -> u32 {
        self.0
    }
}

struct Driven<F: MyFuture> {
    out: Option<F::Output>,
}

impl<F: MyFuture> Driven<F> {
    fn new(f: F) -> Self {
        Self { out: Some(f.finish()) }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Entry {
    id: u32,
}

trait RowSink {
    fn on_row(&mut self, idx: usize, val: u32) -> Result<(), u32>;
}

impl<F: FnMut(usize, u32) -> Result<(), u32>> RowSink for F {
    fn on_row(&mut self, idx: usize, val: u32) -> Result<(), u32> {
        self(idx, val)
    }
}

fn feed_sink(sink: &mut dyn RowSink) -> Result<(), u32> {
    sink.on_row(0, 10)?;
    sink.on_row(1, 20)
}

fn str(x: u32) -> u32 {
    x + 1
}

fn greet(name: &'static str) -> usize {
    name.len()
}

fn sum_dyn_iter(it: &mut dyn Iterator<Item = (u32, bool)>) -> u32 {
    let mut total = 0u32;
    for (v, keep) in it {
        if keep {
            total += v;
        }
    }
    total
}

fn main() {
    let slots: Box<[UnsafeCell<MaybeUninit<u32>>]> = (0..4)
        .map(|i| UnsafeCell::new(MaybeUninit::new(i * 10)))
        .collect();
    let v2 = unsafe { (*slots[2].get()).assume_init() };
    assert_eq!(v2, 20);

    let g = ManuallyDrop::new(Guard { value: 99 });
    assert_eq!(g.value, 99);

    let mut h = Holder {
        table: Box::new(Table { items: [1, 2, 3, 4] }),
    };
    h.bump(1, 40);
    assert_eq!(h.table.items[1], 42);

    let mut std_iter = [10u32, 20, 30].into_iter();
    assert_eq!(std_iter.next().unwrap(), 10);
    let mut cs = CounterStream(3);
    assert!(has_next(&mut cs));
    assert!(cs.next().is_some());
    assert_eq!(cs.0, 1);

    let d = Driven::new(ReadyVal(7));
    let dv: u32 = d.out.unwrap();
    assert_eq!(dv, 7u32);

    let owned: Cow<'_, Entry> = Cow::Owned(Entry { id: 55 });
    let oid = match owned {
        Cow::Owned(e) => e.id,
        Cow::Borrowed(e) => e.id,
    };
    assert_eq!(oid, 55);

    let mut acc = 0u32;
    let mut sink = |_: usize, v: u32| {
        acc += v;
        Ok(())
    };
    assert!(feed_sink(&mut sink).is_ok());
    assert_eq!(acc, 30);

    assert_eq!(str(41), 42);
    assert_eq!(greet("nanocode"), 8);

    let pairs = [(5u32, true), (9, false), (7, true)];
    let mut it = pairs.into_iter();
    assert_eq!(sum_dyn_iter(&mut it), 12);

    println!("c53-nanocode-sys-ok");
}
