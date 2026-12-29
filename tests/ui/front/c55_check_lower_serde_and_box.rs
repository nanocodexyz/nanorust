// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_check_lower_serde_and_box_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_check_lower_serde_and_box_bin" | FileCheck "%s"
// CHECK: c55-serde-and-box-ok

use std::ops::{Bound, RangeBounds};
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Track(u32);

impl Drop for Track {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct ErrInner {
    code: Track,
    msg: Track,
}

struct WrappedErr {
    err: Box<ErrInner>,
}

fn take_code(w: WrappedErr, flag: bool) -> u32 {
    if flag {
        let c = w.err.code;
        c.0
    } else {
        let m = (*w.err).msg;
        m.0
    }
}

fn check_overflow_nested_static(secs: u64) -> u64 {
    fn helper(x: u64) -> u64 {
        static NANOS_PER_SEC: u32 = 1_000_000_000;
        x + NANOS_PER_SEC as u64
    }
    helper(secs)
}

trait ExpectedLike {
    fn describe(&self) -> u32;
}

trait VisitorLike {
    fn expecting_id(&self) -> u32;
}

impl<T: VisitorLike> ExpectedLike for T {
    fn describe(&self) -> u32 {
        self.expecting_id()
    }
}

struct ConcreteExpected(u32);

impl ExpectedLike for ConcreteExpected {
    fn describe(&self) -> u32 {
        self.0
    }
}

fn call_dyn_expected(e: &dyn ExpectedLike) -> u32 {
    ExpectedLike::describe(e)
}

fn sum_ref_tuple(&(a, b): &(u32, u32)) -> u32 {
    a + b
}

fn apply_bytes<const N: usize, T>(f: fn([u8; N]) -> T, arr: [u8; N]) -> T {
    f(arr)
}

fn inclusive_bounds<T: Copy + Into<usize>>(range: impl RangeBounds<T>, max: usize) -> (usize, usize) {
    let start = match range.start_bound() {
        Bound::Included(&s) => s.into(),
        Bound::Excluded(&s) => s.into() + 1,
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&e) => e.into(),
        Bound::Excluded(&e) => e.into() - 1,
        Bound::Unbounded => max,
    };
    (start, end)
}

fn forward_range<T: Copy + Into<usize>>(range: impl RangeBounds<T>) -> (usize, usize) {
    inclusive_bounds(range, 100)
}

fn main() {
    assert_eq!(check_overflow_nested_static(7), 1_000_000_007);

    let ce = ConcreteExpected(42);
    assert_eq!(call_dyn_expected(&ce), 42);

    assert_eq!(sum_ref_tuple(&(19, 23)), 42);

    assert_eq!(apply_bytes(u8::from_be_bytes, [0x7au8]), 0x7a);
    assert_eq!(apply_bytes(u32::from_be_bytes, [0, 0, 1, 2]), 258);

    let (rs, re) = forward_range(3usize..10usize);
    assert_eq!(rs, 3);
    assert_eq!(re, 9);

    let base_drops = DROPS.load(Ordering::SeqCst);
    let w1 = WrappedErr {
        err: Box::new(ErrInner {
            code: Track(11),
            msg: Track(22),
        }),
    };
    assert_eq!(take_code(w1, true), 11);
    assert_eq!(DROPS.load(Ordering::SeqCst), base_drops + 2);

    let w2 = WrappedErr {
        err: Box::new(ErrInner {
            code: Track(33),
            msg: Track(44),
        }),
    };
    assert_eq!(take_code(w2, false), 44);
    assert_eq!(DROPS.load(Ordering::SeqCst), base_drops + 4);

    let opt_local = Some(Track(55));
    let mut got = 0u32;
    if let Some(t) = opt_local {
        got = t.0;
    }
    assert_eq!(got, 55);
    assert_eq!(DROPS.load(Ordering::SeqCst), base_drops + 5);

    let matched = match (Some(Track(66)), Some(Track(77))) {
        (_, _) if let Some(g) = Some(Track(98)) && g.0 == 99 => g.0,
        (Some(x), Some(y)) if let Some(g2) = Some(Track(10)) && g2.0 == 10 => x.0 + y.0 + g2.0,
        _ => 0,
    };
    assert_eq!(matched, 153);
    assert_eq!(DROPS.load(Ordering::SeqCst), base_drops + 9);

    let pair = (Some(10u32), Some(20u32));
    let mut chain_res = 0u32;
    if pair.0.is_some()
        && let Some(ref a) = pair.0
        && let Some(mut b) = pair.1
    {
        b += *a;
        chain_res = b;
    }
    assert_eq!(chain_res, 30);

    let mut acc = 10u32;
    let mut add = |x: u32| {
        acc += x;
        acc
    };
    assert_eq!(add(5), 15);
    assert_eq!(add(7), 22);

    println!("c55-serde-and-box-ok");
}
