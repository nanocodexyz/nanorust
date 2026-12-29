// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/app/src"
// RUN: printf '[package]\nname = "c55_w5_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: sed -n 's|^//DEP: ||p; s|^//DEP:$||p' "%s" > "%t/dep/src/lib.rs"
// RUN: printf '[package]\nname = "c55_w5_app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nc55_w5_dep = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off CARGO_TARGET_DIR="$2/t4" NANORUST_STORE="$2/s4" "$1" build -j 4 --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/t4/debug/c55_w5_app" | FileCheck "%s"
// CHECK: c55-w5-ok drops=0,1,2,1 keys=[a,b]|[x,y] assoc=20,true,false shl=16384 shr=15 f32=3.25
//DEP: pub mod private {
//DEP:     pub trait Sealed {
//DEP:         const MAX_LEN: usize;
//DEP:         const EXP_RANGE: core::ops::RangeInclusive<i32>;
//DEP:     }
//DEP: }
//DEP:
//DEP: pub trait FormatNum: private::Sealed {
//DEP:     fn fmt_len() -> usize {
//DEP:         Self::MAX_LEN
//DEP:     }
//DEP: }
//DEP:
//DEP: impl private::Sealed for u64 {
//DEP:     const MAX_LEN: usize = u64::MAX.ilog10() as usize + 1;
//DEP:     const EXP_RANGE: core::ops::RangeInclusive<i32> = -4..=15;
//DEP: }
//DEP:
//DEP: impl FormatNum for u64 {}
//DEP:
//DEP: pub fn format_generic<T: FormatNum>(e: i32) -> (usize, bool) {
//DEP:     (T::MAX_LEN, T::EXP_RANGE.contains(&e))
//DEP: }
//DEP:
//DEP: pub fn keys_json(keys: impl Iterator<Item = impl AsRef<str>>) -> String {
//DEP:     let mut out = String::from("[");
//DEP:     let mut first = true;
//DEP:     for k in keys {
//DEP:         if !first {
//DEP:             out.push(',');
//DEP:         }
//DEP:         first = false;
//DEP:         out.push_str(k.as_ref());
//DEP:     }
//DEP:     out.push(']');
//DEP:     out
//DEP: }

use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Tracked(Vec<u32>);

impl Drop for Tracked {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

fn cond_uninit(use_heap: bool) -> usize {
    let mut stack = [1u32, 2, 3, 4];
    let vheap: Tracked;
    let slice: &[u32] = if !use_heap {
        &stack[..2]
    } else {
        vheap = Tracked(vec![10, 20, 30]);
        stack[0] = 9;
        &vheap.0
    };
    slice.iter().map(|&x| x as usize).sum()
}

enum Chain {
    Link(Box<Chain>, Tracked),
    Leaf(u32),
}

fn unwrap_chain(mut cur: Chain) -> u32 {
    while let Chain::Link(next, _t) = cur {
        cur = *next;
    }
    match cur {
        Chain::Leaf(v) => v,
        Chain::Link(_, _) => 0,
    }
}

fn consume_tracked(t: Tracked) -> usize {
    t.0.len()
}

fn local_keys(keys: impl Iterator<Item = impl AsRef<str>>) -> String {
    c55_w5_dep::keys_json(keys)
}

#[inline(never)]
fn test_u128_shifts(a: u128, b: u32, c: u128) -> (u128, u128) {
    (a.wrapping_shl(b), (0xf000_0000u128 >> c))
}

fn main() {
    DROPS.store(0, Ordering::SeqCst);
    assert_eq!(cond_uninit(false), 3);
    let d0 = DROPS.load(Ordering::SeqCst);

    DROPS.store(0, Ordering::SeqCst);
    assert_eq!(cond_uninit(true), 60);
    let d1 = DROPS.load(Ordering::SeqCst);

    DROPS.store(0, Ordering::SeqCst);
    let chain = Chain::Link(
        Box::new(Chain::Link(
            Box::new(Chain::Leaf(42)),
            Tracked(vec![1, 2]),
        )),
        Tracked(vec![3, 4]),
    );
    assert_eq!(unwrap_chain(chain), 42);
    let d2 = DROPS.load(Ordering::SeqCst);

    DROPS.store(0, Ordering::SeqCst);
    let boxed = Box::new(Tracked(vec![7, 8, 9]));
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| consume_tracked(*boxed)));
    assert_eq!(res.unwrap(), 3);
    let d3 = DROPS.load(Ordering::SeqCst);

    let k1 = local_keys(["a", "b"].into_iter());
    let k2 = c55_w5_dep::keys_json([String::from("x"), String::from("y")].into_iter());

    let (mlen, in_ok) = c55_w5_dep::format_generic::<u64>(5);
    let (_, in_no) = c55_w5_dep::format_generic::<u64>(20);
    let (shl, shr) = test_u128_shifts(4, 12, 28);
    let f: f32 = "3.25".parse().unwrap();

    println!(
        "c55-w5-ok drops={d0},{d1},{d2},{d3} keys={k1}|{k2} assoc={mlen},{in_ok},{in_no} shl={shl} shr={shr} f32={f}"
    );
}
