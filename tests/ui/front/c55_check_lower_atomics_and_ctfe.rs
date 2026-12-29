// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_check_lower_atomics_and_ctfe_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_check_lower_atomics_and_ctfe_bin" | FileCheck "%s"
// CHECK: c55-atomics-and-ctfe-ok

use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

mod defs {
    pub const HOLE_F64: f64 = 1.5;
    pub const HOLE_BITS: u64 = HOLE_F64.to_bits();
    pub const HOLE_LE: [u8; 8] = HOLE_BITS.to_le_bytes();
    pub const WORDS: usize = 130usize.div_ceil(64);

    #[derive(Copy, Clone)]
    pub struct Entry {
        pub tag: u32,
        pub val: u32,
    }

    const fn base_entry(tag: u32) -> Entry {
        Entry { tag, val: 10 }
    }

    const fn override_entry(tag: u32, val: u32) -> Entry {
        Entry { val, ..base_entry(tag) }
    }

    pub const ENTRIES: [Entry; 2] = [base_entry(1), override_entry(2, 99)];
}

fn dispatch_via_atomic_fn(x: u32) -> u32 {
    static FN: AtomicPtr<()> = AtomicPtr::new(detect as *mut ());
    fn detect(v: u32) -> u32 {
        v * 3
    }
    let ptr = FN.load(Ordering::Relaxed);
    let f: fn(u32) -> u32 = unsafe {
        #![allow(unused_unsafe)]
        std::mem::transmute(ptr)
    };
    f(x)
}

#[allow(deprecated)]
fn next_atomic_id() -> usize {
    static ID: AtomicUsize = std::sync::atomic::ATOMIC_USIZE_INIT;
    ID.fetch_add(1, Ordering::Relaxed)
}

trait MaskOps: Copy {
    fn first_off(self) -> usize;
}

#[derive(Copy, Clone)]
struct SimpleMask(u32);

impl MaskOps for SimpleMask {
    fn first_off(self) -> usize {
        self.0.trailing_zeros() as usize
    }
}

trait VecOps {
    type Mask: MaskOps;
    fn make_mask(v: u32) -> Self::Mask;
}

struct DummyVec;

impl VecOps for DummyVec {
    type Mask = SimpleMask;
    fn make_mask(v: u32) -> SimpleMask {
        SimpleMask(v)
    }
}

fn run_mask<V: VecOps>(v: u32) -> usize {
    let topos = V::Mask::first_off;
    let m = V::make_mask(v);
    topos(m)
}

fn sum_dyn_iter(it: &mut dyn Iterator<Item = (u32, bool)>) -> u32 {
    let mut total = 0u32;
    for (v, flag) in it {
        if flag {
            total += v;
        }
    }
    total
}

fn sum_exact(data: impl ExactSizeIterator<Item = u8>) -> u32 {
    let mut buf = [0u8; 4];
    for (d, b) in buf.iter_mut().zip(data) {
        *d = b;
    }
    buf.iter().copied().map(u32::from).sum()
}

fn parse_try_style(s: &str) -> Result<usize, &'static str> {
    let v: usize = match s.parse().map_err(|_| "bad") {
        Ok(val) => val,
        Err(e) => return Err(e),
    };
    Ok(v)
}

fn main() {
    assert_eq!(dispatch_via_atomic_fn(14), 42);
    assert_eq!(next_atomic_id(), 0);
    assert_eq!(next_atomic_id(), 1);
    assert_eq!(run_mask::<DummyVec>(0b1000), 3);

    let bits = 1.5f64.to_bits();
    let matched_hole = match bits {
        defs::HOLE_BITS => true,
        _ => false,
    };
    assert!(matched_hole);
    assert_eq!(defs::HOLE_LE, bits.to_le_bytes());
    assert_eq!(defs::WORDS, 3);
    assert_eq!(defs::ENTRIES[0].val, 10);
    assert_eq!(defs::ENTRIES[1].val, 99);

    let bytes_u16: Vec<u16> = "AB".bytes().map(u16::from).collect();
    assert_eq!(bytes_u16, [65u16, 66u16]);
    let slice_u16: &[u16] = &[65, 66];
    assert!(bytes_u16 == slice_u16);
    assert!(bytes_u16 == [65, 66]);
    let f = f64::from(42u32);
    assert_eq!(f, 42.0);

    let mut nested = [Some(1u32), None, Some(4u32)];
    let mut flat_sum = 0u32;
    for r in nested.iter_mut().flatten() {
        *r += 10;
        flat_sum += *r;
    }
    assert_eq!(flat_sum, 25);

    let (ks, vs): (Vec<u32>, Vec<u32>) = [1u32, 2, 3].into_iter().zip([10u32, 20, 30]).unzip();
    assert_eq!(ks, [1, 2, 3]);
    assert_eq!(vs, [10, 20, 30]);

    let mut dyn_src = [(5u32, true), (9, false), (7, true)].into_iter();
    assert_eq!(sum_dyn_iter(&mut dyn_src), 12);

    assert_eq!(sum_exact([1u8, 2, 3, 4].into_iter()), 10);

    let s = "hello";
    let sub: String = s[..2].to_string();
    assert_eq!(sub, "he");
    let to_s: fn(&str) -> String = str::to_string;
    assert_eq!(to_s("ok"), "ok");

    let pos = [10, 20, 30].iter().position(|m| Some(*m) == Some(20u32));
    assert_eq!(pos, Some(1));

    assert_eq!(parse_try_style("123"), Ok(123));

    println!("c55-atomics-and-ctfe-ok");
}
