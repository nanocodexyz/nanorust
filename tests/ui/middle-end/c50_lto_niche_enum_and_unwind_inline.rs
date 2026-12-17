// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: cmp "%t.o0.out" "%t.o3.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C lto=thin -C codegen-units=4 %backend -o "%t.thin" "%s"
// RUN: "%t.thin" > "%t.thin.out"
// RUN: cmp "%t.o0.out" "%t.thin.out"
// RUN: %FileCheck "%s" < "%t.thin.out"
// CHECK: c50_lto_ok

use std::cell::RefCell;
use std::cmp::Ordering;
use std::hint::black_box;
use std::mem::MaybeUninit;
use std::num::NonZeroU32;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::{NonNull, copy, copy_nonoverlapping, write_bytes};

#[derive(Clone, Copy)]
enum MultiNiche {
    A(NonZeroU32),
    B,
    C,
    D,
}

#[inline(never)]
fn exercise_niche_and_enum_vars(xs: &[u32]) -> u64 {
    let mut acc = 0u64;
    for (idx, &v) in xs.iter().enumerate() {
        let opt_ref: Option<&u32> = if (v & 1) == 0 { Some(&xs[idx]) } else { None };
        let opt_nz: Option<NonZeroU32> = NonZeroU32::new(v);
        let opt_bool: Option<bool> = match v & 3 {
            0 => None,
            1 => Some(false),
            _ => Some(true),
        };
        let opt_ord: Option<Ordering> = match v % 4 {
            0 => None,
            1 => Some(Ordering::Less),
            2 => Some(Ordering::Equal),
            _ => Some(Ordering::Greater),
        };
        let opt_u64: Option<u64> = if (v & 2) != 0 {
            Some(u64::from(v) * 17 + idx as u64)
        } else {
            None
        };
        let res: Result<u64, u32> = if (v & 4) != 0 {
            Ok(u64::from(v) ^ 0x55aa_1234)
        } else {
            Err(v.wrapping_add(7))
        };
        let mn = match v % 4 {
            0 => NonZeroU32::new(v | 1).map_or(MultiNiche::B, MultiNiche::A),
            1 => MultiNiche::B,
            2 => MultiNiche::C,
            _ => MultiNiche::D,
        };
        if let Some(r) = opt_ref {
            acc = acc.wrapping_add(u64::from(*r));
        }
        if let Some(nz) = opt_nz {
            acc = acc.wrapping_mul(31).wrapping_add(u64::from(nz.get()));
        }
        match opt_bool {
            None => acc ^= 1,
            Some(false) => acc ^= 3,
            Some(true) => acc ^= 7,
        }
        match opt_ord {
            None => acc = acc.wrapping_add(11),
            Some(Ordering::Less) => acc = acc.wrapping_add(13),
            Some(Ordering::Equal) => acc = acc.wrapping_add(17),
            Some(Ordering::Greater) => acc = acc.wrapping_add(19),
        }
        if let Some(x) = opt_u64 {
            acc = acc.wrapping_add(x);
        }
        match res {
            Ok(x) => acc = acc.wrapping_add(x),
            Err(e) => acc = acc.wrapping_sub(u64::from(e)),
        }
        match mn {
            MultiNiche::A(n) => acc = acc.wrapping_add(u64::from(n.get()) * 3),
            MultiNiche::B => acc = acc.wrapping_add(5),
            MultiNiche::C => acc = acc.wrapping_add(9),
            MultiNiche::D => acc = acc.wrapping_add(15),
        }
        let nn: Option<NonNull<u32>> = if v > 5 {
            NonNull::new(xs.as_ptr().cast_mut())
        } else {
            None
        };
        if nn.is_some() {
            acc = acc.rotate_left(1) ^ 0x1357;
        }
    }
    acc
}

#[derive(Clone, Copy)]
#[repr(C)]
struct WideBlock {
    limbs: [u64; 8],
}

#[inline(never)]
fn exercise_wide_copy_and_zero(seed: u64) -> u64 {
    let mut z = MaybeUninit::<WideBlock>::uninit();
    unsafe {
        write_bytes(z.as_mut_ptr(), 0, 1);
    }
    let mut a = unsafe { z.assume_init() };
    for i in 0..8 {
        a.limbs[i] = seed.wrapping_add((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    }
    let b = black_box(a);
    let mut c = WideBlock { limbs: [0u64; 8] };
    unsafe {
        copy_nonoverlapping(b.limbs.as_ptr(), c.limbs.as_mut_ptr(), 8);
    }
    let mut addr_src = [0u8; 20];
    let mut addr_dst = [0u8; 20];
    for i in 0..20 {
        addr_src[i] = (seed.wrapping_add(i as u64 * 13) & 0xff) as u8;
    }
    unsafe {
        copy_nonoverlapping(addr_src.as_ptr(), addr_dst.as_mut_ptr(), 20);
        copy(addr_dst.as_ptr(), addr_dst.as_mut_ptr().add(4), 16);
    }
    let mut buf24 = [0u8; 24];
    unsafe {
        write_bytes(buf24.as_mut_ptr(), 0x5a, 24);
    }
    let mut out = 0u64;
    for limb in c.limbs {
        out = out.wrapping_add(limb);
    }
    for byte in addr_dst {
        out = out.wrapping_mul(131).wrapping_add(u64::from(byte));
    }
    for byte in buf24 {
        out ^= u64::from(byte);
    }
    out
}

struct Guard<'a> {
    tag: u32,
    log: &'a RefCell<Vec<u32>>,
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.log.borrow_mut().push(self.tag);
    }
}

#[inline]
fn inner_with_drop(log: &RefCell<Vec<u32>>, trigger: bool) -> u64 {
    let _g1 = Guard { tag: 10, log };
    if trigger {
        panic!("inner panic");
    }
    42
}

#[inline(never)]
fn outer_with_drop(log: &RefCell<Vec<u32>>, trigger: bool) -> u64 {
    let _g0 = Guard { tag: 20, log };
    let v = inner_with_drop(log, trigger);
    v + 1
}

fn main() {
    let data: Vec<u32> = (0u32..64).map(|i| i.wrapping_mul(2654435761) ^ (i << 3)).collect();
    let h1 = exercise_niche_and_enum_vars(black_box(&data));
    let h2 = exercise_wide_copy_and_zero(black_box(0xdead_beef_cafe_babe));

    let log = RefCell::new(Vec::new());
    let ok_val = outer_with_drop(&log, black_box(false));
    let ok_log = log.borrow().clone();
    log.borrow_mut().clear();

    let res = catch_unwind(AssertUnwindSafe(|| outer_with_drop(&log, black_box(true))));
    assert!(res.is_err());
    let panic_log = log.borrow().clone();
    assert_eq!(ok_val, 43);
    assert_eq!(ok_log, vec![10, 20]);
    assert_eq!(panic_log, vec![10, 20]);

    println!("h1={h1} h2={h2} ok={ok_log:?} panic={panic_log:?}");
    println!("c50_lto_ok");
}
