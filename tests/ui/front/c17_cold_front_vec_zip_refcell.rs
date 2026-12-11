// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c17_cold_front_vec_zip_refcell"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c17_cold_front_vec_zip_refcell"

use core::cell::{Cell, RefCell};
use core::mem::MaybeUninit;

struct DropCount<'a> {
    id: u32,
    drops: &'a Cell<u32>,
}

impl<'a> Clone for DropCount<'a> {
    fn clone(&self) -> Self {
        Self {
            id: self.id,
            drops: self.drops,
        }
    }
}

impl<'a> Drop for DropCount<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn main() {
    let s: &str = "alpha::beta";
    let owned = s.to_string();
    assert!(eq_bytes(owned.as_bytes(), b"alpha::beta"));
    let p = s.strip_prefix("alpha::").unwrap();
    assert!(eq_bytes(p.as_bytes(), b"beta"));
    assert!(s.strip_prefix("nope").is_none());
    let sf = s.strip_suffix("::beta").unwrap();
    assert!(eq_bytes(sf.as_bytes(), b"alpha"));
    let (lhs, rhs) = s.split_once("::").unwrap();
    assert!(eq_bytes(lhs.as_bytes(), b"alpha"));
    assert!(eq_bytes(rhs.as_bytes(), b"beta"));
    assert!(s.split_once("zzz").is_none());

    let mut v: Vec<u32> = Vec::with_capacity(8);
    v.extend([10, 20, 30]);
    let mut v2 = Vec::new();
    v2.push(40);
    v2.push(50);
    v.extend(v2);
    let extra = [60u32, 70u32];
    v.extend(&extra[..]);
    assert_eq!(v.len(), 7);
    assert_eq!(v.remove(1), 20);
    assert_eq!(v.len(), 6);
    assert_eq!(v[1], 30);
    assert!(v.contains(&50));
    assert!(!v.contains(&99));

    v.resize(9, 7);
    assert_eq!(v.len(), 9);
    assert_eq!(v[6], 7);
    assert_eq!(v[8], 7);
    v.resize(4, 1);
    assert_eq!(v.len(), 4);

    let mut dst = [0u32; 4];
    dst.copy_from_slice(&v[..]);
    assert_eq!(dst[0], 10);
    assert_eq!(dst[3], 50);
    dst.fill(42);
    assert_eq!(dst[0], 42);
    assert_eq!(dst[3], 42);

    let drops = Cell::new(0u32);
    {
        let mut dv: Vec<DropCount<'_>> = Vec::new();
        dv.resize(3, DropCount { id: 5, drops: &drops });
        assert_eq!(dv.len(), 3);
        assert_eq!(drops.get(), 0);
        dv.resize(1, DropCount { id: 9, drops: &drops });
        assert_eq!(dv.len(), 1);
        assert_eq!(drops.get(), 3);
        dv.fill(DropCount { id: 8, drops: &drops });
        assert_eq!(drops.get(), 4);
    }
    assert_eq!(drops.get(), 5);

    let a = [1u32, 2, 3, 4];
    let b = [10u32, 20, 30];
    let mut sum = 0u32;
    for (x, y) in a.iter().zip(&b) {
        sum += *x * *y;
    }
    assert_eq!(sum, 140);

    let c = [100u32, 200, 300];
    let mut nested = 0u32;
    for (idx, ((x, y), z)) in a.iter().zip(&b).zip(&c).enumerate() {
        nested += (idx as u32 + 1) * (*x + *y + *z);
    }
    assert_eq!(nested, 1 * 111 + 2 * 222 + 3 * 333);

    let mut rsum = 0usize;
    for (i, x) in (0usize..3).zip(&a) {
        rsum += i + (*x as usize);
    }
    assert_eq!(rsum, 9);

    let cell = RefCell::new(10u32);
    {
        let r1 = cell.borrow();
        let r2 = cell.borrow();
        assert_eq!(*r1 + *r2, 20);
    }
    {
        let mut m = cell.borrow_mut();
        *m += 5;
    }
    assert_eq!(*cell.borrow(), 15);

    assert_eq!(true.then_some(7u32).unwrap(), 7);
    assert!(false.then_some(7u32).is_none());
    let nested_opt: Option<Option<u32>> = Some(Some(11));
    assert_eq!(nested_opt.flatten().unwrap(), 11);
    let none_opt: Option<Option<u32>> = None;
    assert!(none_opt.flatten().is_none());

    let mu = MaybeUninit::new(123u32);
    let mu_ref = unsafe { mu.assume_init_ref() };
    assert_eq!(*mu_ref, 123);

    let mut buf = [0u8; 4];
    let src_b = [1u8, 2, 3, 4];
    unsafe {
        core::ptr::copy_nonoverlapping(src_b.as_ptr(), buf.as_mut_ptr(), 4);
        let sl = core::slice::from_raw_parts(buf.as_ptr(), 4);
        assert!(eq_bytes(sl, &[1, 2, 3, 4]));
    }
}
