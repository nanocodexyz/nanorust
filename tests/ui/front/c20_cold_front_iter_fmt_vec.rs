// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c20_cold_front_iter_fmt_vec"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c20_cold_front_iter_fmt_vec"

use core::cell::Cell;
use core::fmt::{self, Display, Write};
use std::collections::BinaryHeap;

struct DropItem<'a> {
    id: u32,
    drops: &'a Cell<u32>,
    drop_sum: &'a Cell<u32>,
}

impl<'a> Drop for DropItem<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
        self.drop_sum.set(self.drop_sum.get() + self.id);
    }
}

fn triple(x: u32) -> u32 {
    x * 3
}

struct Tag(u32);

struct PairDisp<'a> {
    n: u32,
    s: &'a str,
}

impl<'a> Display for PairDisp<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "pair({}:{})", self.n, self.s)
    }
}

fn eq_u32(a: &[u32], b: &[u32]) -> bool {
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
    let base: Vec<u32> = vec![1, 2, 3, 4];
    let doubled: Vec<u32> = base.iter().map(|x| *x * 2).collect();
    assert!(eq_u32(&doubled, &[2, 4, 6, 8]));

    let fptr: fn(u32) -> u32 = triple;
    let tripled: Vec<u32> = (1u32..5u32).map(fptr).collect();
    assert!(eq_u32(&tripled, &[3, 6, 9, 12]));

    let tagged: Vec<Tag> = (10u32..13u32).map(Tag).collect();
    assert!(tagged.len() == 3);
    assert!(tagged[0].0 == 10);
    assert!(tagged[2].0 == 12);

    let mut enum_sum = 0u32;
    for (idx, val) in (5u32..9u32).map(|x| x + 1).enumerate() {
        enum_sum += (idx as u32) * 100 + val;
    }
    assert!(enum_sum == (0 + 6) + (100 + 7) + (200 + 8) + (300 + 9));

    let head = [10u32, 20];
    let chained: Vec<u32> = head.iter().map(|x| *x).chain(core::iter::once(30u32)).collect();
    assert!(eq_u32(&chained, &[10, 20, 30]));

    let empty_slice: &[u32] = &[];
    assert!(empty_slice.split_first().is_none());
    assert!(empty_slice.split_last().is_none());
    let arr = [10u32, 20, 30, 40];
    let (first, rest) = arr.split_first().unwrap();
    assert!(*first == 10);
    assert!(eq_u32(rest, &[20, 30, 40]));
    let (last, init) = arr.split_last().unwrap();
    assert!(*last == 40);
    assert!(eq_u32(init, &[10, 20, 30]));

    let mut marr = [1u32, 2, 3];
    if let Some((f, r)) = marr.split_first_mut() {
        *f = 10;
        r[1] = 30;
    }
    if let Some((l, i)) = marr.split_last_mut() {
        *l += 5;
        i[1] = 20;
    }
    assert!(eq_u32(&marr, &[10, 20, 35]));

    let mut v = vec![10u32, 30, 50];
    v.insert(0, 5);
    v.insert(2, 20);
    v.insert(v.len(), 60);
    assert!(eq_u32(&v, &[5, 10, 20, 30, 50, 60]));

    v.swap(1, 4);
    assert!(eq_u32(&v, &[5, 50, 20, 30, 10, 60]));
    v.swap(1, 4);
    v.swap(2, 2);
    assert!(eq_u32(&v, &[5, 10, 20, 30, 50, 60]));

    assert!(matches!(v.binary_search(&5), Ok(0)));
    assert!(matches!(v.binary_search(&30), Ok(3)));
    assert!(matches!(v.binary_search(&60), Ok(5)));
    assert!(matches!(v.binary_search(&1), Err(0)));
    assert!(matches!(v.binary_search(&25), Err(3)));
    assert!(matches!(v.binary_search(&99), Err(6)));
    assert!(matches!(empty_slice.binary_search(&1), Err(0)));

    let mut rv = vec![1u32, 2, 3, 4, 5, 6];
    rv.retain(|x| *x % 2 == 0);
    assert!(eq_u32(&rv, &[2, 4, 6]));

    let drops = Cell::new(0u32);
    let drop_sum = Cell::new(0u32);
    {
        let mut dv = Vec::new();
        for i in 1u32..=6u32 {
            dv.push(DropItem { id: i, drops: &drops, drop_sum: &drop_sum });
        }
        {
            let mut dr = dv.drain(1usize..5usize);
            let first_drained = dr.next().unwrap();
            assert!(first_drained.id == 2);
            drop(first_drained);
            assert!(drops.get() == 1);
            assert!(drop_sum.get() == 2);
        }
        assert!(drops.get() == 4);
        assert!(drop_sum.get() == 2 + 3 + 4 + 5);
        assert!(dv.len() == 2);
        assert!(dv[0].id == 1);
        assert!(dv[1].id == 6);
        let rest_ids: Vec<u32> = dv.drain(..).map(|d| d.id).collect();
        assert!(eq_u32(&rest_ids, &[1, 6]));
        assert!(dv.len() == 0);
        assert!(drops.get() == 6);
        assert!(drop_sum.get() == 21);
    }

    let heap: BinaryHeap<u32> = BinaryHeap::new();
    drop(heap);

    let mut out = String::new();
    let num = 42u32;
    let num_ref = &num;
    let word = "hello";
    let word_ref = &word;
    let owned = String::from("world");
    let pd = PairDisp { n: 7, s: "ok" };
    write!(&mut out, "n={} x={:02x} w={} o={} p={}", num_ref, 0xau32, word_ref, owned, pd).unwrap();
    assert!(eq_bytes(out.as_bytes(), b"n=42 x=0a w=hello o=world p=pair(7:ok)"));

    let mut u8out = String::new();
    let sym = "αβ";
    write!(&mut u8out, "{}-{:?}", sym, owned).unwrap();
    assert!(eq_bytes(u8out.as_bytes(), "αβ-\"world\"".as_bytes()));
}

