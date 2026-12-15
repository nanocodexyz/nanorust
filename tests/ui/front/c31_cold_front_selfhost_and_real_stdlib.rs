// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c31_cold_front_selfhost_and_real_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c31_cold_front_selfhost_and_real_stdlib"

use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::hash::{BuildHasherDefault, Hasher};
use std::num::NonZeroU32;

#[derive(Default)]
struct SimpleHasher(u64);

impl Hasher for SimpleHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(31).wrapping_add(b as u64);
        }
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;
use std::sync::mpsc;

const EXPLORATION: f64 = std::f64::consts::SQRT_2;
const PI32: f32 = std::f32::consts::PI;

trait ParseVal: Sized {
    fn parse_val(n: i32) -> Self;
}

impl ParseVal for i32 {
    fn parse_val(n: i32) -> Self {
        n * 3 + 1
    }
}

fn call_param_assoc<T: ParseVal>(n: i32) -> T {
    T::parse_val(n)
}

struct SmallSeq {
    cur: u32,
    end: u32,
}

impl Iterator for SmallSeq {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.cur < self.end {
            let v = self.cur;
            self.cur += 1;
            Some(v)
        } else {
            None
        }
    }
}

impl DoubleEndedIterator for SmallSeq {
    fn next_back(&mut self) -> Option<u32> {
        if self.cur < self.end {
            self.end -= 1;
            Some(self.end)
        } else {
            None
        }
    }
}

fn main() {
    assert!(EXPLORATION > 1.4142 && EXPLORATION < 1.4143);
    assert!(PI32 > 3.1415 && PI32 < 3.1417);
    assert_eq!(call_param_assoc::<i32>(10), 31);

    let mut s = String::from("hello");
    s += " ";
    let s2 = s + "world";
    assert_eq!(s2.as_str(), "hello world");

    let e1: Box<dyn Error + Send + Sync> = "bad input".into();
    assert_eq!(e1.to_string().as_str(), "bad input");
    let e2: Box<dyn Error + Send + Sync> = String::from("owned err").into();
    assert_eq!(e2.to_string().as_str(), "owned err");

    let (tx, rx) = mpsc::channel::<i32>();
    let tx2 = tx.clone();
    let handle = std::thread::spawn(move || {
        tx2.send(10).unwrap();
        tx2.send(20).unwrap();
    });
    tx.send(5).unwrap();
    drop(tx);
    let mut sum = 0;
    while let Ok(v) = rx.recv() {
        sum += v;
    }
    handle.join().unwrap();
    assert_eq!(sum, 35);

    let mut cmd = Command::new("/bin/echo");
    cmd.arg("alpha").args(&["beta", "gamma"]).env("C31_TEST_ENV", "ok").current_dir("/tmp");
    let out = cmd.output().unwrap();
    let out_s = std::str::from_utf8(&out.stdout).unwrap();
    assert!(out_s.starts_with("alpha beta gamma"));

    let mut bm = BTreeMap::new();
    bm.insert(1u32, String::from("one"));
    bm.insert(2u32, String::from("two"));
    let kv = bm.get_key_value(&2u32).unwrap();
    assert_eq!(*kv.0, 2);
    assert_eq!(kv.1.as_str(), "two");
    let vals: Vec<String> = bm.into_values().collect();
    assert_eq!(vals.len(), 2); assert_eq!(vals[0].as_str(), "one"); assert_eq!(vals[1].as_str(), "two");

    let mut hs: HashSet<u32, BuildHasherDefault<SimpleHasher>> = HashSet::with_hasher(BuildHasherDefault::default());
    hs.insert(7);
    hs.insert(9);
    let hs2 = hs.clone();
    hs.clear();
    assert!(hs.is_empty());
    assert_eq!(hs2.len(), 2);

    let mut hm: HashMap<Box<str>, i32, BuildHasherDefault<SimpleHasher>> = HashMap::with_hasher(BuildHasherDefault::default());
    let k1: Box<str> = "foo".into();
    let k1_copy = k1.clone();
    hm.insert(k1, 10);
    assert_eq!(*hm.get("foo").unwrap(), 10);
    hm.entry(k1_copy).and_modify(|v| *v += 5).or_insert(0);
    assert_eq!(*hm.get("foo").unwrap(), 15);
    let drained: Vec<(Box<str>, i32)> = hm.drain().collect();
    assert_eq!(drained.len(), 1);
    assert_eq!(drained[0].1, 15);
    assert!(hm.is_empty());

    let z1 = Some(1u32).zip(Some(2u32)).unwrap(); assert_eq!(z1.0, 1); assert_eq!(z1.1, 2);
    assert!(Some(1u32).zip(None::<u32>).is_none());
    let opt_v: Vec<&u32> = Some(42u32).iter().collect();
    assert_eq!(opt_v.len(), 1); assert_eq!(*opt_v[0], 42);
    let res_ok: Result<u32, &str> = Ok(99);
    let res_v: Vec<u32> = res_ok.into_iter().collect();
    assert_eq!(res_v.len(), 1); assert_eq!(res_v[0], 99);

    let ci: Vec<(usize, char)> = "aβc".char_indices().collect();
    assert_eq!(ci.len(), 3); assert_eq!(ci[0].0, 0); assert_eq!(ci[0].1, 'a'); assert_eq!(ci[1].0, 1); assert_eq!(ci[1].1, 'β'); assert_eq!(ci[2].0, 3); assert_eq!(ci[2].1, 'c');
    let mut chs = "abc".chars();
    assert_eq!(chs.next_back().unwrap(), 'c');
    assert_eq!(chs.count(), 2);

    let rparts: Vec<&str> = "a::b::c".rsplit("::").collect();
    assert_eq!(rparts.len(), 3); assert_eq!(rparts[0], "c"); assert_eq!(rparts[1], "b"); assert_eq!(rparts[2], "a");

    let seq_enum: Vec<(usize, u32)> = SmallSeq { cur: 10, end: 13 }.enumerate().collect();
    assert_eq!(seq_enum.len(), 3); assert_eq!(seq_enum[0].0, 0); assert_eq!(seq_enum[0].1, 10); assert_eq!(seq_enum[2].0, 2); assert_eq!(seq_enum[2].1, 12);
    let seq_rev: Vec<u32> = SmallSeq { cur: 1, end: 4 }.rev().collect();
    assert_eq!(seq_rev.len(), 3); assert_eq!(seq_rev[0], 3); assert_eq!(seq_rev[2], 1);

    let arr = [10u32, 20, 30, 40];
    let arr_sl = arr.as_slice(); assert_eq!(arr_sl.len(), 4); assert_eq!(arr_sl[0], 10); assert_eq!(arr_sl[3], 40);
    let found_back = arr.iter().rfind(|x| **x < 35);
    assert_eq!(*found_back.unwrap(), 30);

    let v = vec![3u32, 9, 4];
    let v_sl = v.as_slice(); assert_eq!(v_sl.len(), 3); assert_eq!(v_sl[1], 9);
    assert_eq!(v.iter().copied().max().unwrap(), 9);
    assert_eq!(v.iter().copied().min().unwrap(), 3);
    let mut it = v.iter().copied();
    assert_eq!(it.by_ref().next().unwrap(), 3);
    assert_eq!(it.by_ref().next().unwrap(), 9);
    assert_eq!(it.count(), 1);

    let single = std::slice::from_ref(&arr[1]);
    assert_eq!(single.len(), 1); assert_eq!(single[0], 20);
    let nz: NonZeroU32 = unsafe { std::mem::transmute(7u32) }; assert_eq!(nz.get(), 7);

    let b1 = Box::new(123u32);
    let b2 = Box::new(123u32);
    assert!(PartialEq::eq(&b1, &b2));
    assert_eq!(*b1, 123);

    let mut rc1: Rc<Vec<u32>> = Rc::default();
    Rc::make_mut(&mut rc1).push(5);
    let rc2 = rc1.clone();
    Rc::make_mut(&mut rc1).push(6);
    assert_eq!(rc2.len(), 1); assert_eq!(rc2[0], 5);
    assert_eq!(rc1.len(), 2); assert_eq!(rc1[1], 6);

    let pb = PathBuf::from("/tmp/alpha/beta");
    let os: OsString = "gamma".into();
    assert!(pb.starts_with(Path::new("/tmp/alpha")));
    let rel = pb.strip_prefix(Path::new("/tmp/alpha")).unwrap();
    assert!(rel.starts_with(Path::new("beta")));
    assert_eq!(os.as_encoded_bytes().len(), 5);

    let mut wbuf = String::new();
    write!(&mut wbuf, "n={}", 42).unwrap();
    assert_eq!(wbuf.as_str(), "n=42");

    let pat = String::from("world");
    assert_eq!("hello world".replace(&pat, "rust").as_str(), "hello rust");
}
