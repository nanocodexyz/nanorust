// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c42_w3"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c42_cf_w3_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc42_cf_w3_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc42_cf_w3_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc42_cf_w3_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4"; cmp "$r1" "$r2"; cmp "$r1" "$r4"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c42_cf_w3_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c42_cf_w3_bin" | FileCheck "%s"
// CHECK: c42-front-wave3-ok

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt;
use std::ops::Deref;
use std::path::Path;

#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SmallIdx(u32);

impl SmallIdx {
    pub const SIZE: usize = core::mem::size_of::<SmallIdx>();
    pub const ZERO: SmallIdx = SmallIdx::new_unchecked(0);
    pub const LIMIT: SmallIdx = SmallIdx::new_unchecked(16);

    pub const fn new_unchecked(v: u32) -> SmallIdx {
        SmallIdx(v)
    }

    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

pub const DOUBLE_LIMIT: u32 = SmallIdx::LIMIT.as_u32() * 2;

#[repr(transparent)]
pub struct BytesView {
    bytes: [u8],
}

impl BytesView {
    pub fn new(b: &[u8]) -> &BytesView {
        unsafe { &*(b as *const [u8] as *const BytesView) }
    }
}

impl Deref for BytesView {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

pub trait ByteExt {
    fn as_view(&self) -> &BytesView;
}

impl ByteExt for [u8] {
    fn as_view(&self) -> &BytesView {
        BytesView::new(self)
    }
}

struct Wrapper(u32);

impl fmt::Display for Wrapper {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

fn check_as_ref<S: AsRef<str>>(s: &S) -> usize {
    s.as_ref().len()
}

fn call_boxed_cmp(cmp: &mut Box<dyn FnMut(i32, i32) -> i32>, a: i32, b: i32) -> i32 {
    cmp(a, b)
}

fn match_archive_magic(tag: &[u8]) -> u32 {
    match tag {
        b"__.SYMDEF" => 1,
        b"//" => 2,
        _ => 3,
    }
}

fn move_droppable_pattern(res: Result<(String, Vec<u8>), String>) -> usize {
    let Ok((s, v)) = res else {
        return 0;
    };
    s.len() + v.len()
}

fn take_opt_none(x: Option<String>) -> usize {
    match x {
        None => 0,
        Some(s) => s.len(),
    }
}

pub fn verify_all() {
    assert_eq!(SmallIdx::SIZE, 4);
    assert_eq!(SmallIdx::ZERO.as_u32(), 0);
    assert_eq!(DOUBLE_LIMIT, 32);

    let unsized_slice: &[u8] = b"hello" as &[u8];
    assert_eq!(unsized_slice.len(), 5);
    let inferred: u64 = 42u32 as _;
    assert_eq!(inferred, 42u64);

    assert_eq!(match_archive_magic(b"__.SYMDEF"), 1);
    assert_eq!(match_archive_magic(b"//"), 2);
    assert_eq!(match_archive_magic(b"other"), 3);

    let v = BytesView::new(b"abcdef");
    assert_eq!(v.len(), 6);
    assert_eq!(v[0], b'a');
    let empty_v = [].as_view();
    assert_eq!(empty_v.len(), 0);

    let p1 = Path::new("/tmp/a");
    let p2 = Path::new("/tmp/b");
    let opt1: Option<&Path> = Some(p1);
    assert!(opt1 == Some(p1));
    assert!(opt1 != Some(p2));
    assert_eq!(OsStr::new("tempo").len(), 5);

    let cow_bytes: Cow<'_, [u8]> = Cow::Borrowed(b"xyz");
    assert_eq!(cow_bytes.len(), 3);
    let cow_owned: Cow<'_, [u8]> = Cow::Owned(vec![1u8, 2, 3, 4]);
    assert_eq!(cow_owned.len(), 4);
    let cow_str: Cow<'_, str> = Cow::Borrowed("borrowed");
    assert_eq!(cow_str.to_string().len(), 8);

    assert_eq!(move_droppable_pattern(Ok((String::from("ab"), vec![1, 2, 3]))), 5);
    assert_eq!(move_droppable_pattern(Err(String::from("err"))), 0);
    assert_eq!(take_opt_none(None), 0);
    assert_eq!(take_opt_none(Some(String::from("ok"))), 2);

    let mut bmap: BTreeMap<u32, u32> = BTreeMap::new();
    bmap.entry(1).or_insert(10);
    bmap.entry(2).or_default();
    bmap.entry(3).or_insert_with(|| 30);
    bmap.extend(vec![(4u32, 40u32)].into_iter());
    let mut sum = 0u32;
    for (k, val) in bmap {
        sum += k + val;
    }
    assert_eq!(sum, 90);

    let mut bset: BTreeSet<u32> = BTreeSet::new();
    bset.extend(vec![10u32, 20u32].into_iter());
    assert_eq!(bset.len(), 2);

    let mut items = vec![1u32, 2, 3, 4];
    let _removed: Vec<u32> = items.splice(1usize..3usize, vec![9u32]).collect();
    assert_eq!(items.len(), 3);

    let s = String::from("hello!");
    assert_eq!(check_as_ref(&s), 6);

    let mut boxed: Box<dyn FnMut(i32, i32) -> i32> = Box::new(|a, b| a + b);
    assert_eq!(call_boxed_cmp(&mut boxed, 17, 25), 42);

    let w = Wrapper(77);
    let rendered = format!("{w}");
    assert!(rendered.as_bytes() == b"77");

    println!("c42-front-wave3-ok");
}
