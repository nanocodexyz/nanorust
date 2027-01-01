// RUN: rm -rf "%t" && mkdir -p "%t/src" "%t/legacy/src"
// RUN: printf '[package]\nname = "legacy"\nversion = "0.1.0"\nedition = "2015"\n' > "%t/legacy/Cargo.toml"
// RUN: sed -n '/^\/\/ LEGACY/,/^\/\/ BUILD/p' "%s" > "%t/legacy/src/lib.rs"
// RUN: printf '[package]\nname = "cli-probe"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nlegacy = { path = "legacy" }\n' > "%t/Cargo.toml"
// RUN: sed -n '/^\/\/ BUILD/,/^\/\/ MAIN/p' "%s" > "%t/build.rs"
// RUN: sed -n '/^\/\/ MAIN/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t/store" %nanorust build --manifest-path "%t/Cargo.toml" --target-dir "%t/out" --bin cli-probe -j 2
// RUN: "%t/out/debug/cli-probe" > "%t/actual" && %FileCheck "%s" < "%t/actual"
// CHECK: flags=--fast
// CHECK-NEXT: atomic=true,false,true,true
// CHECK-NEXT: signed=127,-17,17
// CHECK-NEXT: ceil=614
// CHECK-NEXT: reversed=321
// CHECK-NEXT: format=Left,Error
// CHECK-NEXT: moved=12,9
// CHECK-NEXT: index=cli
// CHECK-NEXT: table=24
// CHECK-NEXT: joined=one:two
// CHECK-NEXT: range=true,false
// CHECK-NEXT: chars=2
// CHECK-NEXT: tail=17
// CHECK-NEXT: callback=19
// CHECK-NEXT: mapped=15,18
// CHECK-NEXT: path=dir/file
// CHECK-NEXT: borrow=true
// CHECK-NEXT: kind=Empty
// CHECK-NEXT: digit=f,4

// LEGACY
mod types {
    pub type Count = u32;
}
use types as alias;
mod nested {
    pub use ::alias::Count;
    pub fn number() -> Count { 42 }
}
pub use nested::*;

// BUILD
fn main() {
    if rustversion::cfg!(all(since(1.80), not(before(1.80)), any(before(1.999), since(1.999)))) {
        println!("cargo:rustc-cfg=has_release");
    }
    if rustversion::cfg!(all(since(1.96), before(1.99))) {
        println!("cargo:rustc-cfg=old_release");
    }
}

// MAIN
use std::ffi::OsStr;
use std::sync::atomic::{AtomicBool, Ordering};

macro_rules! make_function {
    (fn $name:ident() -> $ret:ty { $($body:stmt);* }) => {
        fn $name() -> $ret { $($body);* }
    };
}
make_function! { fn tail() -> u32 { let x = 16; x + 1 } }

mod callbacks {
    pub struct Callback<T, F = fn() -> T>(pub F, std::marker::PhantomData<T>);
    impl<T, F> Callback<T, F> {
        pub const fn new(f: F) -> Self { Self(f, std::marker::PhantomData) }
    }
}

fn callback() -> u32 {
    use crate::callbacks::Callback;
    static VALUE: Callback<u32> = Callback::new(|| 19);
    (VALUE.0)()
}

struct Text<'a>(&'a str);

impl<'a, 'b> IntoIterator for &'a Text<'b> {
    type Item = char;
    type IntoIter = std::str::Chars<'b>;
    fn into_iter(self) -> Self::IntoIter { self.0.chars() }
}

fn common<'a, T: 'a>(s: &'a T) -> usize where &'a T: IntoIterator<Item = char> {
    let flags = [true, false, true];
    let mut count = 0;
    for (flag, c) in flags.iter().zip(s) {
        if *flag && c == 'a' { count += 1; }
    }
    count
}

#[cfg(target_arch = "x86_64")]
fn simd() {
    use core::arch::x86_64::*;
    unsafe {
        let mut data = [0u8; 16];
        data[15] = 9;
        let a = _mm_loadu_si128(data.as_ptr().cast());
        let b = _mm_set1_epi8(5);
        let sub = _mm_subs_epu8(a, b);
        let lanes: [u8; 16] = std::mem::transmute(sub);
        assert_eq!(lanes[0], 0);
        assert_eq!(lanes[15], 4);
        assert_eq!(_mm_testz_si128(sub, b), 0);
        assert_eq!(_mm_testz_si128(a, sub), 1);
    }
}

trait Capacity {
    fn bytes() -> usize;
}

impl Capacity for Vec<u8> {
    fn bytes() -> usize { 4 }
}

struct Slot(usize);

impl<T> std::ops::Index<Slot> for [T] {
    type Output = T;
    fn index(&self, slot: Slot) -> &T { &self[slot.0] }
}

fn lookup<T: AsRef<str>>(xs: &[T]) -> &str {
    xs[Slot(1)].as_ref()
}

mod nested {
    pub const VALUES: &[u16] = &[17, 24];
}

fn table() -> u16 {
    use crate::nested as entries;
    const TABLE: &[(&str, &[u16])] = &[("key", entries::VALUES)];
    TABLE[0].1[1]
}

type Values<'a> = std::iter::Map<std::slice::Iter<'a, u32>, fn(&u32) -> u32>;
fn triple(n: &u32) -> u32 { *n * 3 }
fn mapped(xs: &[u32]) -> Values<'_> { xs.iter().map(triple) }
fn mapped_closure(xs: &[u32]) -> Values<'_> { xs.iter().map(|n| *n * 3) }

fn legacy() -> u32 { legacy::number() }

fn borrowed(bytes: &[u8]) -> &OsStr {
    unsafe { OsStr::from_encoded_bytes_unchecked(bytes) }
}

fn negate(n: i8) -> i8 {
    n.saturating_neg()
}

fn ratio() -> u32 {
    const CEIL: u32 = {
        const fn div_ceil(lhs: u64, rhs: u64) -> u64 {
            let d = lhs / rhs;
            let r = lhs % rhs;
            if r > 0 { d + 1 } else { d }
        }
        let n = div_ceil(4292, 7) as u32;
        assert!(n == 614);
        n
    };
    CEIL
}

fn main() {
    assert!(cfg!(has_release) && !cfg!(old_release));
    assert_eq!(legacy(), 42);
    let bytes = OsStr::new("x--fast").as_encoded_bytes();
    let flag = borrowed(&bytes[1..]);
    assert_eq!(flag.as_encoded_bytes().as_ptr(), bytes[1..].as_ptr());
    println!("flags={}", flag.to_str().unwrap());
    let state = AtomicBool::new(true);
    let a = state.fetch_nand(true, Ordering::AcqRel);
    let b = state.fetch_nand(true, Ordering::SeqCst);
    let c = state.fetch_nand(false, Ordering::Relaxed);
    println!("atomic={},{},{},{}", a, b, c, state.load(Ordering::Acquire));
    println!("signed={},{},{}", negate(i8::MIN), negate(17), negate(-17));
    println!("ceil={}", ratio());
    let rev = "123".chars().rfold(0u32, |acc, c| acc * 10 + (c as u32 - 48));
    println!("reversed={}", rev);
    println!("format={:?},{:?}", std::fmt::Alignment::Left, std::fmt::Error);
    let mut current = Some(12u32);
    let ptr = &mut current as *mut Option<u32>;
    let moved = unsafe { ptr.replace(None) };
    let empty = unsafe { std::ptr::replace(ptr, Some(9)) };
    assert!(empty.is_none());
    println!("moved={},{}", moved.unwrap(), current.unwrap());
    println!("index={}", lookup(&["skip", "cli"]));
    println!("table={}", table());
    use std::borrow::Cow;
    use std::ops::{Bound, RangeBounds};
    let words = [Cow::Borrowed("one"), Cow::Owned(String::from("two"))];
    println!("joined={}", words.join(":"));
    let bounds = (Bound::Included(-2i64), Bound::Excluded(4i64));
    assert!(matches!(bounds.start_bound().cloned(), Bound::Included(-2)));
    assert!(matches!(bounds.end_bound().cloned(), Bound::Excluded(4)));
    println!("range={},{}", bounds.contains(&-2i64), bounds.contains(&4i64));
    println!("chars={}", common(&Text("aba")));
    println!("tail={}", tail());
    println!("callback={}", callback());
    println!("mapped={},{}", mapped(&[5]).next().unwrap(), mapped_closure(&[6]).next().unwrap());
    let path: std::path::PathBuf = "dir/file".parse().unwrap();
    println!("path={}", path.to_str().unwrap());
    let a = std::rc::Rc::new(std::cell::RefCell::new(vec![1u32]));
    let b = std::rc::Rc::new(std::cell::RefCell::new(vec![2u32]));
    assert!(matches!(a.partial_cmp(&b), Some(std::cmp::Ordering::Less)));
    println!("borrow={}", matches!(a.cmp(&b), std::cmp::Ordering::Less));
    a.borrow_mut().push(3);
    let cell = std::cell::Cell::new(Some(42u32));
    assert_eq!(unsafe { (*cell.as_ptr()).take() }, Some(42));
    assert!(cell.get().is_none());
    let kind = std::num::IntErrorKind::Empty;
    let copy = kind.clone();
    assert_eq!(copy, kind);
    unsafe { std::hint::assert_unchecked(*a.borrow().first().unwrap() == 1); }
    println!("kind={:?}", copy);
    assert!(char::from_digit(16, 16).is_none());
    assert_eq!(char::from_digit(7, 10), Some('7'));
    println!("digit={},{}", char::from_digit(15, 16).unwrap(), Vec::bytes());
    #[cfg(target_arch = "x86_64")]
    simd();
}
