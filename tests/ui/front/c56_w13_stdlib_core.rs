// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w13_stdlib_core_bin"\nversion = "0.1.0"\nedition = "2021"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w13_stdlib_core_bin" | FileCheck "%s"
// CHECK: c56-euclid-ok
// CHECK: c56-str-ok
// CHECK: c56-cow-ok
// CHECK: c56-fd-ok

use std::borrow::Cow;
use std::cell::Cell;
use std::os::fd::{AsRawFd, BorrowedFd};
use std::path::Path;

#[inline(never)]
fn id<T>(x: T) -> T {
    x
}

#[derive(Clone, PartialEq, Debug)]
struct Pointer {
    tokens: Vec<u8>,
}

fn clone_owned_bytes(bytes: &[u8]) -> Vec<u8> {
    let owned = bytes.to_owned();
    let again: <[u8] as ToOwned>::Owned = owned.clone();
    again
}

fn clone_owned_str(text: &str) -> String {
    let owned = text.to_owned();
    let again: <str as ToOwned>::Owned = owned.clone();
    again
}

fn dup_owned<T: ?Sized + ToOwned>(value: &T::Owned) -> T::Owned
where
    T::Owned: Clone,
{
    value.clone()
}

fn pointer_to_owned(value: &Pointer) -> Pointer {
    value.to_owned()
}

fn euclid() {
    assert_eq!(id(7i32).checked_div_euclid(id(-2)), Some(-3));
    assert_eq!(id(-7i32).checked_div_euclid(id(2)), Some(-4));
    assert_eq!(id(-7i32).checked_div_euclid(id(-2)), Some(4));
    assert_eq!(id(7i32).checked_div_euclid(id(2)), Some(3));
    assert_eq!(id(7i32).checked_rem_euclid(id(-2)), Some(1));
    assert_eq!(id(-7i32).checked_rem_euclid(id(2)), Some(1));
    assert_eq!(id(-7i32).checked_rem_euclid(id(-2)), Some(1));
    assert_eq!(id(7i32).checked_rem_euclid(id(2)), Some(1));
    assert_eq!(id(-8i32).checked_rem_euclid(id(2)), Some(0));
    assert_eq!(id(5i32).checked_div_euclid(id(0)), None);
    assert_eq!(id(5i32).checked_rem_euclid(id(0)), None);
    assert_eq!(id(i32::MIN).checked_div_euclid(id(-1)), None);
    assert_eq!(id(i32::MIN).checked_rem_euclid(id(-1)), None);
    assert_eq!(id(i32::MIN).checked_rem_euclid(id(2)), Some(0));
    assert_eq!(id(i32::MIN).checked_div_euclid(id(1)), Some(i32::MIN));
    assert_eq!(id(i8::MIN).checked_div_euclid(id(-1)), None);
    assert_eq!(id(i8::MIN).checked_rem_euclid(id(-1)), None);
    assert_eq!(id(-100i8).checked_div_euclid(id(7)), Some(-15));
    assert_eq!(id(-100i8).checked_rem_euclid(id(7)), Some(5));
    assert_eq!(id(i16::MIN).checked_div_euclid(id(-1)), None);
    assert_eq!(id(-5i16).checked_rem_euclid(id(3)), Some(1));
    assert_eq!(id(i64::MIN).checked_div_euclid(id(-1)), None);
    assert_eq!(id(-9i64).checked_div_euclid(id(4)), Some(-3));
    assert_eq!(id(-9i64).checked_rem_euclid(id(4)), Some(3));
    assert_eq!(id(i128::MIN).checked_rem_euclid(id(-1)), None);
    assert_eq!(id(-9i128).checked_rem_euclid(id(-4)), Some(3));
    assert_eq!(id(-9i128).checked_div_euclid(id(-4)), Some(3));
    assert_eq!(id(isize::MIN).checked_div_euclid(id(-1)), None);
    assert_eq!(id(-3isize).checked_rem_euclid(id(5)), Some(2));
    assert_eq!(id(200u8).checked_div_euclid(id(7)), Some(28));
    assert_eq!(id(200u8).checked_rem_euclid(id(7)), Some(4));
    assert_eq!(id(200u8).checked_div_euclid(id(0)), None);
    assert_eq!(id(0u16).checked_rem_euclid(id(0)), None);
    assert_eq!(id(u32::MAX).checked_div_euclid(id(2)), Some(u32::MAX / 2));
    assert_eq!(id(u32::MAX).checked_rem_euclid(id(2)), Some(1));
    assert_eq!(id(u64::MAX).checked_rem_euclid(id(0)), None);
    assert_eq!(id(u64::MAX).checked_div_euclid(id(u64::MAX)), Some(1));
    assert_eq!(id(u128::MAX).checked_rem_euclid(id(10)), Some(5));
    assert_eq!(id(u128::MAX).checked_div_euclid(id(0)), None);
    assert_eq!(id(10usize).checked_div_euclid(id(3)), Some(3));
    assert_eq!(id(10usize).checked_rem_euclid(id(3)), Some(1));
    println!("c56-euclid-ok");
}

fn strings() {
    let text = id("  \tkey = a=b=c  \n");
    assert_eq!(text.trim_left(), "key = a=b=c  \n");
    assert_eq!(text.trim_right(), "  \tkey = a=b=c");
    let mut parts = "a=b=c".splitn(2, "=");
    assert_eq!(parts.next(), Some("a"));
    assert_eq!(parts.next(), Some("b=c"));
    assert_eq!(parts.next(), None);
    let all: Vec<&str> = "x::y::z".splitn(3, "::").collect();
    assert_eq!(all, vec!["x", "y", "z"]);
    let two: Vec<&str> = "x::y::z".splitn(2, "::").collect();
    assert_eq!(two, vec!["x", "y::z"]);
    let it = "p.q.r".splitn(2, ".");
    let copy = it.clone();
    assert_eq!(it.collect::<Vec<&str>>(), vec!["p", "q.r"]);
    assert_eq!(copy.collect::<Vec<&str>>(), vec!["p", "q.r"]);
    assert_eq!(clone_owned_bytes(b"bytes"), b"bytes".to_vec());
    assert_eq!(clone_owned_str("text"), String::from("text"));
    assert_eq!(dup_owned::<[u8]>(&vec![7u8, 8]), vec![7u8, 8]);
    assert_eq!(dup_owned::<str>(&String::from("dup")), String::from("dup"));
    let ptr = Pointer { tokens: vec![1, 2, 3] };
    assert_eq!(pointer_to_owned(&ptr), ptr);
    let cell = Cell::new(id(41u64));
    assert_eq!(cell.take(), 41);
    assert_eq!(cell.get(), 0);
    println!("c56-str-ok");
}

fn cows() {
    let borrowed: Cow<str> = Cow::Borrowed("abc");
    let owned_again = borrowed.to_owned();
    assert_eq!(owned_again, "abc");
    let s = String::from("hello");
    let from_ref: Cow<str> = (&s).into();
    assert_eq!(from_ref, "hello");
    let bytes: Cow<[u8]> = Cow::Borrowed(&b"xy"[..]);
    let v: Vec<u8> = bytes.into();
    assert_eq!(v, b"xy".to_vec());
    let boxed: Box<Path> = Path::new("/tmp/a").into();
    assert_eq!(boxed.to_str(), Some("/tmp/a"));
    drop(boxed);
    println!("c56-cow-ok");
}

fn fds() {
    let fd = unsafe { BorrowedFd::borrow_raw(id(1)) };
    assert_eq!(fd.as_raw_fd(), 1);
    println!("c56-fd-ok");
}

fn main() {
    euclid();
    strings();
    cows();
    fds();
}
