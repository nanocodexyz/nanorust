// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w16_cc_memchr_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w16_cc_memchr_bin" | FileCheck "%s"
// CHECK: c56-w16-ok

use std::cmp::Ordering;
use std::collections::hash_map::DefaultHasher;
use std::ffi::OsStr;
use std::hash::{Hash, Hasher};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;

type Pair = (Arc<OsStr>, Arc<OsStr>);

#[derive(Clone, Debug, PartialEq)]
struct Named {
    text: String,
    count: u32,
}

fn pair(a: &str, b: &str) -> Pair {
    (Arc::from(OsStr::new(a)), Arc::from(OsStr::new(b)))
}

fn boxed(items: &[(&str, &str)]) -> Box<[Pair]> {
    items.iter().map(|(a, b)| pair(a, b)).collect::<Vec<_>>().into_boxed_slice()
}

fn shared(items: &[(&str, &str)]) -> Arc<[Pair]> {
    Arc::from(items.iter().map(|(a, b)| pair(a, b)).collect::<Vec<_>>())
}

fn digest<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn path_len<P: AsRef<Path>>(path: P) -> usize {
    path.as_ref().as_os_str().len()
}

fn slices() {
    let a = boxed(&[("a", "b"), ("c", "d")]);
    let b = boxed(&[("a", "b"), ("c", "e")]);
    let c = boxed(&[("a", "b")]);
    assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
    assert_eq!(b.partial_cmp(&a), Some(Ordering::Greater));
    assert_eq!(a.partial_cmp(&a), Some(Ordering::Equal));
    assert_eq!(c.partial_cmp(&a), Some(Ordering::Less));
    assert_eq!(digest(&a), digest(&boxed(&[("a", "b"), ("c", "d")])));
    assert!(digest(&a) != digest(&b));
    let x = shared(&[("a", "b"), ("c", "d")]);
    let y = shared(&[("a", "b"), ("c", "e")]);
    assert_eq!(x.partial_cmp(&y), Some(Ordering::Less));
    assert_eq!(y.partial_cmp(&x), Some(Ordering::Greater));
    assert_eq!(digest(&x), digest(&shared(&[("a", "b"), ("c", "d")])));
    assert!(digest(&x) != digest(&y));
}

fn paths() {
    let low: Box<Path> = Box::from(Path::new("alpha/one"));
    let high: Box<Path> = Box::from(Path::new("alpha/two"));
    assert_eq!(low.partial_cmp(&high), Some(Ordering::Less));
    assert_eq!(high.partial_cmp(&low), Some(Ordering::Greater));
    assert_eq!(low.partial_cmp(&low.clone()), Some(Ordering::Equal));
    let buf = PathBuf::from("/tmp/dir/file.txt");
    assert_eq!(path_len(&buf), 17);
    let mut renamed = buf.clone();
    renamed.set_file_name("other.rs");
    assert_eq!(renamed, PathBuf::from("/tmp/dir/other.rs"));
    let mut bare = PathBuf::from("single");
    bare.set_file_name("next");
    assert_eq!(bare, PathBuf::from("next"));
}

fn scalars() {
    let ok: Result<u32, String> = Ok(7);
    assert_eq!(unsafe { ok.unwrap_unchecked() }, 7);
    assert_eq!(unsafe { Some(3u8).unwrap_unchecked() }, 3);
    let mut target = Named { text: String::from("old"), count: 1 };
    let source = Named { text: String::from("new"), count: 2 };
    target.clone_from(&source);
    assert_eq!(target, source);
    let window: Range<u8> = 1..5;
    assert!(window.contains(&1));
    assert!(window.contains(&4));
    assert!(!window.contains(&5));
    assert!(!window.contains(&0));
    assert!(('a'..'f').contains(&'c'));
    assert!(!('a'..'f').contains(&'f'));
    assert!((-5i64..5).contains(&-5));
    assert!(!(-5i64..5).contains(&-6));
    assert!((10..20).contains(&15));
    assert!(!(10..20).contains(&20));
    let text = "h\u{e9}llo";
    assert_eq!(text.get(0..1), Some("h"));
    assert_eq!(text.get(1..2), None);
    assert_eq!(text.get(1..3), Some("\u{e9}"));
    assert_eq!(text.get(3..), Some("llo"));
    assert_eq!(text.get(..9), None);
    assert_eq!(text.get(2..2), None);
}

fn main() {
    slices();
    paths();
    scalars();
    println!("c56-w16-ok");
}
