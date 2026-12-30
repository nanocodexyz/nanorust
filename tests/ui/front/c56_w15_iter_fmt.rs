// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w15_iter_fmt_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w15_iter_fmt_bin" | FileCheck "%s"
// CHECK: c56-w15-iter-fmt-ok

use std::error::Error;
use std::fmt;
use std::fs;
use std::ops::Deref;
use std::path::{self, Component, Path, PathBuf};

#[derive(Debug)]
struct Plain;

impl fmt::Display for Plain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("plain")
    }
}

impl Error for Plain {}

struct Wrapper {
    path: PathBuf,
}

impl Deref for Wrapper {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<Path> for Wrapper {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

fn boxed_filtered(limit: u32) -> Box<[u32]> {
    (0..limit).filter(|n| n % 2 == 0).collect()
}

fn boxed_mapped(values: Vec<u32>) -> Box<[u32]> {
    values.into_iter().map(|n| n + 1).collect()
}

fn chars_clone(text: &str) -> (usize, usize) {
    let chars = text.chars();
    let copy = chars.clone();
    (chars.count(), copy.rev().count())
}

fn is_slash(c: char) -> bool {
    c == '/'
}

fn terminated_std(text: &str) -> Vec<&str> {
    text.split_terminator(path::is_separator).collect()
}

fn terminated_fn(text: &str) -> Vec<&str> {
    text.split_terminator(is_slash).collect()
}

fn terminated_closure(text: &str) -> Vec<&str> {
    text.split_terminator(|c: char| c == '/').collect()
}

fn description_of(error: &dyn Error, plain: &Plain) -> usize {
    #[allow(deprecated)]
    let direct = plain.description().len();
    #[allow(deprecated)]
    let dynamic = error.description().len();
    direct + dynamic
}

fn components_collected(path: &Path) -> PathBuf {
    path.components().map(|c| c.as_os_str()).collect::<PathBuf>()
}

fn peekable_collected(path: &Path) -> PathBuf {
    let mut components = path.components().peekable();
    let mut skipped = 0;
    while let Some(Component::CurDir) = components.peek() {
        components.next();
        skipped += 1;
    }
    assert!(skipped <= 1);
    components.map(|c| c.as_os_str()).collect::<PathBuf>()
}

fn iter_collected(path: &Path) -> PathBuf {
    path.iter().collect::<PathBuf>()
}

fn mapped_clone(values: &[u32]) -> (u32, u32) {
    let doubled = values.iter().map(|v| v * 2);
    let copy = doubled.clone();
    (doubled.sum(), copy.sum())
}

fn metadata_of(wrapper: &Wrapper) -> (bool, bool, usize) {
    let is_dir = fs::metadata(wrapper).map(|m| m.is_dir()).unwrap_or(false);
    let linked = fs::symlink_metadata(wrapper).is_ok();
    let entries = fs::read_dir(wrapper).map(|d| d.count()).unwrap_or(0);
    (is_dir, linked, entries)
}

fn main() {
    assert_eq!(&*boxed_filtered(10), &[0, 2, 4, 6, 8]);
    assert!(boxed_filtered(0).is_empty());
    assert_eq!(&*boxed_mapped(vec![1, 2, 3]), &[2, 3, 4]);

    assert_eq!(chars_clone("h\u{e9}llo"), (5, 5));

    assert_eq!(terminated_std("a/b//c/"), ["a", "b", "", "c"]);
    assert_eq!(terminated_fn("/a/b"), ["", "a", "b"]);
    assert_eq!(terminated_closure("a/"), ["a"]);
    assert!(terminated_std("").is_empty());
    assert!(path::is_separator('/'));
    assert!(!path::is_separator('a'));

    let plain = Plain;
    assert_eq!(description_of(&plain, &plain), 2 * "description() is deprecated; use Display".len());

    let _ = components_collected(Path::new("a/b/./c"));
    let _ = peekable_collected(Path::new("./x/y"));
    assert_eq!(iter_collected(Path::new("/usr/./lib/")), PathBuf::from("/usr/lib"));

    assert_eq!(mapped_clone(&[1, 2, 3]), (12, 12));

    let wrapper = Wrapper { path: PathBuf::from("/") };
    let (is_dir, linked, entries) = metadata_of(&wrapper);
    assert!(is_dir && linked && entries > 0);

    println!("c56-w15-iter-fmt-ok");
}
