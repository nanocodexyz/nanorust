// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w18_iter_path_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w18_iter_path_bin" | FileCheck "%s"
// CHECK: c56-w18-iter-path-ok

use std::path::{Component, Path, PathBuf};

fn kind(component: &Component) -> &'static str {
    match component {
        Component::Prefix(_) => "prefix",
        Component::RootDir => "root",
        Component::CurDir => "cur",
        Component::ParentDir => "parent",
        Component::Normal(_) => "normal",
    }
}

fn shape(path: &str) -> String {
    let mut out = String::new();
    for component in Path::new(path).components() {
        out.push_str(kind(&component));
        out.push('(');
        out.push_str(component.as_os_str().to_str().unwrap());
        out.push_str(") ");
    }
    out
}

fn shape_back(path: &str) -> String {
    let mut out = String::new();
    let mut components = Path::new(path).components();
    while let Some(component) = components.next_back() {
        out.push_str(kind(&component));
        out.push(' ');
    }
    out
}

fn single_normal_component(path: &str) -> bool {
    let mut components = Path::new(path).components();
    matches!((components.next(), components.next()), (Some(Component::Normal(_)), None))
}

fn cc_rs_check(path: &str) -> Result<(), &'static str> {
    let mut components = Path::new(path).components();
    match (components.next(), components.next()) {
        (Some(Component::Normal(_)), None) => Ok(()),
        _ => Err("argument of compile must be a single normal path component"),
    }
}

fn peeked(path: &str) -> (usize, Option<String>) {
    let mut components = Path::new(path).components().peekable();
    let mut skipped = 0;
    while let Some(Component::CurDir) = components.peek() {
        components.next();
        skipped += 1;
    }
    let rest = components.next().map(|c| c.as_os_str().to_str().unwrap().to_string());
    (skipped, rest)
}

fn joins(mut chars: impl Iterator<Item = char>) -> bool {
    chars.find(|value| *value != 'a').is_some_and(|value| value == 'b')
}

fn first_long(items: &mut impl Iterator<Item = String>) -> Option<String> {
    items.find(|item| item.len() > 1)
}

fn fuse_chars(text: &str) -> Vec<Option<char>> {
    let mut fused = text.chars().fuse();
    let mut out = Vec::new();
    for _ in 0..4 {
        out.push(fused.next());
    }
    out
}

fn fuse_slice(values: &[u32]) -> (Option<u32>, Option<u32>, Option<u32>) {
    let mut fused = values.iter().copied().fuse();
    (fused.next(), fused.next(), fused.next())
}

fn fuse_owned(values: Vec<String>) -> (Option<String>, Option<String>, Option<String>) {
    let mut fused = values.into_iter().fuse();
    (fused.next(), fused.next(), fused.next())
}

#[derive(Debug, PartialEq)]
enum DecodeError {
    Unknown,
    Bad(usize),
}

#[derive(Debug, PartialEq)]
enum PrepError {
    Processing(String),
}

struct Decoder<'a> {
    bytes: &'a [u8],
    name: String,
}

impl<'a> Decoder<'a> {
    fn new(bytes: &'a [u8], fail: bool) -> Result<Self, DecodeError> {
        if fail {
            Err(DecodeError::Bad(bytes.len()))
        } else {
            Ok(Decoder { bytes, name: String::from("dec") })
        }
    }

    fn total(&self) -> usize {
        self.bytes.len() * 2 + self.name.len()
    }
}

fn prepare(bytes: &[u8], fail: bool, unknown: bool) -> Result<usize, PrepError> {
    let tag = bytes.len();
    let decode_error = |error: DecodeError| PrepError::Processing(format!("decode {tag}: {error:?}"));
    let format = if unknown { None } else { Some(1u8) };
    let _ = format.ok_or_else(|| decode_error(DecodeError::Unknown))?;
    let decoder = Decoder::new(bytes, fail).map_err(decode_error)?;
    let again = Decoder::new(bytes, false).map_err(decode_error)?;
    Ok(decoder.total() + again.total())
}

fn main() {
    assert_eq!(Path::new("foo").components().count(), 1);
    let collected: Vec<Component> = Path::new("foo").components().collect();
    assert_eq!(collected.len(), 1);
    assert!(matches!(collected[0], Component::Normal(name) if name == "foo"));
    assert_eq!(shape("foo"), "normal(foo) ");
    assert_eq!(shape("/a/b/./c/.."), "root(/) normal(a) normal(b) normal(c) parent(..) ");
    assert_eq!(shape("a/b/c"), "normal(a) normal(b) normal(c) ");
    assert_eq!(shape("./x/"), "cur(.) normal(x) ");
    assert_eq!(shape("a//b/"), "normal(a) normal(b) ");
    assert_eq!(shape("../up"), "parent(..) normal(up) ");
    assert_eq!(shape("/"), "root(/) ");
    assert_eq!(shape("."), "cur(.) ");
    assert_eq!(shape(""), "");
    assert_eq!(Path::new("").components().count(), 0);
    assert_eq!(Path::new("/a/b/./c/..").components().count(), 5);
    assert_eq!(shape_back("/a/b/./c/.."), "parent normal normal normal root ");
    assert_eq!(shape_back("a/b"), "normal normal ");
    assert_eq!(Path::new("/a/b/c").components().rev().count(), 4);

    assert!(single_normal_component("foo"));
    assert!(!single_normal_component("foo/bar"));
    assert!(!single_normal_component("/foo"));
    assert!(!single_normal_component("./foo"));
    assert!(!single_normal_component(""));
    assert!(cc_rs_check("blake3_avx2").is_ok());
    assert!(cc_rs_check("a/b").is_err());
    assert!(cc_rs_check("").is_err());

    assert_eq!(peeked("./x/y"), (1, Some(String::from("x"))));
    assert_eq!(peeked("x/y"), (0, Some(String::from("x"))));
    assert_eq!(peeked(""), (0, None));

    let mut components = Path::new("/usr/lib/x").components();
    assert!(matches!(components.next(), Some(Component::RootDir)));
    assert_eq!(components.as_path(), Path::new("usr/lib/x"));
    assert!(matches!(components.next_back(), Some(Component::Normal(name)) if name == "x"));
    assert_eq!(components.as_path(), Path::new("usr/lib"));
    assert!(matches!(components.next(), Some(Component::Normal(name)) if name == "usr"));
    assert!(matches!(components.next(), Some(Component::Normal(name)) if name == "lib"));
    assert!(components.next().is_none());
    assert!(components.next().is_none());

    assert_eq!(Path::new("a/b/c").file_name().unwrap(), "c");
    assert_eq!(Path::new("a/b/c").parent(), Some(Path::new("a/b")));
    assert_eq!(Path::new("/a/b").ancestors().count(), 3);
    assert_eq!(Path::new("a/b/c").iter().count(), 3);
    assert_eq!(Path::new("a").join("b").components().count(), 2);
    assert_eq!(PathBuf::from("/a/b").components().count(), 3);
    assert!(Path::new("a/b").starts_with("a"));
    assert!(!Path::new("a/b").starts_with("b"));
    assert_eq!(Path::new("/a/b").strip_prefix("/a").unwrap(), Path::new("b"));

    let label: Vec<char> = "aab".chars().collect();
    assert!(!joins(label[..2].iter().rev().copied()));
    assert!(joins(label.iter().copied()));
    assert!(joins("aab".chars()));
    assert!(!joins("aaa".chars()));
    assert!(!joins("".chars()));
    let mut owned = vec![String::from("a"), String::from("bb"), String::from("c")].into_iter();
    assert_eq!(first_long(&mut owned), Some(String::from("bb")));
    assert_eq!(owned.next(), Some(String::from("c")));
    assert_eq!(first_long(&mut owned), None);

    assert_eq!(fuse_chars("ab"), [Some('a'), Some('b'), None, None]);
    assert_eq!(fuse_chars(""), [None, None, None, None]);
    assert_eq!(fuse_slice(&[1, 2]), (Some(1), Some(2), None));
    assert_eq!(
        fuse_owned(vec![String::from("x"), String::from("yy")]),
        (Some(String::from("x")), Some(String::from("yy")), None)
    );
    assert_eq!("héllo".chars().fuse().count(), 5);
    assert_eq!("abc".chars().fuse().map(|c| c.to_ascii_uppercase()).collect::<String>(), "ABC");
    assert_eq!("xyz".chars().fuse().find(|c| *c == 'y'), Some('y'));

    assert_eq!(prepare(b"abcd", false, false), Ok(22));
    assert_eq!(prepare(b"abcd", true, false), Err(PrepError::Processing(String::from("decode 4: Bad(4)"))));
    assert_eq!(prepare(b"abcd", false, true), Err(PrepError::Processing(String::from("decode 4: Unknown"))));

    println!("c56-w18-iter-path-ok");
}
