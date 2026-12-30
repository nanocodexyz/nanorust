// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w15_stdlib_core"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'set -eu; cd "$2"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH="$2/empty" NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_STORE="$2/store" "$1" build -j 1' _ "%nanorust" "%t.dir"
// RUN: "%t.dir/target/debug/c56_w15_stdlib_core" | %FileCheck "%s"
// CHECK: STDLIB_CORE_OK

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::hash_map::DefaultHasher;
use std::ffi::OsStr;
use std::hash::{Hash, Hasher};
use std::ops::{Index, IndexMut};
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq)]
struct Migration {
    statements: [&'static [&'static str]; 2],
    adopt: Option<(u8, u8)>,
}

#[derive(Clone, Debug, PartialEq)]
struct Span(String);

fn hash_of<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn test_slice_concat() {
    let first = [Migration { statements: [&["a"], &["b", "c"]], adopt: None }];
    let second = [
        Migration { statements: [&[], &["d"]], adopt: Some((1, 2)) },
        Migration { statements: [&["e"], &[]], adopt: None },
    ];
    let parts: [&[Migration]; 2] = [&first, &second];
    let all = parts.concat();
    assert!(all.len() == 3);
    assert!(all[0] == first[0]);
    assert!(all[1].adopt == Some((1, 2)));
    assert!(all[2].statements[0] == ["e"]);
    let words = [vec![String::from("ab")], vec![String::from("cd"), String::from("ef")]];
    let joined: Vec<String> = words.concat();
    assert!(joined.len() == 3);
    assert!(joined[2] == "ef");
    let text = ["x", "yz", "w"].concat();
    assert!(text == "xyzw");
}

fn test_box_unsized_from_ref() {
    let os: Box<OsStr> = OsStr::new("xy").into();
    assert!(&*os == OsStr::new("xy"));
    let path: Box<Path> = Path::new("/a/b").into();
    assert!(&*path == Path::new("/a/b"));
    let text: Box<str> = "plain".into();
    assert!(&*text == "plain");
    let names = [String::from("p"), String::from("q")];
    let boxed: Box<[String]> = names.as_slice().into();
    assert!(boxed.len() == 2 && boxed[1] == "q");
}

fn test_cow_path() {
    let borrowed: Cow<Path> = Cow::Borrowed(Path::new("/x/y"));
    let view: &Path = &borrowed;
    assert!(view == Path::new("/x/y"));
    let owned: Cow<Path> = Cow::Owned(PathBuf::from("/m/n"));
    let view: &Path = &owned;
    assert!(view.file_name() == Some(OsStr::new("n")));
    let optional: Option<Cow<Path>> = Some(Cow::Borrowed(Path::new("/q")));
    assert!(optional.as_deref() == Some(Path::new("/q")));
    let os: Cow<OsStr> = Cow::Borrowed(OsStr::new("/r/s"));
    assert!(Path::new(&os) == Path::new("/r/s"));
    let converted: PathBuf = borrowed.into();
    assert!(converted == PathBuf::from("/x/y"));
}

fn test_box_path_clone() {
    let path: Box<Path> = Path::new("/c/d").into();
    let copy = path.clone();
    assert!(&*copy == Path::new("/c/d"));
    let os: Box<OsStr> = OsStr::new("clone-me").into();
    let os_copy = os.clone();
    assert!(&*os_copy == OsStr::new("clone-me"));
}

fn test_box_slice_traits() {
    let left: Box<[(Arc<str>, Arc<str>)]> = vec![(Arc::from("a"), Arc::from("b"))].into_boxed_slice();
    let right: Box<[(Arc<str>, Arc<str>)]> = vec![(Arc::from("a"), Arc::from("c"))].into_boxed_slice();
    assert!(left.partial_cmp(&right) == Some(Ordering::Less));
    assert!(right.partial_cmp(&left) == Some(Ordering::Greater));
    assert!(left.partial_cmp(&left) == Some(Ordering::Equal));
    assert!(hash_of(&left) == hash_of(&*left));
    assert!(hash_of(&left) != hash_of(&right));
    let copy = left.clone();
    assert!(copy.partial_cmp(&left) == Some(Ordering::Equal));
    let shared: Arc<[(String, u32)]> = Arc::from(vec![(String::from("k"), 1u32)]);
    let other: Arc<[(String, u32)]> = Arc::from(vec![(String::from("k"), 2u32)]);
    assert!(shared.partial_cmp(&other) == Some(Ordering::Less));
}

fn test_str_as_bytes_mut() {
    let mut text = String::from("abc");
    unsafe {
        let view: &mut str = &mut text[..];
        view.as_bytes_mut()[0] = b'X';
    }
    assert!(text == "Xbc");
}

fn test_cow_as_ref() {
    let span = Span(String::from("hello"));
    let borrowed: Cow<Span> = Cow::Borrowed(&span);
    let seen: &Span = AsRef::<Span>::as_ref(&borrowed);
    assert!(seen.0 == "hello");
    let owned: Cow<Span> = Cow::Owned(Span(String::from("world")));
    let seen: &Span = AsRef::<Span>::as_ref(&owned);
    assert!(seen.0 == "world");
}

fn test_vec_index() {
    let mut rows: Vec<Vec<u8>> = vec![vec![1, 2], vec![3]];
    assert!(Index::index(&rows, 0).len() == 2);
    assert!(rows.index(1)[0] == 3);
    rows.index_mut(1).push(9);
    assert!(rows[1].len() == 2);
    *rows.index_mut(0) = vec![7];
    assert!(rows[0][0] == 7);
    let tail: &[Vec<u8>] = rows.index(1..);
    assert!(tail.len() == 1);
}

fn test_boxed_str_to_string() {
    let mut boxed: Box<str> = Box::from("hi");
    let shared = &mut boxed;
    let text = shared.to_string();
    assert!(text == "hi");
}

fn main() {
    test_slice_concat();
    test_box_unsized_from_ref();
    test_cow_path();
    test_box_path_clone();
    test_box_slice_traits();
    test_str_as_bytes_mut();
    test_cow_as_ref();
    test_vec_index();
    test_boxed_str_to_string();
    println!("STDLIB_CORE_OK");
}
