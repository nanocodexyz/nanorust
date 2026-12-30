// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w14_psh_and_ui"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w14_psh_and_ui"
// RUN: printf 'pub fn wrong_option<T>(value: T) -> Option<u64> { value.into() }\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::wrong_option: Unsupported("method not found"

use std::borrow::Cow;

#[derive(Clone)]
pub struct Needle<'n> {
    bytes: Cow<'n, [u8]>,
    pos: usize,
}

fn owned(bytes: &[u8]) -> Needle<'static> {
    Needle {
        bytes: Cow::Owned(bytes.to_vec()),
        pos: 1,
    }
}

fn wrap<T>(value: T) -> Option<T> {
    value.into()
}

fn main() {
    let src = [1u8, 2, 3];
    let borrowed = Needle {
        bytes: Cow::Borrowed(&src[..]),
        pos: 0,
    };
    let copy = borrowed.clone();
    assert!(matches!(copy.bytes, Cow::Borrowed(_)));
    assert_eq!(&copy.bytes[..], &[1u8, 2, 3][..]);
    let first = owned(&[9, 8, 7, 6]);
    let second = first.clone();
    assert!(matches!(second.bytes, Cow::Owned(_)));
    assert_eq!(&second.bytes[..], &[9u8, 8, 7, 6][..]);
    assert_eq!(second.pos, 1);
    assert_ne!(first.bytes.as_ptr(), second.bytes.as_ptr());
    drop(first);
    assert_eq!(second.bytes.len(), 4);
    assert_eq!(wrap(5u64), Some(5u64));
    assert_eq!(wrap(String::from("x")), Some(String::from("x")));
}
