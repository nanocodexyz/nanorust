// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c52_front_derive_more_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c52_front_derive_more_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c52_front_derive_more_bin" | FileCheck "%s"
// CHECK: c52-derive-more-ok

use core::ops::{Deref, DerefMut, Index, IndexMut};

#[derive(Debug, PartialEq, Eq, From, Into, Deref, DerefMut, AsRef, AsMut, derive_more::Display)]
struct Counter(u32);

#[derive(Debug, PartialEq, Eq, derive_more::From, derive_more::Display)]
#[display("({x}, {y})")]
struct Point {
    x: i32,
    y: i32,
}

#[derive(Debug, PartialEq, Eq, derive_more::Deref, derive_more::DerefMut, derive_more::Index, derive_more::IndexMut)]
struct Buffer {
    tag: u8,
    #[deref]
    #[index]
    data: Vec<u32>,
}

#[derive(Debug, PartialEq, Eq, derive_more::From, derive_more::TryInto, derive_more::Display)]
enum Event {
    #[display("int:{_0}")]
    Int(i32),
    #[display("msg:{text}")]
    Msg { text: String },
    #[from(ignore)]
    #[try_into(ignore)]
    Empty,
}

#[derive(Debug, PartialEq, Eq, From, Into, Deref)]
struct GenericBox<T>(T);

fn main() {
    let mut c: Counter = 10u32.into();
    assert_eq!(*c, 10);
    *c.deref_mut() = 25;
    assert_eq!(*c.as_ref(), 25);
    *c.as_mut() += 5;
    assert_eq!(format!("{c}"), "30");
    let raw: u32 = c.into();
    assert_eq!(raw, 30);

    let p: Point = (3, -4).into();
    assert_eq!(format!("{p}"), "(3, -4)");

    let mut buf = Buffer { tag: 7, data: vec![10, 20, 30] };
    assert_eq!(buf.tag, 7);
    assert_eq!(buf.len(), 3);
    assert_eq!(buf[1], 20);
    buf[1] = 99;
    assert_eq!(*buf.index(1usize), 99);
    *buf.index_mut(2usize) = 42;
    assert_eq!(buf.deref()[2], 42);

    let e1: Event = 77i32.into();
    assert_eq!(format!("{e1}"), "int:77");
    let v1: Result<i32, &'static str> = e1.try_into();
    assert_eq!(v1.unwrap(), 77);

    let e2: Event = String::from("hi").into();
    assert_eq!(format!("{e2}"), "msg:hi");
    let v2: Result<i32, &'static str> = e2.try_into();
    assert!(v2.is_err());

    let e3 = Event::Empty;
    assert_eq!(format!("{e3}"), "Empty");

    let g: GenericBox<u64> = GenericBox::from(123u64);
    assert_eq!(*g.deref(), 123u64);
    assert_eq!(*g, 123u64);
    let gv: u64 = g.into();
    assert_eq!(gv, 123u64);

    println!("c52-derive-more-ok");
}
