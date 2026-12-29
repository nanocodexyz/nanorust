// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_w2_try_into_and_string_display_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w2_try_into_and_string_display_bin" | FileCheck "%s"
// CHECK: c55-w2-try-into-ok

use std::fmt::{self, Display};

#[derive(Debug, PartialEq, Eq)]
enum Event {
    Num(i32),
    Text(String),
}

impl TryFrom<Event> for i32 {
    type Error = &'static str;
    fn try_from(v: Event) -> Result<i32, Self::Error> {
        match v {
            Event::Num(n) => Ok(n),
            Event::Text(_) => Err("not num"),
        }
    }
}

impl TryFrom<Event> for String {
    type Error = &'static str;
    fn try_from(v: Event) -> Result<String, Self::Error> {
        match v {
            Event::Text(s) => Ok(s),
            Event::Num(_) => Err("not text"),
        }
    }
}

struct Wrapper(String);

impl Display for Wrapper {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Display::fmt(&self.0, f)
    }
}

fn main() {
    let e1 = Event::Num(42);
    let n: Result<i32, &str> = e1.try_into();
    assert_eq!(n, Ok(42));

    let e2 = Event::Text(String::from("hello"));
    let bad: Result<i32, &str> = e2.try_into();
    assert_eq!(bad, Err("not num"));

    let e3 = Event::Text(String::from("world"));
    let s: Result<String, &str> = e3.try_into();
    assert_eq!(s, Ok(String::from("world")));

    let w = Wrapper(String::from("display-string"));
    assert_eq!(format!("{w}"), "display-string");
    println!("c55-w2-try-into-ok");
}
