// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w17_regex_stdlib_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w17_regex_stdlib_bin" | FileCheck "%s"
// CHECK: c56-w17-regex-stdlib-ok

use std::fmt::{self, Write as FmtWrite};
use std::sync::RwLock;

struct Emit<W> {
    wtr: W,
}

impl<W: fmt::Write> Emit<W> {
    fn run(&mut self, text: &str, c: char) -> fmt::Result {
        self.wtr.write_str(text)?;
        self.wtr.write_char(c)
    }
}

struct Shown(&'static str, char);

impl fmt::Display for Shown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut emit = Emit { wtr: f };
        emit.run(self.0, self.1)
    }
}

struct Esc(char);

impl fmt::Display for Esc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.escape_debug())
    }
}

struct Byte(u8);

impl fmt::Debug for Byte {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "B{:02x}", self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Span {
    start: u8,
    end: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct CharSpan {
    start: char,
    end: char,
}

fn debug_dyn(value: &dyn fmt::Debug) -> String {
    format!("{:?}", value)
}

fn collect_chars(start: char, end: char) -> Vec<char> {
    let mut out = Vec::new();
    for c in start..=end {
        out.push(c);
    }
    out
}

fn bytes_of(text: String) -> Vec<u8> {
    text.into()
}

fn main() {
    assert_eq!(Shown("ab", 'c').to_string(), "abc");
    assert_eq!(Shown("", '\u{e9}').to_string(), "\u{e9}");

    assert_eq!(Esc('a').to_string(), "a");
    assert_eq!(Esc('\'').to_string(), "\\'");
    assert_eq!(Esc('"').to_string(), "\\\"");
    assert_eq!(Esc('\n').to_string(), "\\n");
    assert_eq!(Esc('\t').to_string(), "\\t");
    assert_eq!(Esc('\\').to_string(), "\\\\");
    assert_eq!(Esc('\0').to_string(), "\\0");
    assert_eq!(Esc('\u{1}').to_string(), "\\u{1}");
    assert_eq!(Esc('\u{7f}').to_string(), "\\u{7f}");
    assert_eq!(Esc('\u{e9}').to_string(), "\u{e9}");
    assert_eq!(Esc('\u{200b}').to_string(), "\\u{200b}");

    assert_eq!(collect_chars('a', 'e'), ['a', 'b', 'c', 'd', 'e']);
    assert_eq!(collect_chars('e', 'a'), []);
    assert_eq!(collect_chars('x', 'x'), ['x']);
    assert_eq!(collect_chars('\u{d7fe}', '\u{e001}'), ['\u{d7fe}', '\u{d7ff}', '\u{e000}', '\u{e001}']);
    assert_eq!(collect_chars('\u{10fffe}', '\u{10ffff}').len(), 2);

    assert_eq!(debug_dyn(&('a'..='c')), "'a'..='c'");
    assert_eq!(debug_dyn(&(Byte(1)..=Byte(255))), "B01..=Bff");
    assert_eq!(format!("{:?}", 'a'..='c'), "'a'..='c'");
    assert_eq!(format!("{:?}", 1u8..=3u8), "1..=3");
    let mut spent = 'a'..='a';
    assert_eq!(spent.next(), Some('a'));
    assert_eq!(spent.next(), None);
    assert_eq!(format!("{:?}", spent), "'a'..='a' (exhausted)");

    let spans = [Span { start: 1, end: 2 }, Span { start: 5, end: 6 }, Span { start: 9, end: 9 }];
    assert_eq!(spans.binary_search(&Span { start: 5, end: 6 }), Ok(1));
    assert_eq!(spans.binary_search(&Span { start: 1, end: 2 }), Ok(0));
    assert_eq!(spans.binary_search(&Span { start: 9, end: 9 }), Ok(2));
    assert_eq!(spans.binary_search(&Span { start: 3, end: 3 }), Err(1));
    assert_eq!(spans.binary_search(&Span { start: 0, end: 0 }), Err(0));
    assert_eq!(spans.binary_search(&Span { start: 10, end: 0 }), Err(3));
    let empty: [Span; 0] = [];
    assert_eq!(empty.binary_search(&Span { start: 1, end: 1 }), Err(0));
    let chars = vec![CharSpan { start: 'a', end: 'c' }, CharSpan { start: 'k', end: 'z' }];
    assert_eq!(chars.binary_search(&CharSpan { start: 'k', end: 'z' }), Ok(1));
    assert_eq!(chars.binary_search(&CharSpan { start: 'd', end: 'e' }), Err(1));
    let plain = [1u32, 3, 5, 7];
    assert_eq!(plain.binary_search(&5), Ok(2));
    assert_eq!(plain.binary_search(&4), Err(2));

    assert_eq!(bytes_of(String::from("hi!")), vec![104, 105, 33]);

    let lock = RwLock::new(7u32);
    assert_eq!(format!("{:?}", lock), "RwLock { data: 7, poisoned: false, .. }");
    let named = RwLock::new(Span { start: 1, end: 2 });
    assert_eq!(format!("{:?}", named), "RwLock { data: Span { start: 1, end: 2 }, poisoned: false, .. }");
    assert_eq!(debug_dyn(&lock), "RwLock { data: 7, poisoned: false, .. }");

    println!("c56-w17-regex-stdlib-ok");
}
