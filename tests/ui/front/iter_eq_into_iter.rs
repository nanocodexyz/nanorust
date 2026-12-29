// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_eq_into_iter"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_eq_into_iter"

use std::cell::Cell;

fn matches_letter(c: char, code: u32) -> bool {
    c.to_uppercase().eq(char::from_u32(code))
}

fn different(parts: &[(&str, String)]) -> bool {
    parts.iter().filter(|p| p.0 == "integer").map(|p| p.1.as_str()).ne(["1"])
}

fn main() {
    assert!(matches_letter('a', 65));
    assert!(!matches_letter('b', 65));
    assert!(!matches_letter('a', 0x110000));
    assert!(std::iter::empty::<u32>().eq(None::<u32>));
    assert!(!different(&[("skip", String::from("0")), ("integer", String::from("1"))]));
    assert!(different(&[("integer", String::from("2"))]));
    assert!(different(&[]));
    assert!(different(&[("integer", String::from("1")), ("integer", String::from("1"))]));
    let visits = Cell::new(0);
    let iter = (0..5).map(|n| {
        visits.set(visits.get() + 1);
        n
    });
    assert!(iter.ne([0, 7, 2, 3, 4]));
    assert_eq!(visits.get(), 2);
    assert!((0..2).eq([0, 1]));
    assert!((0..2).ne([0, 1, 2]));
    assert!(!(0..2).ne([0, 1]));
}
