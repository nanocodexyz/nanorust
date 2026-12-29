// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="integer_fn_item"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/integer_fn_item"

fn negate(value: Option<i64>) -> Option<i64> {
    value.map(i64::wrapping_neg)
}

fn parse_result(value: Result<i64, u8>) -> Result<i64, u8> {
    value.map(i64::wrapping_neg)
}

fn apply(f: fn(i64) -> i64, v: i64) -> i64 {
    f(v)
}

fn wrapping_neg(v: i64) -> i64 {
    v + 3
}

fn check(v: i64, expected: i64) {
    assert!(negate(Some(v)) == Some(expected));
    assert!(parse_result(Ok(v)) == Ok(expected));
    assert!(apply(i64::wrapping_neg, v) == expected);
    assert!(v.wrapping_neg() == expected);
}

fn main() {
    check(i64::MIN, i64::MIN);
    check(i64::MAX, -9223372036854775807);
    check(-17, 17);
    check(0, 0);
    check(19, -19);
    assert!(negate(None).is_none());
    assert!(parse_result(Err(43)) == Err(43));
    assert!(Some(i8::MIN).map(i8::wrapping_neg) == Some(i8::MIN));
    assert!(Some(i16::MIN).map(i16::wrapping_neg) == Some(i16::MIN));
    assert!(Some(i32::MIN).map(i32::wrapping_neg) == Some(i32::MIN));
    assert!(Some(isize::MIN).map(isize::wrapping_neg) == Some(isize::MIN));
    assert!(Some(i128::MIN).map(i128::wrapping_neg) == Some(i128::MIN));
    assert!(Some(1u16).map(u16::wrapping_neg) == Some(u16::MAX));
    assert!(Some(-19i32).map(i32::signum) == Some(-1));
    assert!(Some(7i64).map(wrapping_neg) == Some(10));
}
