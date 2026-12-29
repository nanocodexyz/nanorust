// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_options"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit

use std::num::IntErrorKind;

fn number(value: Option<String>) -> Option<u64> {
    let n = value.as_deref().and_then(|v| v.parse::<u64>().ok());
    assert!(value.is_none() || value.as_deref().is_some());
    n
}

fn read(values: &[String]) -> u64 {
    match values {
        [cmd] if cmd == "--ci" => 1,
        [cmd, value] if cmd == "--seed" && value.parse::<u64>().is_ok() => value.parse().unwrap(),
        [cmd, value] if "--fuzz" == cmd && value.parse::<u64>().is_ok_and(|n| n > 0) => 3,
        _ => 0,
    }
}

fn main() {
    assert!(number(None).is_none());
    assert!(number(Some(String::from("12x"))).is_none());
    assert!(number(Some(String::from("+042"))).unwrap() == 42);
    assert!("0".parse::<u64>().unwrap() == 0);
    assert!("18446744073709551615".parse::<u64>().unwrap() == u64::MAX);
    assert!(matches!("18446744073709551616".parse::<u64>().unwrap_err().kind(), IntErrorKind::PosOverflow));
    assert!(matches!("".parse::<u64>().unwrap_err().kind(), IntErrorKind::Empty));
    assert!(matches!("+".parse::<u64>().unwrap_err().kind(), IntErrorKind::InvalidDigit));
    assert!("-1".parse::<u64>().is_err());
    assert!("１".parse::<u64>().is_err());
    assert!(" 1".parse::<u64>().is_err());
    assert!("1_0".parse::<u64>().is_err());
    assert!(read(&[String::from("--ci")]) == 1);
    assert!(read(&[String::from("--seed"), String::from("13")]) == 13);
    assert!(read(&[String::from("--fuzz"), String::from("2")]) == 3);
    assert!(read(&[String::from("--fuzz"), String::from("0")]) == 0);
    assert!(read(&[String::from("--seed"), String::from("bad")]) == 0);
    let s = String::from("λ");
    assert!(s != "x");
    assert!(r"λ" == s);
    assert!("λ" == s.as_str());
}
