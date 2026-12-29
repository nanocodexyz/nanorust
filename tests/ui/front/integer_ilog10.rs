// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="integer_ilog10"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/integer_ilog10"

fn digits(value: u128) -> u32 {
    value.ilog10()
}

fn main() {
    assert!(digits(1) == 0);
    assert!(digits(9) == 0);
    assert!(digits(10) == 1);
    assert!(digits(99) == 1);
    assert!(digits(100) == 2);
    assert!(digits(u128::MAX) == 38);
    assert!(255u8.ilog10() == 2);
    assert!(9999i32.ilog10() == 3);
    assert!(u64::ilog10(1000) == 3);
    assert!(100u32.checked_ilog10() == Some(2));
    assert!(0u128.checked_ilog10().is_none());
    assert!((-1i32).checked_ilog10().is_none());
}
