// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="duration_saturating_mul"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/duration_saturating_mul"

use std::time::Duration;

fn check(secs: u64, nanos: u32, factor: u32, expected_secs: u64, expected_nanos: u32) {
    let product = Duration::new(secs, nanos).saturating_mul(factor);
    assert!(product.as_secs() == expected_secs);
    assert!(product.subsec_nanos() == expected_nanos);
}

fn main() {
    check(8, 700_000_001, 3, 26, 100_000_003);
    check(u64::MAX, 999_999_999, 0, 0, 0);
    check(u64::MAX, 123, 1, u64::MAX, 123);
    check(0, 999_999_999, u32::MAX, 4_294_967_290, 705_032_705);
    check(u64::MAX, 0, 2, u64::MAX, 999_999_999);
    check(u64::MAX / 3, 500_000_000, 3, u64::MAX, 999_999_999);
    check(u64::MAX / 3, 333_333_333, 3, u64::MAX, 999_999_999);
}
