// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="float_log2"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/float_log2"

use std::hint::black_box;

fn apply(f: fn(f64) -> f64, value: f64) -> f64 {
    f(value)
}

fn main() {
    assert_eq!(black_box(8.0_f64).log2(), 3.0);
    assert_eq!(f64::log2(black_box(0.5)), -1.0);
    assert_eq!(apply(f64::log2, black_box(0.125)), -3.0);
    assert_eq!(black_box(1.0_f64).log2().to_bits(), 0);
    assert!((black_box(3.0_f64).log2() - 1.584962500721156).abs() < 4.0 * f64::EPSILON);
    assert!(black_box(f64::from_bits(0x3fef_ffff_ffff_ffff)).log2() < 0.0);
    assert!(black_box(f64::from_bits(0x3ff0_0000_0000_0001)).log2() > 0.0);

    assert_eq!(black_box(f64::from_bits(1)).log2(), -1074.0);
    assert_eq!(black_box(f64::MIN_POSITIVE).log2(), -1022.0);
    assert_eq!(black_box(f64::MAX).log2(), 1024.0);
    assert_eq!(black_box(0.0_f64).log2(), f64::NEG_INFINITY);
    assert_eq!(black_box(-0.0_f64).log2(), f64::NEG_INFINITY);
    assert_eq!(black_box(f64::INFINITY).log2(), f64::INFINITY);
    assert!(black_box(-2.0_f64).log2().is_nan());
    assert!(black_box(f64::NEG_INFINITY).log2().is_nan());
    assert!(black_box(f64::NAN).log2().is_nan());

    assert_eq!(black_box(8.0_f32).log2(), 3.0_f32);
    assert_eq!(f32::log2(black_box(f32::from_bits(1))), -149.0_f32);
}
