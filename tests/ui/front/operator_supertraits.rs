// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="operator_supertraits"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1

use std::ops::{Add, AddAssign, Shl};

pub trait Word: Copy + Add<Output = Self> + AddAssign + Shl<u32, Output = Self> + Shl<i32, Output = Self> {}
pub trait Narrow: Word {}

pub fn add<T: Narrow>(a: T, b: T) -> T {
    a + b
}

pub fn assign<T: Narrow>(mut a: T, b: T) -> T {
    a += b;
    a
}

pub fn shift<T: Narrow>(a: T, count: i32) -> T {
    a << count
}

pub fn offset<T: Narrow>(a: T, count: u32) -> T {
    a << count
}

pub fn direct<T: Add<Output = T>>(a: T, b: T) -> T {
    a + b
}

pub fn literal<T: Shl<u32, Output = T>>(a: T) -> T {
    a << 1
}

pub fn compound<T: std::ops::ShrAssign<u32>>(mut a: T) -> T {
    a >>= 1;
    a
}
