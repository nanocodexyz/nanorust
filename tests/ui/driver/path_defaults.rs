// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="path_defaults"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/Pair::<u8, _>/Pair::<u8>/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub struct Pair<T, U = T>(T, U);

impl<T, U> Pair<T, U> {
    pub fn new(first: T, second: U) -> Self {
        Self(first, second)
    }
}

pub fn defaulted() -> Pair<u8> {
    Pair::<u8>::new(1, 2)
}

pub fn explicit_infer() -> Pair<u8, bool> {
    Pair::<u8, _>::new(1, true)
}

pub fn inferred() -> Pair<u8, bool> {
    Pair::new(1, true)
}
