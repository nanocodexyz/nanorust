// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: printf '[package]\nname="self_array_length"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed 's/Self::WIDTH/Self::MISSING/g' "%t.dir/src/lib.rs" > "%t.dir/missing.rs" && mv "%t.dir/missing.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: sig_err crate::Bytes
// CHECK-SAME: Unsupported("array length that is not a literal"{{.*}}["[u8; Self::MISSING]"]

pub struct Bytes(pub [u8; Self::WIDTH]);

impl Bytes {
    const WIDTH: usize = 3 + 1;
}

impl From<[u8; Self::WIDTH]> for Bytes {
    fn from(value: [u8; Self::WIDTH]) -> Self {
        Self(value)
    }
}

pub struct Pair(pub [u8; Self::WIDTH]);

impl Pair {
    const WIDTH: usize = 2;
}

pub fn arrays(a: Bytes, b: Pair) -> ([u8; 4], [u8; 2]) {
    (a.0, b.0)
}
