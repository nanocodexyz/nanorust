// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="slice_reference"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/row: \&\[usize\]/row: \&[u16]/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::pick: Type("mismatched types: expected &[u16], found &[usize]"
// RUN: sed 's/match row/match *row/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=BARE
// BARE: crate::pick: Type("mismatched types: expected [usize], found &[usize]"

mod atlas {
    pub const PAIR: &[usize] = &[2, 5];
    pub const EMPTY: &[usize] = &[];
}

pub fn pick(row: &[usize]) -> u8 {
    use atlas::{EMPTY, PAIR as TWO};
    match row {
        TWO => 1,
        EMPTY => 2,
        _ => 0,
    }
}

pub fn qualified(row: &[usize]) -> bool {
    match row {
        atlas::PAIR => true,
        _ => false,
    }
}
