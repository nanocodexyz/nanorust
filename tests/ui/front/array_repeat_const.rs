// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="array_repeat_const"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs"
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/LOCAL + 1/n + 1/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::local: Unsupported("array repeat count must be a representable constant usize"
// RUN: sed 's/LOCAL: usize/LOCAL: u16/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=TYPE
// TYPE: crate::local: Type("mismatched types: expected usize, found u16"
// RUN: sed 's/LOCAL: usize = 2/LOCAL: usize = 4294967298/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=RANGE
// RANGE: crate::local: Unsupported("array repeat count must be a representable constant usize"
// RUN: sed 's/LOCAL + 1/LOCAL - 3 + 4/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed 's/const fn width/fn width/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=CALL
// CALL: crate::by_call: Unsupported("array repeat count must be a representable constant usize"

const WIDTH: usize = 3;

pub struct Shelf;

impl Shelf {
    pub const COLUMNS: usize = WIDTH;

    pub fn row() -> [u8; 3] {
        [7; Self::COLUMNS]
    }

    pub fn pair() -> [u8; 6] {
        [7; Self::COLUMNS + WIDTH]
    }
}

pub fn local(n: usize) -> [usize; 3] {
    const LOCAL: usize = 2;
    [n; LOCAL + 1]
}

pub fn generic<const N: usize>() -> [u8; N] {
    [7; N]
}

const fn width() -> usize {
    WIDTH
}

pub fn by_call() -> [u8; 3] {
    [7; width()]
}
