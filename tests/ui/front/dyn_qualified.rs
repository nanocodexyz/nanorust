// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dyn_qualified"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/<dyn Scale<u16>>/<dyn Scale<u32>>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::pick: Unsupported("qualified path"
// RUN: sed 's/<dyn Scale<u16>>/<dyn Scale<u8>>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=RETURN
// RETURN: crate::pick: Type("mismatched types: expected usize, found bool"

pub trait Scale<T> {}

impl dyn Scale<u8> {
    pub fn unit() -> bool {
        false
    }
}

impl dyn Scale<u16> {
    pub fn unit() -> usize {
        7
    }
}

pub fn pick() -> usize {
    <dyn Scale<u16>>::unit()
}
