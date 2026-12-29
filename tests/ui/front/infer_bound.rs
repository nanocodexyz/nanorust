// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="infer_bound"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'impl From<[u8; 4]> for Tag { fn from(_: [u8; 4]) -> Self { Tag([0; 3]) } }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::pick: Unsupported("type annotations needed"
// RUN: sed 's/T: From/T: Required + From/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: echo 'pub trait Required {}' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"

pub struct Tag([u8; 3]);

impl From<[u8; 3]> for Tag {
    fn from(x: [u8; 3]) -> Self {
        Tag(x)
    }
}

pub fn build<T: From<[u8; N]>, const N: usize>() -> T {
    T::from([0; N])
}

pub fn pick() -> Tag {
    let x = build();
    x
}
