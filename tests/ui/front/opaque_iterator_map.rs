// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="opaque_iterator_map"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/map(Items::new)/map(Items::<u16>::new)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=CONFLICT
// RUN: sed 's/Iterator<Item = Result<u64, u8>>/Iterator/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=AMBIGUOUS
// CONFLICT: mismatched types: expected {{.*}}Result<u64, u8>, found {{.*}}Result<u16, u8>
// AMBIGUOUS: ::values: Unsupported("type annotations needed"

use std::marker::PhantomData;

struct Items<'a, T>(&'a [u8], PhantomData<T>);

impl<'a, T> Items<'a, T> {
    fn new(input: &'a [u8]) -> Self {
        Self(input, PhantomData)
    }
}

impl<T> Iterator for Items<'_, T> {
    type Item = Result<T, u8>;

    fn next(&mut self) -> Option<Self::Item> {
        None
    }
}

pub struct Source<'a>(Option<&'a [u8]>);

impl<'a> Source<'a> {
    pub fn values(&self) -> Option<impl Iterator<Item = Result<u64, u8>> + 'a> {
        self.0.map(Items::new)
    }
}

pub fn direct<T>(input: &[u8]) -> impl Iterator<Item = Result<T, u8>> {
    Items::new(input)
}
