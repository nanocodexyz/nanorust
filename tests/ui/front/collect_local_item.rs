// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="collect_local_item"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/items.into_iter()/items.into_iter().map(|_| false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::marker::PhantomData;

pub struct Bag<A>(Vec<A>);

impl<A> FromIterator<A> for Bag<A> {
    fn from_iter<I: IntoIterator<Item = A>>(source: I) -> Self {
        Self(Vec::from_iter(source))
    }
}

pub trait Visitor {
    type Value;
}

pub struct Sequence<A>(PhantomData<A>);

impl<A> Visitor for Sequence<A> {
    type Value = Vec<A>;
}

pub trait Source {
    fn read<V: Visitor>(self, visitor: V) -> Result<V::Value, ()>;
}

pub fn decode<A, D: Source>(source: D) -> Result<Bag<A>, ()> {
    let items = source.read(Sequence(PhantomData))?;
    Ok(items.into_iter().collect())
}
