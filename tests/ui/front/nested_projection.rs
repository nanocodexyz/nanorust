// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="nested_projection"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/access.pair()/access.pair::<bool, V>()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::borrow::Borrow;

pub struct Pairs<K, V>(Vec<(K, V)>);

impl<K, V> FromIterator<(K, V)> for Pairs<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(values: I) -> Self {
        Self(Vec::from_iter(values))
    }
}

pub trait Access {
    type Error;
    fn pair<K, V>(&mut self) -> Result<Option<(K, V)>, Self::Error>;
}

pub fn read<K, V, M: Access>(mut access: M) -> Result<Pairs<K, V>, M::Error> {
    let mut entries = Vec::new();
    while let Some(entry) = access.pair()? {
        entries.push(entry);
    }
    Ok(entries.into_iter().collect())
}

pub struct Query<'a, Q: ?Sized, F> {
    key: &'a Q,
    project: F,
}

pub trait Locate<T> {}

impl<T, K, Q: ?Sized, F> Locate<T> for Query<'_, Q, F>
where
    K: Borrow<Q>,
    F: Fn(&T) -> &K,
{
}

fn first<K, V>(entry: &(K, V)) -> &K {
    &entry.0
}

impl<K, V> Pairs<K, V> {
    fn seek(&self, _: impl Locate<(K, V)>) -> usize {
        self.0.len()
    }

    pub fn find<Q: ?Sized>(&self, key: &Q) -> usize
    where
        K: Borrow<Q>,
    {
        self.seek(Query { key, project: first })
    }

    pub fn revisit(&self, key: &K) -> usize {
        let locate = || Query { key, project: first };
        self.seek(locate()) + self.seek(locate())
    }
}
