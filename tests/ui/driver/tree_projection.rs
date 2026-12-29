// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tree_projection"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/cmp(self.key)/cmp(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use core::borrow::Borrow;
use core::cmp::Ordering;

trait Compare<T> {
    fn compare(&self, item: &T) -> Ordering;
}

struct Query<'a, Q: ?Sized, F> {
    key: &'a Q,
    project: F,
}

impl<T, K, Q, F> Compare<T> for Query<'_, Q, F>
where
    K: Borrow<Q>,
    Q: Ord + ?Sized,
    F: Fn(&T) -> &K,
{
    fn compare(&self, item: &T) -> Ordering {
        (self.project)(item).borrow().cmp(self.key)
    }
}

struct Entry<T>(T);

impl<T> Entry<T> {
    fn lookup(&self, query: impl Compare<T>) -> Ordering {
        query.compare(&self.0)
    }
}

fn first<K, V>(pair: &(K, V)) -> &K {
    &pair.0
}

pub fn compare_pair(item: (u64, u8), key: &u64) -> Ordering {
    Entry(item).lookup(Query { key, project: first })
}
