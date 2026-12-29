// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bound_projector"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/Project(first)/Project(first::<bool, bool>)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::ops::RangeBounds;

struct Table<T>(T);
struct Project<F>(F);

trait Locate<T> {}

impl<T, K, F: Fn(&T) -> &K> Locate<T> for Project<F> {}

impl<T> Table<T> {
    fn find(&self, _: impl Locate<T>) -> &T {
        &self.0
    }

    fn range<Q, R: RangeBounds<Q>>(&self, _: &R) -> &T {
        &self.0
    }
}

fn first<K, V>(pair: &(K, V)) -> &K {
    &pair.0
}

pub fn find<K, V>(pair: (K, V)) {
    let table = Table(pair);
    let _ = table.find(Project(first));
}

pub fn range<Q, R: RangeBounds<Q>>(item: Q, bounds: R) {
    let table = Table(item);
    let _ = table.range(&bounds);
}
