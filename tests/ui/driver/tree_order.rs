// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tree_order"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/cmp(key)/cmp(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use core::cmp::Ordering;

trait Compare<T> {
    fn compare(&self, left: &T, right: &T) -> Ordering;
}

struct By<F>(F);

impl<T, K: Ord, F: Fn(&T) -> &K> Compare<T> for By<F> {
    fn compare(&self, left: &T, right: &T) -> Ordering {
        let key = (self.0)(right);
        (self.0)(left).cmp(key)
    }
}

fn lookup<T>(left: &T, right: &T, query: impl Compare<T>) -> Ordering {
    query.compare(left, right)
}

fn first(pair: &(u64, u8)) -> &u64 {
    &pair.0
}

pub fn compare_pair(left: &(u64, u8), right: &(u64, u8)) -> Ordering {
    lookup(left, right, By(first))
}
