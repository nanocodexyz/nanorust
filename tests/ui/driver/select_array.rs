// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="select_array"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(x: bool) -> u64 { std::hint::select_unpredictable(x, 1u64, 2u32) }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::hint::select_unpredictable;
use std::sync::Arc;

pub enum Link<T> {
    Leaf(Arc<T>),
    Branch(Arc<[Option<Link<T>>; 32]>),
}

impl<T> Clone for Link<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Leaf(leaf) => Self::Leaf(Arc::clone(leaf)),
            Self::Branch(branch) => Self::Branch(Arc::clone(branch)),
        }
    }
}

pub fn replace(a: &mut [Option<Link<u64>>; 32], b: &[Option<Link<u64>>; 32]) {
    a.clone_from(b);
}

pub fn index(found: bool, a: usize, b: usize) -> usize {
    select_unpredictable(found, a, b)
}

pub fn pick(found: bool, item: &u64) -> Option<&u64> {
    select_unpredictable(found, Some(item), None)
}

pub fn owned(first: bool, a: Arc<u64>, b: Arc<u64>) -> Arc<u64> {
    select_unpredictable(first, a, b)
}
