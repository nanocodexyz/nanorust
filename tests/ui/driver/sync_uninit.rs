// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="sync_uninit"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(a: &mut [u32], b: &mut [u64]) { a.swap_with_slice(b) }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::mem::{needs_drop, MaybeUninit};
use std::sync::Arc;

pub struct Node<T>(pub u64, pub T);

fn allocate<T>(value: T) -> Arc<T> {
    let mut slot = Arc::<T>::new_uninit();
    Arc::get_mut(&mut slot).unwrap().write(value);
    unsafe { slot.assume_init() }
}

pub fn node(value: Node<Arc<str>>) -> Arc<Node<Arc<str>>> {
    allocate(value)
}

pub fn exchange(a: &mut [MaybeUninit<Node<Arc<str>>>], b: &mut [MaybeUninit<Node<Arc<str>>>]) {
    a.swap_with_slice(b);
}

pub fn empty_elements(a: &mut [()], b: &mut [()]) {
    a.swap_with_slice(b);
}

fn drops<T>() -> bool {
    needs_drop::<T>()
}

pub fn flags() -> (bool, bool, bool) {
    (drops::<Node<Arc<str>>>(), drops::<MaybeUninit<Node<Arc<str>>>>(), drops::<u64>())
}
