// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="sync_library_calls"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(x: u64, h: &mut u64) { core::hash::Hash::hash(&x, h) }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;
use std::thread::ThreadId;

pub mod waker {
    pub struct AtomicWaker(pub u64);
}

pub fn single(w: &Arc<waker::AtomicWaker>) -> BTreeMap<u64, Arc<waker::AtomicWaker>> {
    BTreeMap::from([(0u64, Arc::clone(w))])
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Owner {
    Task(u64),
    Thread(ThreadId),
}

pub fn claimed(map: &HashMap<Owner, u64>, owner: &Owner) -> bool {
    map.contains_key(owner)
}

pub mod wakes {
    use std::collections::HashMap;

    pub struct Lane(pub usize);

    pub fn lookup<'a>(map: &'a HashMap<&'static str, Lane>, query: &str) -> Option<(&'a &'static str, &'a Lane)> {
        map.get_key_value(query)
    }
}

std::thread_local! {
    static PARTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub fn parts() -> u64 {
    PARTS.get()
}

pub fn count() {
    PARTS.set(PARTS.get() + 1);
}
