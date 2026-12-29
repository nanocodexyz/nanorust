// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="sync_defaults"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/sync_defaults"

use std::collections::HashMap;
use std::sync::{Condvar, Mutex, RwLock};
use std::time::Duration;

#[derive(Default)]
struct Batch {
    drained: Condvar,
    objects: RwLock<HashMap<u64, u32>>,
}

struct Count(u64);

impl Default for Count {
    fn default() -> Self {
        Self(37)
    }
}

fn main() {
    let batch = Batch::default();
    assert!(batch.objects.read().unwrap().is_empty());
    {
        let mut objects = batch.objects.write().unwrap();
        assert!(objects.insert(5, 23).is_none());
    }
    assert!(batch.objects.read().unwrap().get(&5) == Some(&23));
    assert!(Batch::default().objects.read().unwrap().is_empty());

    let count: RwLock<Count> = RwLock::default();
    assert!(count.read().unwrap().0 == 37);
    let explicit = RwLock::new(Count(11));
    assert!(explicit.into_inner().unwrap().0 == 11);

    batch.drained.notify_all();
    let lock = Mutex::new(17u32);
    let guard = lock.lock().unwrap();
    let (guard, result) = batch.drained.wait_timeout(guard, Duration::ZERO).unwrap();
    assert!(result.timed_out());
    assert!(*guard == 17);
    Condvar::default().notify_one();
}
