// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="rwlock_try_write"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/rwlock_try_write"

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Mutex, RwLock, TryLockError};

struct Shard {
    count: u64,
}

fn main() {
    let lock = RwLock::new(Shard { count: 40 });
    {
        let r = lock.read().unwrap();
        assert!(matches!(lock.try_write(), Err(TryLockError::WouldBlock)));
        assert!(r.count == 40);
    }
    {
        let mut w = lock.try_write().unwrap();
        w.count += 1;
        assert!(matches!(lock.try_write(), Err(TryLockError::WouldBlock)));
        assert!(w.count == 41);
    }
    if let Ok(mut w) = lock.try_write() {
        w.count += 1;
    }
    assert!(lock.read().unwrap().count == 42);

    let result = catch_unwind(AssertUnwindSafe(|| {
        let mut w = lock.try_write().unwrap();
        w.count = 43;
        panic!("intentional poison");
    }));
    assert!(result.is_err());
    match lock.try_write() {
        Err(TryLockError::Poisoned(err)) => {
            let w = err.into_inner();
            assert!(w.count == 43);
            assert!(matches!(lock.try_write(), Err(TryLockError::WouldBlock)));
        }
        _ => panic!("missing poison"),
    }
    assert!(matches!(lock.try_write(), Err(TryLockError::Poisoned(_))));

    let mutex = Mutex::new(7u32);
    {
        let mut guard = mutex.try_lock().unwrap();
        assert!(matches!(mutex.try_lock(), Err(TryLockError::WouldBlock)));
        *guard += 1;
    }
    assert!(*mutex.try_lock().unwrap() == 8);
}
