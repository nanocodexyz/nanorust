// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tls_cell"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tls_cell"

use std::cell::Cell;
use std::sync::Arc;
thread_local! {
    static CACHE: Cell<Option<Arc<u32>>> = const { Cell::new(None) };
    static SKIP: Cell<usize> = panic!("initializer ran");
}
fn main() {
    SKIP.set(42);
    assert!(SKIP.take() == 42 && SKIP.take() == 0);
    let count = Arc::new(9u32);
    assert!(CACHE.take().is_none());
    CACHE.set(Some(count.clone()));
    assert!(Arc::strong_count(&count) == 2);
    CACHE.set(Some(count.clone()));
    assert!(Arc::strong_count(&count) == 2);
    let saved = CACHE.take().unwrap();
    assert!(Arc::ptr_eq(&saved, &count));
    assert!(CACHE.take().is_none());
    drop(saved);
    assert!(Arc::strong_count(&count) == 1);
}
