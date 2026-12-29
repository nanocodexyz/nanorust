// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="thread_handle"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/thread_handle"

use std::thread;
fn main() {
    let handle = thread::spawn(|| 12u32);
    let borrowed = handle.thread();
    let id = borrowed.id();
    let owned = borrowed.clone();
    assert!(borrowed.id() == owned.id());
    assert!(handle.join().unwrap() == 12);
    let copy = owned.clone();
    drop(owned);
    assert!(copy.id() == id);
}
