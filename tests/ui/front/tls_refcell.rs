// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tls_refcell"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tls_refcell"

use std::cell::RefCell;

thread_local! {
    static ARGS: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

fn read(index: usize) -> u32 {
    ARGS.with_borrow(|args| args[index])
}

fn main() {
    let old = ARGS.replace(vec![11, 42]);
    assert!(old.is_empty());
    assert!(ARGS.with_borrow(|args| args[0] + read(1)) == 53);
    assert!(ARGS.with_borrow(|_| ARGS.with(|cell| cell.try_borrow_mut().is_err())));
    let saved = ARGS.replace(vec![91]);
    assert!(saved.len() == 2 && read(0) == 91);
    ARGS.set(saved);
    assert!(read(1) == 42);
    ARGS.set(old);
    assert!(ARGS.with_borrow(|args| args.is_empty()));
}
