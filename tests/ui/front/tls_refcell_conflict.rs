// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tls_refcell_conflict"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sh -c 'ulimit -c 0; if "$1" >"$2" 2>&1; then exit 1; fi; grep -F "already borrowed" "$2"' _ "%t.dir/target/debug/tls_refcell_conflict" "%t.out"

use std::cell::RefCell;

thread_local! {
    static VALUE: RefCell<i32> = const { RefCell::new(0) };
}

fn main() {
    VALUE.with_borrow(|_| VALUE.set(2));
}
