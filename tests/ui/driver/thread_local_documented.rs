// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="thread_local_documented"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '1,/^$/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Some(n)/Some(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

thread_local! {
    /// A slot.
    static SLOT: std::cell::RefCell<Option<u32>> = const { std::cell::RefCell::new(None) };
    /** A separate count. */
    static COUNT: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

pub async fn put(n: u32) {
    SLOT.with(|s| *s.borrow_mut() = Some(n));
    COUNT.set(n);
}

pub async fn run(n: u32) {
    put(n).await
}
