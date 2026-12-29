// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="once_lock_conversion"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/once_lock_conversion"
// RUN: printf 'pub fn wrong<T>(value: T) -> std::sync::OnceLock<u64> { value.into() }\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::wrong: Unsupported("method not found"

use std::sync::OnceLock;

pub fn cell(n: u64) -> OnceLock<u64> {
    n.into()
}

fn wrap<T>(value: T) -> OnceLock<T> {
    value.into()
}

fn main() {
    let mut lock = cell(4294967303);
    assert_eq!(*lock.get().unwrap(), 4294967303u64);
    assert_eq!(lock.set(4).unwrap_err(), 4u64);
    assert_eq!(lock.take().unwrap(), 4294967303u64);
    assert!(lock.get().is_none());
    assert!(lock.set(9).is_ok());
    assert_eq!(*lock.get().unwrap(), 9u64);
    let from = OnceLock::from(0u64);
    assert_eq!(*from.get().unwrap(), 0u64);
    let mut owned = wrap(String::from("moved"));
    assert!(owned.take().unwrap() == "moved");
    assert!(owned.take().is_none());
    let unit: OnceLock<()> = Into::into(());
    assert!(unit.get().is_some());
}
