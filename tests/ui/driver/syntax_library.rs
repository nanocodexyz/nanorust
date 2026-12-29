// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="syntax_library"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(c: char) -> Vec<u8> { c.into() }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::collections::BTreeMap;
use std::fmt;
use std::sync::{Arc, Weak};

type Table = BTreeMap<Vec<u8>, Vec<u8>>;

#[derive(PartialEq)]
pub struct Shared(pub Arc<Table>);

pub fn equal(a: &Shared, b: &Shared) -> bool {
    a == b
}

pub fn strong_ptr(a: &Arc<Table>) -> *const Table {
    Arc::as_ptr(a)
}

pub fn weak_ptr(a: &Weak<Table>) -> *const Table {
    a.as_ptr()
}

pub fn same(a: &Arc<Table>, b: &Weak<Table>) -> bool {
    std::ptr::eq(Arc::as_ptr(a), b.as_ptr())
}

pub fn debug(a: &Weak<Table>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(a, f)
}

pub fn from_byte(byte: u8) -> String {
    char::from(byte).into()
}

pub fn strings() -> (String, String, String, String) {
    ('x'.into(), 'é'.into(), '€'.into(), '🦀'.into())
}
