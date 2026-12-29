// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="types_library"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(v: Vec<u8>) -> std::collections::VecDeque<String> { v.into() }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::collections::{BTreeSet, VecDeque};
use std::fmt;
use std::sync::Arc;

pub fn queue(v: Vec<String>, other: VecDeque<String>) -> VecDeque<String> {
    let mut q: VecDeque<String> = v.into();
    q.extend(other);
    q
}

pub fn lookup<'a>(keys: &'a BTreeSet<&'static str>, key: &str) -> Option<&'a &'static str> {
    keys.get(key)
}

pub fn bytes(text: String) -> Vec<u8> {
    text.into_bytes()
}

#[repr(transparent)]
pub struct Text(str);

pub fn borrow(text: &Arc<Text>) -> &Text {
    std::ops::Deref::deref(text)
}

pub fn release(_a: Arc<Text>, _b: Box<Text>) {}

#[derive(Debug, PartialEq)]
pub struct Number(pub u32);

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

pub fn equal(a: &Arc<Number>, b: &Arc<Number>) -> bool {
    a == b
}

pub fn render(a: &Arc<Number>) -> String {
    a.to_string()
}

pub fn debug(a: &Arc<Number>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(a, f)
}

pub fn display(a: &Arc<str>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Display::fmt(a, f)
}
