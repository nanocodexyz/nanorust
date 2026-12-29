// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="shared_display"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(v: &Arc<Payload>) -> u32 { v.to_string() }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::fmt;

#[repr(transparent)]
pub struct Text(str);

#[derive(Debug, PartialEq)]
pub struct Payload(pub u32);

impl fmt::Display for Payload {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, out)
    }
}

// client
use provider::{Payload, Text};
use std::sync::Arc;

#[derive(Debug, PartialEq)]
pub struct Shared(pub Arc<Payload>);

pub fn description(v: &Arc<Payload>) -> String {
    v.to_string()
}

pub fn message(expected: &Arc<str>, actual: &Arc<str>) -> String {
    format!("expected {expected}, received {actual}")
}

pub fn borrow(text: &Arc<Text>) -> &Text {
    std::ops::Deref::deref(text)
}

pub fn release(_a: Arc<Text>, _b: Box<Text>) {}
