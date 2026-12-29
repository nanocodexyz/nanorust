// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ reader/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ reader/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad(v: Box<[u8]>) -> Arc<str> { v.into() }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::sync::Arc;

pub fn share<T: ?Sized, E>(input: Result<Box<T>, E>) -> Result<Arc<T>, E> {
    input.map(Into::into)
}

// reader
use std::sync::Arc;

pub fn mapped(input: Result<Box<str>, u8>) -> Result<Arc<str>, u8> {
    provider::share(input)
}

pub fn direct(input: Box<str>) -> Arc<str> {
    input.into()
}

pub fn explicit(input: Box<str>) -> Arc<str> {
    Arc::from(input)
}
