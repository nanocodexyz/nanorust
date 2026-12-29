// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="shared_debug"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Arc<str>/Arc<Opaque>/g' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

#[repr(transparent)]
pub struct Opaque(str);

#[derive(Debug)]
pub struct Text(pub Arc<str>);

pub fn shared(text: &Arc<str>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(text, f)
}

pub fn local(text: &Rc<str>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(text, f)
}

pub fn bytes(data: &Arc<[u8]>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(data, f)
}
