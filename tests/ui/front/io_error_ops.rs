// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="io_error_ops"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/pub fn check(e: \&Error) -> bool/pub fn check(e: \&Error) -> u8/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::fmt;
use std::io::{Error, ErrorKind};

#[derive(Debug)]
pub struct Marker;

impl fmt::Display for Marker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("marker")
    }
}

impl std::error::Error for Marker {}

pub fn create() -> Error {
    Error::other(Marker)
}

pub fn check(e: &Error) -> bool {
    e.get_ref().is_some_and(|inner| inner.is::<Marker>())
}

pub fn convert(value: Result<u8, ErrorKind>) -> Result<u8, Error> {
    Ok(value?)
}

pub fn compare(left: Option<ErrorKind>, right: Option<ErrorKind>) -> bool {
    left == right
}
