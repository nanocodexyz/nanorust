// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="io_error_kind"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/io_error_kind"

use std::io::{Error, ErrorKind};

fn check(code: i32, expected: ErrorKind) {
    let error = Error::from_raw_os_error(code);
    assert!(error.kind() == expected);
    assert!(error.raw_os_error() == Some(code));
}

fn main() {
    check(98, ErrorKind::AddrInUse);
    check(13, ErrorKind::PermissionDenied);
    check(2, ErrorKind::NotFound);
    check(11, ErrorKind::WouldBlock);
    assert!(Error::from_raw_os_error(-1).kind() != ErrorKind::NotFound);
    assert!(Error::from(ErrorKind::InvalidInput).kind() == ErrorKind::InvalidInput);
}
