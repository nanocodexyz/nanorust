// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="unix_listener_bind"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/unix_listener_bind"

use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;

fn expect_error(path: &str, kind: ErrorKind) {
    match UnixListener::bind(path) {
        Ok(_) => panic!("unexpected listener"),
        Err(e) => assert!(e.kind() == kind),
    }
}

fn main() {
    expect_error("sock\0suffix", ErrorKind::InvalidInput);
    let long = "x".repeat(108);
    expect_error(&long, ErrorKind::InvalidInput);
    let max = "x".repeat(107);
    let at_limit = UnixListener::bind(max.clone()).unwrap();
    expect_error(&max, ErrorKind::AddrInUse);
    drop(at_limit);
    std::fs::remove_file(max).unwrap();
    let path = "sock";
    let listener = UnixListener::bind(path).unwrap();
    expect_error(path, ErrorKind::AddrInUse);
    let mut client = UnixStream::connect(path).unwrap();
    let (mut peer, _) = listener.accept().unwrap();
    client.write_all(b"ok").unwrap();
    let mut reply = [0u8; 2];
    peer.read_exact(&mut reply).unwrap();
    assert!(reply.as_slice() == b"ok".as_slice());
    drop(listener);
    std::fs::remove_file(path).unwrap();
    let _next = UnixListener::bind(Path::new(path)).unwrap();
    std::fs::remove_file(path).unwrap();
}
