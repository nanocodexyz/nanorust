// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tcp_listener_bind_addr"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tcp_listener_bind_addr"

use std::net::{SocketAddr, TcpListener};

fn bind(addr: SocketAddr) -> std::io::Result<TcpListener> {
    TcpListener::bind(addr)
}

fn main() {
    const EADDRINUSE: i32 = 98;
    let addr: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let listener = bind(addr).unwrap();
    let assigned = listener.local_addr().unwrap();
    assert!(assigned.ip() == addr.ip());
    assert!(assigned.port() != 0);
    match bind(assigned) {
        Ok(_) => panic!("duplicate bind succeeded"),
        Err(e) => assert!(e.raw_os_error() == Some(EADDRINUSE)),
    }
}
