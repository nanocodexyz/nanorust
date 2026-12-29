// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tcp_connect_host_port"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/tcp_connect_host_port"

use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};

fn connect(host: &str, port: u16) -> std::io::Result<TcpStream> {
    TcpStream::connect((host, port))
}

fn exchange(listener: &TcpListener, host: &str, port: u16) {
    let mut stream = connect(host, port).unwrap();
    let (mut peer, _) = listener.accept().unwrap();
    stream.write_all(b"ok").unwrap();
    let mut bytes = [0u8; 2];
    peer.read_exact(&mut bytes).unwrap();
    assert!(bytes == [b'o', b'k']);
    drop(stream);
    assert!(peer.read(&mut bytes).unwrap() == 0);
}

fn main() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    assert!(port != 0);
    exchange(&listener, "127.0.0.1", port);
    exchange(&listener, "localhost", port);
    match connect("127.0.0.1\0ignored", port) {
        Ok(_) => panic!("truncated host"),
        Err(e) => assert!(e.kind() == ErrorKind::InvalidInput),
    }
    drop(listener);
    match connect("127.0.0.1", port) {
        Ok(_) => panic!("closed listener"),
        Err(e) => assert!(e.kind() == ErrorKind::ConnectionRefused),
    }
}
