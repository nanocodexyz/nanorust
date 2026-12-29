// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="tcp_raw_fd_clone"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tcp_raw_fd_clone"

use std::io::ErrorKind;
use std::net::{TcpListener, TcpStream};
use std::os::fd::{AsRawFd, FromRawFd};

unsafe extern "C" {
    fn socket(domain: i32, kind: i32, protocol: i32) -> i32;
    fn dup(fd: i32) -> i32;
    fn close(fd: i32) -> i32;
}

#[derive(Clone)]
enum Fault {
    Io { kind: ErrorKind },
    Other,
}

fn tcp_fd() -> i32 {
    const AF_INET: i32 = 2;
    const SOCK_STREAM: i32 = 1;
    let fd = unsafe { socket(AF_INET, SOCK_STREAM, 0) };
    assert!(fd >= 0);
    fd
}

fn main() {
    let fault = Fault::Io { kind: ErrorKind::TimedOut };
    assert!(matches!(fault.clone(), Fault::Io { kind: ErrorKind::TimedOut }));
    assert!(matches!(Fault::Other.clone(), Fault::Other));
    let a = tcp_fd();
    let b = tcp_fd();
    let listener = unsafe { TcpListener::from_raw_fd(a) };
    let stream = unsafe { TcpStream::from_raw_fd(b) };
    assert!(listener.as_raw_fd() == a);
    assert!(stream.as_raw_fd() == b);
    drop(listener);
    assert!(unsafe { dup(a) } == -1);
    let alias = unsafe { dup(b) };
    assert!(alias >= 0);
    assert!(unsafe { close(alias) } == 0);
    drop(stream);
    assert!(unsafe { dup(b) } == -1);
}
