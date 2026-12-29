// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="udp_addr"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: nm -u "%t.dir"/target/native/debug/cache/udp_addr-*.o | %FileCheck "%s"
// CHECK-DAG: U {{.*}}UdpSocket4bind5inner
// CHECK-DAG: U {{.*}}UdpSocket7connect5inner

use std::io;
use std::net::{IpAddr, SocketAddr, UdpSocket};

pub fn same_family(ip: &IpAddr, addr: &SocketAddr) -> bool {
    ip.is_ipv6() == addr.is_ipv6()
}

pub fn same_v4(ip: &IpAddr, addr: &SocketAddr) -> bool {
    IpAddr::is_ipv4(ip) == SocketAddr::is_ipv4(addr)
}

pub fn bind(addr: SocketAddr) -> io::Result<UdpSocket> {
    UdpSocket::bind(addr)
}

pub fn connect(socket: &UdpSocket, addr: SocketAddr) -> io::Result<()> {
    socket.connect(addr)
}

pub fn connect_explicit(socket: &UdpSocket, addr: SocketAddr) -> io::Result<()> {
    UdpSocket::connect(socket, addr)
}
