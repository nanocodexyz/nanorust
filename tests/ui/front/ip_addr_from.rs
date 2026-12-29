// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="ip_addr_from"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/ip_addr_from"

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

enum Address {
    Short(Ipv4Addr),
    Long(Ipv6Addr),
}

impl From<Address> for IpAddr {
    fn from(value: Address) -> Self {
        match value {
            Address::Short(a) => Self::from(a),
            Address::Long(a) => Self::from(a),
        }
    }
}

fn main() {
    let v4 = Ipv4Addr::from([192, 0, 2, 19]);
    let v6 = Ipv6Addr::from([0x2001u16, 0xdb8, 3, 4, 5, 6, 7, 0x1234]);
    let a = IpAddr::from(Address::Short(v4));
    let b = IpAddr::from(Address::Long(v6));
    match a {
        IpAddr::V4(ip) => assert!(ip.octets() == [192, 0, 2, 19]),
        _ => panic!(),
    }
    match b {
        IpAddr::V6(ip) => assert!(ip.segments() == [0x2001u16, 0xdb8, 3, 4, 5, 6, 7, 0x1234]),
        _ => panic!(),
    }
    let c: IpAddr = v6.into();
    assert!(c.is_ipv6());
}
