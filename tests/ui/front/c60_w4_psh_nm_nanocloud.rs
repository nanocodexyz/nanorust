// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c60_w4_psh_nm_nanocloud"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: mkdir -p "%t.dir/provider/src"
// RUN: printf '[dependencies]\nprovider={path="provider"}\n' >> "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ END PROVIDER/,$d' "%s" > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ END PROVIDER/d' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c60_w4_psh_nm_nanocloud" | %FileCheck "%s"
// CHECK: from-fn-ok
// RUN: sed 's/Iterator<Item = Result<T, E>>/Iterator<Item = Result<E, T>>/' "%t.dir/src/main.rs" > "%t.dir/negative.rs"
// RUN: mv "%t.dir/negative.rs" "%t.dir/src/main.rs"
// RUN: not env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: crate::unfold: Type("mismatched types:

pub mod factory {
    pub trait Make: Sized {
        fn create() -> Self {
            Self::make(9)
        }
        fn make(x: u8) -> Self;
    }
}
pub struct Data(pub u8);
impl factory::Make for Data {
    fn make(x: u8) -> Self {
        Data(x)
    }
}

pub trait Feed {
    type Item;
}
pub struct Source<T, F, Fut>(T, F, Option<Fut>);
impl<T, F, Fut, X> Feed for Source<T, F, Fut>
where
    F: FnMut(T) -> Fut,
    Fut: Future<Output = Option<(X, T)>>,
{
    type Item = X;
}
pub fn source<T, F, Fut, X>(s: T, f: F) -> Source<T, F, Fut>
where
    F: FnMut(T) -> Fut,
    Fut: Future<Output = Option<(X, T)>>,
{
    Source(s, f, None)
}

pub trait Endpoint {
    fn port(&self) -> u16;
}

impl Endpoint for (&str, u16) {
    fn port(&self) -> u16 {
        self.1
    }
}

pub fn selected(endpoint: impl Endpoint) -> u16 {
    endpoint.port()
}

// END PROVIDER

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::pin::Pin;

fn boxed() -> Pin<Box<dyn provider::Feed<Item = Result<u32, u8>>>> {
    let stream = provider::source(0u32, |n| async move { Some((Ok(n), n + 1)) });
    Box::pin(stream)
}

fn unfold<T, E>(mut state: Option<Result<T, E>>) -> impl Iterator<Item = Result<T, E>> {
    core::iter::from_fn(move || state.take())
}

fn wrap<T>(f: impl FnMut() -> Option<T>) -> impl Iterator<Item = T> {
    core::iter::from_fn(f)
}

fn item() -> Option<u32> {
    Some(42)
}

const LOCAL: IpAddr = IpAddr::V4(Ipv4Addr::LOCALHOST);

const fn network(high: u16, low: u16) -> IpAddr {
    IpAddr::V6(Ipv6Addr::new(0, 0, 0, 0, 0, 0xffff, high, low))
}

const ADDRESSES: [IpAddr; 2] = [network(0x7f00, 1), IpAddr::V4(Ipv4Addr::new(1, 2, 3, 4))];

fn localhost() -> IpAddr {
    LOCAL
}

fn addresses(index: usize) -> IpAddr {
    ADDRESSES[index]
}

fn address_map() {
    let mut by_ip = std::collections::HashMap::<IpAddr, usize>::new();
    by_ip.entry(addresses(0)).or_insert(7);
    by_ip.entry(localhost()).or_insert(5);
    let count = by_ip.get_mut(&addresses(0)).unwrap();
    *count += 1;
    assert_eq!(by_ip.remove(&addresses(0)), Some(8));
    assert_eq!(by_ip.remove(&localhost()), Some(5));
}

struct Rules {
    values: std::sync::Arc<[String]>,
}

fn rules(enabled: bool, values: Vec<String>) -> Rules {
    let values = if enabled { values.into() } else { Vec::new().into() };
    Rules { values }
}

fn check_ip() {
    assert!(rules(false, vec![String::from("a")]).values.is_empty());
    let a = SocketAddr::new(localhost(), 8080);
    let b = SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 8080);
    let mut by_socket = std::collections::HashMap::new();
    by_socket.insert(a, 12u32);
    by_socket.insert(b, 99u32);
    assert_eq!(by_socket.get(&a), Some(&12));
    assert_eq!(by_socket.get(&b), Some(&99));
    address_map();
    assert_eq!(addresses(0).to_canonical(), localhost());
    assert_eq!(addresses(1).to_canonical(), addresses(1));
    let v6 = Ipv6Addr::new(0, 0, 0, 0, 0, 0xffff, 0x0102, 0x0304);
    assert_eq!(v6.to_ipv4_mapped().unwrap().octets(), [1, 2, 3, 4]);
    let other = Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0x0102, 0x0304);
    assert!(other.to_ipv4_mapped().is_none());
    assert_eq!(IpAddr::V6(other).to_canonical(), IpAddr::V6(other));
}

#[derive(Debug)]
struct Cause {
    source: Option<Box<dyn std::error::Error + Send + Sync>>,
}

fn check_fmt() {
    let err = u8::try_from(256u32).unwrap_err();
    assert_eq!(format!("{err:?}"), "TryFromIntError(())");
    let cause = Cause {
        source: Some(Box::new(err)),
    };
    assert_eq!(format!("{cause:?}"), "Cause { source: Some(TryFromIntError(())) }");
}

fn main() {
    use provider::{Data, factory::Make};
    assert_eq!(Data::create().0, 9);
    assert_eq!(provider::selected(("host", 8080)), 8080);
    drop(boxed());
    check_fmt();
    check_ip();
    assert_eq!(core::iter::from_fn(item).next(), Some(42));
    let mut iter = unfold(Some(Ok::<u32, u8>(41)));
    assert_eq!(iter.next(), Some(Ok(41)));
    assert_eq!(iter.next(), None);
    let mut it = wrap(|| Some(8u8));
    assert_eq!(it.next(), Some(8));
    println!("from-fn-ok");
}
