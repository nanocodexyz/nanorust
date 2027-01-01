// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/items/src"
// RUN: printf '[package]\nname="c60_w4_nanocode_bin"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nitems={path="items"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="items"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/items/Cargo.toml"
// RUN: sed -n 's|^//DEP: ||p' "%s" > "%t.dir/items/src/lib.rs"
// RUN: sed -n '/^pub mod serde {/,/^}/p; /^mod mini_json {/,/^}/p' "%S/c51_derive_serde.rs" > "%t.dir/src/main.rs"
// RUN: grep -v '^//' "%s" >> "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: cd "%t.dir" && timeout 15 "out/debug/c60_w4_nanocode_bin" | %FileCheck "%s"
// CHECK: collections-ok
//DEP: pub struct Factory { pub make: fn() -> u32, pub cache: std::sync::OnceLock<u32> }
//DEP: impl Factory {
//DEP:     pub const fn new(make: fn() -> u32) -> Self { Self { make, cache: std::sync::OnceLock::new() } }
//DEP: }
//DEP: pub struct Items<T>(pub Vec<T>);
//DEP: pub struct Refs<'a, T>(std::slice::Iter<'a, T>);
//DEP: impl<'a, T> IntoIterator for &'a Items<T> {
//DEP:     type Item = &'a T;
//DEP:     type IntoIter = Refs<'a, T>;
//DEP:     fn into_iter(self) -> Refs<'a, T> { Refs(self.0.iter()) }
//DEP: }
//DEP: impl<'a, T> Iterator for Refs<'a, T> {
//DEP:     type Item = &'a T;
//DEP:     fn next(&mut self) -> Option<&'a T> { self.0.next() }
//DEP: }
//DEP: pub struct Owned<T>(std::vec::IntoIter<T>);
//DEP: impl<T> IntoIterator for Items<T> {
//DEP:     type Item = T;
//DEP:     type IntoIter = Owned<T>;
//DEP:     fn into_iter(self) -> Owned<T> { Owned(self.0.into_iter()) }
//DEP: }
//DEP: impl<T> Iterator for Owned<T> {
//DEP:     type Item = T;
//DEP:     fn next(&mut self) -> Option<T> { self.0.next() }
//DEP: }

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashMap, HashSet};
use std::num::NonZeroU32;
use std::pin::Pin;

#[derive(Clone)]
enum State {
    Waiting,
    Ready(String),
}

impl<'de, T: serde::Deserialize<'de>> serde::Deserialize<'de> for Box<T> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        T::deserialize(d).map(Box::new)
    }
}

#[derive(Deserialize)]
struct Nested {
    next: Option<Box<Self>>,
    value: u32,
}

#[derive(Debug)]
struct Broken;

impl std::fmt::Display for Broken {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("broken")
    }
}

impl std::error::Error for Broken {}

fn inner() -> Result<Option<u32>, (String, u64)> {
    Err((String::from("failed"), 17))
}
fn consume(text: &str, id: u64) -> usize {
    text.len() + id as usize
}
fn invoke<T>(f: impl FnOnce() -> T) -> T {
    f()
}
fn folded() -> usize {
    let outcome = invoke(|| {
        inner().map(drop)?;
        Ok(42usize)
    });
    match outcome {
        Ok(n) => n,
        Err((message, id)) => consume(&message, id),
    }
}
struct Capture(u64);
impl std::hash::Hasher for Capture {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        panic!("expected typed hash");
    }
    fn write_u32(&mut self, n: u32) {
        self.0 = n as u64;
    }
}

fn diagnostics() {
    use std::borrow::Cow;
    use std::hash::Hash;
    let mut hash = Capture(0);
    NonZeroU32::new(37).unwrap().hash(&mut hash);
    assert!(hash.0 == 37);
    let a = u8::try_from(256u16).unwrap_err();
    let b = u8::try_from(257u16).unwrap_err();
    assert!(a == b);
    let negative = u8::try_from(-1i16).unwrap_err();
    assert!(negative != a);
    let zero = NonZeroU32::try_from(0u32).unwrap_err();
    assert!(zero != negative && zero != a);
    let left: Cow<'_, str> = Cow::Borrowed("abc");
    let right: Cow<'_, str> = Cow::Owned(String::from("abcd"));
    assert!(left.partial_cmp(&right) == Some(std::cmp::Ordering::Less));
    let (tx, rx) = std::sync::mpsc::channel::<u32>();
    assert!(format!("{tx:?}") == "Sender { .. }");
    drop(rx);
    assert!(tx.send(2).unwrap_err().to_string() == "sending on a closed channel");
    let (tx, _rx) = std::sync::mpsc::sync_channel::<u32>(1);
    assert!(format!("{tx:?}") == "SyncSender { .. }");
    assert!(format!("{:?}", std::thread::current().id()).starts_with("ThreadId("));
}

struct Sum(u32);
impl FromIterator<u32> for Sum {
    fn from_iter<I: IntoIterator<Item = u32>>(values: I) -> Self {
        let mut n = 0;
        for value in values {
            n += value;
        }
        Sum(n)
    }
}
struct First(Option<u32>);
impl FromIterator<u32> for First {
    fn from_iter<I: IntoIterator<Item = u32>>(values: I) -> Self {
        Self(values.into_iter().next())
    }
}
fn fallible() {
    let success = [Ok(3u32), Ok(9)].into_iter().collect::<Result<Sum, u8>>();
    assert!(success.unwrap().0 == 12);
    let failed = [Ok(2u32), Err(String::from("oops")), Ok(5)].into_iter().collect::<Result<Sum, String>>();
    assert!(matches!(failed, Err(e) if e == "oops"));
    let short = [Ok(7u32), Err(8u8)].into_iter().collect::<Result<First, u8>>();
    assert!(short.unwrap().0 == Some(7));
    assert!([Some(8u32), None].into_iter().collect::<Option<Sum>>().is_none());
}

use std::sync::OnceLock;
fn get<'a>(m: Option<&OnceLock<&'a u32>>) -> &'a u32 {
    m.and_then(OnceLock::get).expect("init")
}
struct Kind(usize);
impl std::str::FromStr for Kind {
    type Err = ();
    fn from_str(_: &str) -> Result<Self, ()> { Ok(Kind(10)) }
}
struct Wrapped { kind: Kind }
fn build(value: Result<String, ()>) -> Result<Wrapped, String> {
    let kind = match value {
        Ok(s) => s.parse().map_err(|()| s)?,
        Err(_) => Kind(0),
    };
    Ok(Wrapped { kind })
}
fn object(v: u32) -> u32 { v+1 }
macro_rules! nested {
    ($val:expr) => {{
        let mut object = 7u32;
        object += $val;
        object
    }};
}
fn axis() -> u32 { nested!(object(3)) }
fn hygiene() {
    assert!(axis() == 11);
    let mut s=String::from("init");
    std::fmt::Write::write_str(&mut s, "data").unwrap();
    assert!(s == "initdata");
}

fn main() {
    hygiene();
    assert!(build(Ok(String::from("y"))).unwrap().kind.0 == 10);
    let x=17u32;
    let lock=OnceLock::new();
    lock.set(&x).unwrap();
    assert!(*get(Some(&lock)) == 17);
    fallible();
    diagnostics();
    assert!(folded() == 23);
    static FACTORY: items::Factory = items::Factory::new(|| 77);
    assert!((FACTORY.make)() == 77);
    let listener = std::os::unix::net::UnixListener::bind("test.sock").unwrap();
    let client = std::os::unix::net::UnixStream::connect("test.sock").unwrap();
    let peer = listener.incoming().next().unwrap().unwrap();
    drop((client, peer, listener));
    std::fs::remove_file("test.sock").unwrap();
    assert!([1u32, 2].into_iter().eq(items::Items(vec![1u32, 2])));
    assert!(![1u32, 2].into_iter().eq(items::Items(vec![2u32, 1])));
    let mut set = HashSet::from([7u128, 5, 7, 2]);
    assert!(set.len() == 3);
    set.reserve(100);
    let large = set.capacity();
    set.shrink_to_fit();
    assert!(set.capacity() < large && set.capacity() >= set.len());
    assert!(set.contains(&5) && set.contains(&7) && set.contains(&2));
    let mut map = HashMap::from([(1u32, String::from("first")), (1, String::from("last")), (3, String::from("third"))]);
    map.reserve(60);
    let large = map.capacity();
    map.shrink_to_fit();
    assert!(map.capacity() < large && map.len() == 2);
    assert!(map.get(&1).unwrap().as_str() == "last");
    map.clear();
    map.shrink_to_fit();
    assert!(map.capacity() == 0);
    map.insert(4, String::from("four"));
    assert!(map.get(&4).unwrap().as_str() == "four");
    let mut copy = HashSet::new();
    copy.extend(Some(&set).into_iter().flatten().copied());
    assert!(copy == set);
    let mut tree = BTreeSet::new();
    tree.extend(copy);
    tree.extend(Some(items::Items(vec![3u128, 4])).into_iter().flatten());
    let extras = items::Items(vec![6u128, 9]);
    let merged = tree.iter().chain(&extras).copied().collect::<BTreeSet<_>>();
    assert!(merged.len() == 7 && merged.contains(&9));
    let mut more = BTreeSet::from([6u128, 9]);
    assert!(tree.is_disjoint(&more));
    more.insert(5);
    assert!(!tree.is_disjoint(&more));
    tree.append(&mut more);
    assert!(more.is_empty() && tree.len() == 7 && tree.contains(&9));

    let mut heap = BinaryHeap::new();
    for n in [2i32, 8, -3, 9, 9, 5] {
        heap.push(Reverse(n));
    }
    let result = heap.into_sorted_vec();
    assert!(result.len() == 6 && result[0].0 == 9 && result[1].0 == 9 && result[2].0 == 8);
    assert!(result[3].0 == 5 && result[4].0 == 2 && result[5].0 == -3);
    assert!(BinaryHeap::<u32>::new().into_sorted_vec().is_empty());
    let mut single = BinaryHeap::new();
    single.push(27u32);
    assert!(single.into_vec()[0] == 27);

    let mut state = State::Waiting;
    State::Ready(String::from("done")).clone_into(&mut state);
    assert!(matches!(state, State::Ready(s) if s == "done"));
    let item = mini_json::from_str::<Nested>(r#"{"value":5,"next":{"value":9,"next":null}}"#).unwrap();
    assert!(item.value == 5 && item.next.unwrap().value == 9);
    let (a, b) = Some((String::from("value"), 8u64)).unzip();
    assert!(a.unwrap().as_str() == "value" && b == Some(8));
    let (a, b) = None::<(u32, u8)>.unzip();
    assert!(a.is_none() && b.is_none());
    let second = std::time::Duration::from_secs(1);
    let tick = std::time::Duration::from_nanos(1);
    assert!(second.checked_sub(tick).unwrap().subsec_nanos() == 999_999_999);
    assert!(tick.checked_sub(second).is_none());
    assert!(tick.saturating_sub(second).is_zero());
    assert!(second.checked_add(tick).unwrap().subsec_nanos() == 1);
    let n = NonZeroU32::new(3).unwrap();
    assert!(n.checked_add(9).unwrap().get() == 12);
    assert!(n.checked_add(u32::MAX).is_none());
    let data = [10u8, 20, 30];
    let short = &data[..1] as *const [u8];
    let long = &data[..] as *const [u8];
    assert!(std::ptr::addr_eq(short, long) && !std::ptr::eq(short, long));
    assert!(std::ptr::addr_eq(short, data.as_ptr()));
    let results: [Result<(), u32>; 2] = [Ok(()), Err(7)];
    assert!(results.into_iter().find(Result::is_err) == Some(Err(7)));
    let error: Box<dyn std::error::Error + Send + Sync> = Box::new(Broken);
    assert!(error.to_string() == "broken");
    let futures: Vec<Pin<Box<dyn Future<Output = u32>>>> = [1u32, 2].into_iter().map(|n| Box::pin(async move { n }) as _).collect();
    assert!(futures.len() == 2);
    println!("collections-ok");
}
