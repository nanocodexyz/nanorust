// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/dep/src" "%t.dir/src"
// RUN: printf '[package]\nname="c59_w3_code_mode_runtime"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nreceiver={path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="receiver"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dep/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t.dir/dep/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c59_w3_code_mode_runtime" | %FileCheck "%s"
// CHECK: runtime-ok

// LIB-BEGIN
pub struct Closed<T>(pub T);

impl<T> std::fmt::Display for Closed<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("closed")
    }
}

pub trait Sink<T> {
    fn flush(&mut self) -> T;
}

pub trait SinkExt<T>: Sink<T> {
    fn finish(&mut self) -> T {
        self.flush()
    }
}

impl<S: Sink<T>, T> SinkExt<T> for S {}

pub trait Source {
    type Item;
    fn take(self) -> Self::Item;
}

#[derive(Default)]
pub struct Batch(pub Vec<u32>);

impl Extend<u32> for Batch {
    fn extend<I: IntoIterator<Item = u32>>(&mut self, items: I) {
        for item in items {
            self.0.push(item);
        }
    }
}
pub struct Entries<T>(pub Vec<T>);
impl<T> FromIterator<T> for Entries<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        Self(items.into_iter().collect())
    }
}

const fn count(s: &[u8], dest: &mut [u8]) -> usize {
    let mut end = 0;
    let mut index = 0;
    while index < s.len() {
        let x = s[index];
        index += 1;
        if x.is_ascii_whitespace() { continue; }
        if end < dest.len() { dest[end] = x; }
        end += 1;
    }
    end
}
pub const fn size(s: &str) -> usize { count(s.as_bytes(), &mut []) }
pub const fn copy<const N: usize>(s: &str) -> [u8; N] {
    let mut a = [0; N];
    assert!(count(s.as_bytes(), &mut a) == N);
    a
}
use std::pin::Pin;
use std::ops::DerefMut;
pub trait Stream {}
impl<T: DerefMut> Stream for Pin<T> where T::Target: Stream {}
pub trait StreamExt: Stream {
    fn map(self) -> u32 where Self: Sized { 13 }
}
impl<T: Stream + ?Sized> StreamExt for T {}
pub trait FutureExt: Future {
    fn map(self) -> u32 where Self: Sized { 37 }
}
impl<T: Future + ?Sized> FutureExt for T {}

pub struct Apply<S, F>(pub S, pub F);

pub trait Evaluate {
    type Output;
    fn evaluate(self) -> Self::Output;
}

impl<S: Source, F, R> Evaluate for Apply<S, F>
where
    F: FnOnce(S::Item) -> R,
{
    type Output = R;
    fn evaluate(self) -> R {
        (self.1)(self.0.take())
    }
}
pub enum Choice<A, B> {
    First(A),
    Second(B),
}

impl<A, B> Future for Choice<A, B>
where
    A: Future + Unpin,
    B: Future<Output = A::Output> + Unpin,
{
    type Output = A::Output;
    fn poll(self: Pin<&mut Self>, cx: &mut std::task::Context<'_>) -> std::task::Poll<Self::Output> {
        match self.get_mut() {
            Self::First(a) => Pin::new(a).poll(cx),
            Self::Second(b) => Pin::new(b).poll(cx),
        }
    }
}
// LIB-END

use receiver::{Apply, Batch, Closed, Entries, Evaluate, Sink, SinkExt, Source};
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::future::{Future, pending, ready};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::panic::AssertUnwindSafe;
use std::pin::Pin;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

struct Input;

impl Source for Input {
    type Item = Result<u32, u8>;
    fn take(self) -> Self::Item {
        Ok(19)
    }
}

fn consume<S: Source<Item = Result<u32, E>>, E>(source: S) -> u32 {
    source.take().unwrap_or(0)
}

fn forward<S: Source<Item = Result<u32, E>>, E>(source: S) -> u32 {
    consume(source)
}

impl Sink<u32> for Input {
    fn flush(&mut self) -> u32 { 11 }
}

fn flush<S: Sink<T>, T>(mut sink: S) {
    let _ = sink.finish();
}

fn success<E>() -> impl Future<Output = Result<u32, E>> {
    ready(Ok(7))
}

fn wait() -> Pin<Box<dyn Future<Output = ()>>> {
    Box::pin(pending())
}

trait ReadCount {
    fn read(&self) -> u32;
}

struct Reader(u32);

impl ReadCount for Reader {
    fn read(&self) -> u32 { self.0 }
}

impl Reader {
    fn plus(&self, n: u32) -> u32 { self.0 + n }
}

fn duplicate(nested: &Arc<Arc<dyn ReadCount>>) -> Arc<dyn ReadCount> {
    Arc::clone(&nested.clone())
}

struct Pair {
    label: String,
    total: u32,
}

fn combine(left: u32, right: u32) -> u32 {
    left + right
}

struct Pause(bool);

impl Future for Pause {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u32> {
        if self.0 {
            Poll::Ready(4)
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

async fn joined() -> Pair {
    Pair {
        label: String::from("kept"),
        total: combine(ready(3u32).await, Pause(false).await),
    }
}

#[derive(Default)]
struct Entry {
    count: u32,
}

static PAIR: std::sync::LazyLock<(String, Entry)> = std::sync::LazyLock::new(Default::default);

fn choose(future: Pin<Box<dyn Future<Output = u32>>>) -> u32 {
    use receiver::{StreamExt, FutureExt};
    future.map()
}

mod serde {
    pub trait Serialize {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error>;
    }

    pub trait Serializer: Sized {
        type Ok;
        type Error;
        fn serialize_unit_variant(self, name: &'static str, index: u32, variant: &'static str) -> Result<Self::Ok, Self::Error>;
    }

    pub mod ser {
        pub trait SerializeMap {}
        pub trait SerializeStruct {}
        pub trait SerializeStructVariant {}
        pub trait SerializeTuple {}
        pub trait SerializeTupleVariant {}
    }
}

struct Index;

impl serde::Serializer for Index {
    type Ok = u32;
    type Error = ();
    fn serialize_unit_variant(self, _: &'static str, index: u32, _: &'static str) -> Result<u32, ()> {
        Ok(index)
    }
}

#[derive(Serialize)]
#[serde(crate = "crate::serde", remote = "Self")]
enum State {
    Ready,
    Pending,
}

impl serde::Serialize for State {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Self::serialize(self, serializer)
    }
}

fn index<T: serde::Serialize>(value: &T) -> u32 {
    value.serialize(Index).unwrap()
}

const fn nested(n: u32) -> u32 {
    if n == 0 {
        1
    } else {
        nested(n - 1) + 1
    }
}

fn pick(first: bool) -> u32 {
    let choice = if first {
        receiver::Choice::First(ready(42u32))
    } else {
        receiver::Choice::Second(pending())
    };
    let mut future = Box::pin(choice);
    let mut cx = Context::from_waker(Waker::noop());
    match Future::poll(future.as_mut(), &mut cx) {
        Poll::Pending => 0,
        Poll::Ready(n) => n,
    }
}

const fn read_text(input: &'static [u8]) -> &'static str {
    let Ok(text) = core::str::from_utf8(input) else { panic!() };
    text
}

fn lazy_bytes() -> &'static [u8; 2] {
    static DATA: std::sync::LazyLock<&'static [u8; 2]> = std::sync::LazyLock::new(|| {
        const LENGTH: usize = receiver::size("a b");
        const VALUE: [u8; LENGTH] = receiver::copy::<LENGTH>("a b");
        static TEXT: &str = read_text(&VALUE);
        assert_eq!(TEXT, "ab");
        static BYTES: [u8; LENGTH] = VALUE;
        &BYTES
    });
    *DATA
}

fn main() {
    let erased: Box<dyn std::any::Any + Send> = Box::new(String::from("retained"));
    let Err(erased) = erased.downcast::<u32>() else { panic!() };
    let Ok(text) = erased.downcast::<String>() else { panic!() };
    assert_eq!(*text, "retained");
    assert_eq!(lazy_bytes(), b"ab");
    let reader: Arc<dyn ReadCount> = Arc::new(Reader(31));
    assert_eq!(duplicate(&Arc::new(reader)).read(), 31);
    let mut poller = Context::from_waker(Waker::noop());
    let value = Arc::new(Reader(19));
    let mut delayed = Box::pin(async move { value.plus(Pause(false).await) });
    assert!(delayed.as_mut().poll(&mut poller).is_pending());
    assert!(matches!(delayed.as_mut().poll(&mut poller), Poll::Ready(23)));
    assert_eq!(pick(true), 42);
    assert_eq!(pick(false), 0);
    const DEPTH: u32 = nested(14);
    assert_eq!(DEPTH, 15);
    let applied = Apply(Input, |result: Result<u32, u8>| result.unwrap_or(0) + 1);
    assert_eq!(applied.evaluate(), 20);
    assert_eq!(index(&State::Ready), 0);
    assert_eq!(index(&State::Pending), 1);
    assert_eq!(PAIR.1.count, 0);
    assert_eq!(Arc::<Entry>::default().count, 0);
    assert_eq!(choose(Box::pin(ready(5u32))), 37);
    const LENGTH: usize = receiver::size("a b");
    const VALUE: [u8; LENGTH] = receiver::copy::<LENGTH>("a b");
    assert_eq!(VALUE, *b"ab");
    let rows = vec![(String::from("a"), vec![String::from("b")])];
    let data: Entries<(Arc<str>, Arc<str>)> = rows.into_iter().flat_map(|(key, vals)| {
        let key: Arc<str> = Arc::from(key);
        vals.into_iter().map(move |v| (Arc::clone(&key), Arc::from(v)))
    }).collect();
    assert_eq!(&*data.0[0].1, "b");
    flush::<_, u32>(Input);
    assert_eq!(forward(Input), 19);
    assert_eq!(Closed(String::from("x")).to_string(), "closed");
    let mut cx = Context::from_waker(Waker::noop());
    assert!(matches!(Box::pin(success::<u8>()).as_mut().poll(&mut cx), Poll::Ready(Ok(7))));
    let mut joined = Box::pin(joined());
    assert!(joined.as_mut().poll(&mut cx).is_pending());
    let Poll::Ready(pair) = joined.as_mut().poll(&mut cx) else { panic!() };
    assert_eq!(pair.label, "kept");
    assert_eq!(pair.total, 7);
    assert!(wait().as_mut().poll(&mut cx).is_pending());
    let inner: Pin<Box<dyn Future<Output = u32>>> = Box::pin(ready(42u32));
    let mut outer = Box::pin(AssertUnwindSafe(inner));
    assert!(matches!(outer.as_mut().poll(&mut cx), Poll::Ready(42)));
    let (weak, text): (Weak<()>, String) = Default::default();
    assert!(weak.upgrade().is_none() && text.is_empty());
    let mut tree = BTreeMap::<Arc<str>, u32>::new();
    tree.insert(Arc::from("abc"), 8);
    assert!(tree.contains_key("abc"));
    assert_eq!(tree.get_key_value("abc").unwrap().1, &8);
    assert_eq!(tree.get("abc"), Some(&8));
    assert_eq!(tree.remove("abc"), Some(8));
    let mut numbers = BTreeMap::new();
    for n in (0u32..32).rev() {
        numbers.insert(n, n + 7);
    }
    let mut actual = DefaultHasher::new();
    numbers.hash(&mut actual);
    let mut expected = DefaultHasher::new();
    32usize.hash(&mut expected);
    for n in 0u32..32 {
        n.hash(&mut expected);
        (n + 7).hash(&mut expected);
    }
    assert_eq!(actual.finish(), expected.finish());
    let mut seen = HashSet::new();
    let x = 7u32;
    let ptr = &x as *const u32;
    assert!(seen.insert(ptr));
    assert!(!seen.insert(ptr));
    let mut queue = VecDeque::new();
    queue.push_back(1u32);
    queue.push_front(2);
    let mut iter = queue.into_iter();
    assert_eq!(iter.next_back(), Some(1));
    assert_eq!(iter.next(), Some(2));
    assert_eq!(iter.next(), None);
    let mut more = VecDeque::new();
    more.push_back(3u32);
    let mut joined: VecDeque<u32> = std::iter::once(2u32).chain(more).collect();
    assert_eq!(joined.pop_front(), Some(2));
    assert_eq!(joined.pop_front(), Some(3));
    let (words, rest): (Vec<_>, Vec<_>) = (0u32..4).partition(|&n| n < 2);
    assert_eq!(words, vec![0, 1]);
    assert_eq!(rest, vec![2, 3]);
    let (left, right) = (0u32..5).partition::<Batch, _>(|&n| n % 2 == 0);
    assert_eq!(left.0, vec![0, 2, 4]);
    assert_eq!(right.0, vec![1, 3]);
    let a = Duration::new(2, 900_000_000);
    assert_eq!(a.saturating_add(a), Duration::new(5, 800_000_000));
    assert_eq!(Duration::MAX.saturating_add(a), Duration::MAX);
    assert_eq!(Duration::new(u64::MAX, 900_000_000).saturating_add(Duration::from_millis(100)), Duration::MAX);
    println!("runtime-ok");
}
