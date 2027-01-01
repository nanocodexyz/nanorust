// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/dep/src" "%t.dir/src"
// RUN: printf '[package]\nname="w4c"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nreceiver={path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="receiver"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dep/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t.dir/dep/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/w4c" | %FileCheck "%s"
// CHECK: runtime-ok

// LIB-BEGIN
pub struct Report<T>(pub T);

impl<T: std::fmt::Display> std::fmt::Display for Report<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "report: {}", self.0)
    }
}

#[macro_export]
macro_rules! counter {
    () => {
        27u32
    };
}

pub struct Choice(pub u32);
pub trait First {
    fn choose() -> Self;
}
pub trait Second {
    fn choose() -> Self;
}
impl First for Choice {
    fn choose() -> Self {
        Self(1)
    }
}
impl Second for Choice {
    fn choose() -> Self {
        Self(2)
    }
}

static STATE: std::sync::LazyLock<(String, usize)> = std::sync::LazyLock::new(Default::default);
pub fn state<T>(_: T) -> &'static String {
    &STATE.0
}

pub struct Stream<T>(pub T);
pub trait SendItem<I> {
    fn send(&self) -> I;
}
pub trait SendExt<I>: SendItem<I> {
    fn flush(&self) -> std::future::Ready<Result<I, String>> {
        std::future::ready(Ok(self.send()))
    }
}
impl<T: SendItem<I>, I> SendExt<I> for T {}
impl<T> SendItem<u16> for Stream<T> {
    fn send(&self) -> u16 {
        53
    }
}
pub struct Split<T, I>(pub T, pub std::marker::PhantomData<I>);
pub trait SplitExt: Sized {
    fn split<I>(self) -> Split<Self, I>
    where
        Self: SendItem<I>,
    {
        Split(self, std::marker::PhantomData)
    }
}
impl<T> SplitExt for Stream<T> {}

pub trait Buffer<T> {
    type Error;
    fn push(&mut self, item: T) -> Result<(), Self::Error>;
}

impl Buffer<String> for Stream<usize> {
    type Error = String;
    fn push(&mut self, item: String) -> Result<(), Self::Error> {
        self.0 += item.len();
        Ok(())
    }
}
// LIB-END

use std::borrow::Cow;
use std::error::Error;
use std::fmt::{self, Display};
use std::net::Ipv6Addr;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Waker};

static DEFAULTS: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Entry(u32);
impl Default for Entry {
    fn default() -> Self {
        DEFAULTS.fetch_add(1, Ordering::Relaxed);
        Self(17)
    }
}

fn powers(exponent: u32) {
    assert_eq!(0u32.saturating_pow(0), 1);
    assert_eq!(2u32.saturating_pow(exponent), 1u32 << 31);
    assert_eq!(2u32.saturating_pow(exponent + 1), u32::MAX);
    assert_eq!(2u64.saturating_pow(exponent * 2 + 2), u64::MAX);
    assert_eq!((-3i8).saturating_pow(3), -27);
    assert_eq!((-3i8).saturating_pow(5), i8::MIN);
    assert_eq!((-3i8).saturating_pow(6), i8::MAX);
    assert_eq!((-2i32).saturating_pow(exponent), i32::MIN);
    assert_eq!((-1i64).saturating_pow(u32::MAX), -1);
    assert_eq!(i64::MIN.saturating_mul(-1), i64::MAX);
    assert_eq!(3u16.saturating_mul(7), 21);
}

fn addresses() {
    let good = Ipv6Addr::from([0u16, 0, 0, 0, 0, 65535, 0xc000, 0x0201]);
    assert_eq!(good.to_ipv4_mapped().unwrap().octets(), [192, 0, 2, 1]);
    for n in 0..6 {
        let mut words = good.segments();
        words[n] ^= 1;
        assert!(Ipv6Addr::from(words).to_ipv4_mapped().is_none());
    }
    let mut slot: Option<Entry> = None;
    slot.get_or_insert_default().0 += 1;
    assert_eq!(slot.get_or_insert_default().0, 18);
    assert_eq!(DEFAULTS.load(Ordering::Relaxed), 1);
}

#[repr(align(32))]
#[derive(Debug)]
struct Detail(u32);

impl Display for Detail {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "item {}", self.0)
    }
}

impl Error for Detail {}

impl Drop for Detail {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

struct Empty;
impl Display for Empty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("empty")
    }
}

struct Wrapped(Box<Detail>, Cow<'static, str>);

impl Display for Wrapped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Display::fmt(&self.0, f)?;
        Display::fmt(&self.1, f)
    }
}

fn rendered(value: &dyn Display) -> String {
    value.to_string()
}

fn errors() {
    let boxed: Box<dyn Error + Send + Sync> = Box::new(Detail(19));
    let shared: Arc<dyn Error + Send + Sync> = Arc::from(boxed);
    let other = Arc::clone(&shared);
    drop(shared);
    assert_eq!(DROPS.load(Ordering::Relaxed), 0);
    assert_eq!(other.to_string(), "item 19");
    drop(other);
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);
    let empty: Box<dyn Display> = Box::new(Empty);
    let shared: Arc<dyn Display> = Arc::from(empty);
    assert_eq!(shared.to_string(), "empty");
    assert_eq!(receiver::Report(Detail(7)).to_string(), "report: item 7");
    let mut wrapped = Wrapped(Box::new(Detail(4)), Cow::Borrowed("abc"));
    assert_eq!(wrapped.to_string(), "item 4abc");
    assert_eq!(rendered(&wrapped.0), "item 4");
    assert_eq!(rendered(&wrapped.1), "abc");
    wrapped.1 = Cow::Owned(String::from("xyz"));
    assert_eq!(wrapped.to_string(), "item 4xyz");
}

struct Pause(bool);
impl Future for Pause {
    type Output = Result<u32, u8>;
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Self::Output> {
        if self.0 {
            Poll::Ready(Ok(4))
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

impl Entry {
    fn add(&self, n: u32) -> Result<u32, u8> {
        Ok(self.0 + n)
    }

    async fn refresh(&self) -> Result<u32, u8> {
        if self.add(Pause(false).await?)? == 21 {
            return Ok(42);
        }
        Err(1)
    }
}

fn callback(mut f: impl FnMut(&usize)) {
    let values = [3usize, 7];
    values.iter().for_each(&mut f);
}

fn process() {
    use std::collections::VecDeque;
    use std::io::{self, Write};
    use std::sync::LazyLock;

    let mut bytes = &b"consume"[..];
    assert_eq!(io::copy(&mut bytes, &mut io::sink()).unwrap(), 7);
    assert!(bytes.is_empty());
    assert_eq!(io::sink().write(b"payload").unwrap(), 7);
    let mut queue = VecDeque::with_capacity(4);
    assert!(queue.make_contiguous().is_empty());
    for i in 1..=4 {
        queue.push_back(i);
    }
    queue.pop_front();
    queue.pop_front();
    queue.push_back(5);
    let slice = queue.make_contiguous();
    assert_eq!(slice, &[3, 4, 5]);
    slice[1] = 9;
    assert_eq!(queue.pop_front(), Some(3));
    assert_eq!(queue.pop_front(), Some(9));
    let mut sum = 0;
    callback(|v| sum += *v);
    assert_eq!(sum, 10);
    let text = String::from("value");
    let init: Box<dyn FnOnce() -> usize + Send> = Box::new(move || text.len());
    let lazy: LazyLock<usize, Box<dyn FnOnce() -> usize + Send>> = LazyLock::new(init);
    assert_eq!(*LazyLock::force(&lazy), 5);
    assert_eq!(*LazyLock::force(&lazy), 5);
}

struct Fields {
    group: String,
    stream: Option<String>,
    counter: usize,
}

async fn partial() -> usize {
    let mut fields = Fields {
        group: String::from("abc"),
        stream: Some(String::from("xy")),
        counter: 4,
    };
    let group = fields.group;
    let n = async {
        match fields.stream {
            Some(text) => {
                fields.counter += text.len();
                Pause(false).await.unwrap() as usize
            }
            None => 0,
        }
    }
    .await;
    fields.counter + group.len() + n
}

fn catalog() {
    use std::collections::{BTreeMap, BTreeSet};
    let mut names = BTreeSet::new();
    for n in 0..32 {
        names.insert(format!("item{n}"));
    }
    names.retain(|name| name.len() == 5);
    assert_eq!(names.len(), 10);
    assert!(names.contains("item3"));
    assert!(!names.contains("item22"));
    let mut env = BTreeMap::new();
    env.insert(String::from("KEY"), String::from("value"));
    let mut cmd = std::process::Command::new("not-run");
    cmd.envs(&env);
    assert_eq!(env.len(), 1);
}

struct Flow {
    data: String,
    completion: Pin<Box<dyn Future<Output = usize>>>,
}

async fn nested() -> usize {
    let flow = Flow {
        data: String::from("abc"),
        completion: Box::pin(async { Pause(false).await.unwrap() as usize }),
    };
    let work = async move { async { flow.completion.await }.await };
    let label = flow.data;
    work.await + label.len()
}

mod parent {
    use receiver::counter;

    pub mod child {
        use super::*;
        pub fn count() -> u32 {
            counter!()
        }
    }
}

trait Handler<A, B> {
    fn get(&self) -> u32;
}

struct Adapter<H, A, B>(H, std::marker::PhantomData<fn() -> (A, B)>);

trait Erased {
    fn get(&self) -> u32;
}

impl<H: Handler<A, B>, A, B> Erased for Adapter<H, A, B> {
    fn get(&self) -> u32 {
        self.0.get()
    }
}

fn erase<A: 'static, B: 'static>(handler: impl Handler<A, B> + 'static) -> Arc<dyn Erased> {
    Arc::new(Adapter(handler, std::marker::PhantomData))
}

impl Handler<u32, u8> for Entry {
    fn get(&self) -> u32 {
        self.0
    }
}

fn host() {
    use std::collections::HashSet;
    use std::sync::OnceLock;
    assert_eq!(parent::child::count(), 27);
    assert_eq!(erase(Entry(36)).get(), 36);
    assert!(receiver::state(1u8).is_empty());
    assert!(std::ptr::eq(receiver::state(2usize), receiver::state(7u32)));
    let lock: OnceLock<Arc<String>> = OnceLock::new();
    let empty = lock.clone();
    lock.set(Arc::new(String::from("state"))).unwrap();
    let full = lock.clone();
    assert!(Arc::ptr_eq(lock.get().unwrap(), full.get().unwrap()));
    assert!(empty.get().is_none());
    let mut src = HashSet::new();
    src.insert(String::from("key"));
    let mut dst = HashSet::new();
    dst.insert(String::from("old"));
    dst.clone_from(&src);
    drop(src);
    assert!(dst.contains("key"));
    assert!(!dst.contains("old"));
}

mod select {
    use receiver::Second as _;
    pub fn value() -> u32 {
        receiver::Choice::choose().0
    }
}

fn transfer() {
    use std::net::UdpSocket;

    let left = Arc::new(String::from("left"));
    let values = [left.clone(), Arc::new(String::from("right"))];
    let shared: Arc<[Arc<String>]> = values.as_slice().into();
    drop(values);
    assert!(Arc::ptr_eq(&shared[0], &left));
    assert_eq!(Arc::strong_count(&left), 2);
    let erased: Arc<dyn std::any::Any + Send + Sync> = left.clone();
    let erased = erased.downcast::<u32>().unwrap_err();
    let recovered = erased.downcast::<String>().unwrap();
    assert!(Arc::ptr_eq(&recovered, &left));
    let result: Result<Arc<[Arc<u32>]>, u8> = (1u32..4).map(|n| Ok(Arc::new(n))).collect();
    assert_eq!(*result.unwrap()[2], 3);
    let failed: Result<Arc<[Arc<u32>]>, u8> = (1u32..4).map(|n| if n == 2 { Err(7) } else { Ok(Arc::new(n)) }).collect();
    assert_eq!(failed.unwrap_err(), 7);
    let issue: Box<dyn Error + Send + Sync> = Box::new(Detail(26));
    assert_eq!(issue.to_string(), "item 26");
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    socket.connect("127.0.0.1:9").unwrap();
    assert!(UdpSocket::bind("invalid").is_err());
}

async fn remote<T>(stream: &mut receiver::Stream<T>) -> u32 {
    use receiver::{SendExt, SplitExt};
    let first = stream.flush().await.map_err(|e| e.to_string()).unwrap();
    let parts = receiver::Stream(19u32).split();
    parts.0.0 + first as u32
}

async fn send<T, E>(buffer: &mut T, item: String) -> Result<(), String>
where
    T: receiver::Buffer<String, Error = E>,
    E: Display,
{
    buffer.push(item).map_err(|err| err.to_string())
}

async fn deliver<T, E>(buffer: &mut T) -> Result<(), String>
where
    T: receiver::Buffer<String, Error = E>,
    E: Display,
{
    send(buffer, String::from("hello")).await?;
    Ok(())
}

fn main() {
    let mut stream = receiver::Stream(0usize);
    let mut cx = Context::from_waker(Waker::noop());
    let mut delivery = Box::pin(deliver(&mut stream));
    assert!(matches!(delivery.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
    drop(delivery);
    assert_eq!(stream.0, 5);
    let mut socket = receiver::Stream(7u8);
    let mut cx = Context::from_waker(Waker::noop());
    let mut task = Box::pin(async { remote(&mut socket).await }) as Pin<Box<dyn Future<Output = u32>>>;
    assert!(matches!(task.as_mut().poll(&mut cx), Poll::Ready(72)));
    assert_eq!(select::value(), 2);
    host();
    catalog();
    let mut task = Box::pin(nested());
    let mut cx = Context::from_waker(Waker::noop());
    assert!(task.as_mut().poll(&mut cx).is_pending());
    assert!(matches!(task.as_mut().poll(&mut cx), Poll::Ready(7)));
    process();
    let mut work = Box::pin(partial());
    let mut cx = Context::from_waker(Waker::noop());
    assert!(work.as_mut().poll(&mut cx).is_pending());
    assert!(matches!(work.as_mut().poll(&mut cx), Poll::Ready(13)));
    powers(31);
    addresses();
    errors();
    let entry = Entry(17);
    let mut future = Box::pin(entry.refresh());
    let mut cx = Context::from_waker(Waker::noop());
    assert!(future.as_mut().poll(&mut cx).is_pending());
    assert!(matches!(future.as_mut().poll(&mut cx), Poll::Ready(Ok(42))));
    transfer();
    println!("runtime-ok");
}
