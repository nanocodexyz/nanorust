// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/dep/src"
// RUN: printf '[package]\nname="link_probe"\nversion="0.1.0"\nedition="2024"\n[workspace]\nmembers=["dep"]\n[workspace.package]\nedition="2024"\n[dependencies]\nsource={package="link_source",path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="link_source"\nversion="0.1.0"\nedition.workspace=true\n' > "%t.dir/dep/Cargo.toml"
// RUN: sed '/^\/\/ MAIN/,$d' "%s" | grep -v '^//' > "%t.dir/dep/src/lib.rs"
// RUN: sed -n '/^\/\/ MAIN/,$p' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: cd "%t.dir" && printf 'abcd' | env PATH=/usr/bin:/bin timeout 10 "%t.dir/out/debug/link_probe" "%t.dir/file" | %FileCheck "%s"
// CHECK: values=42 input=cd case=Az sockets=true

pub async fn add<T: Into<u32>>(x: T) -> u32 {
    let value = x.into();
    async move { value + 1 }.await
}

pub fn delayed<T: Into<u32>>(x: T) -> impl std::future::Future<Output = u32> {
    async move { add(x).await }
}

pub struct Rows<'a>(pub &'a [u32]);

impl<'a> Rows<'a> {
    pub fn values(self) -> impl Iterator<Item = u32> + 'a {
        self.0.iter().map(|x| *x + 1)
    }
}

pub trait Factory<R> {
    type Value;
    fn build(&self, input: R) -> u32;
}

pub trait Observer<R, V> {
    fn observe(&self, input: R) -> u32;
}

pub struct Adapter<O, F>(pub O, pub F);
impl<O, F, R> Factory<R> for Adapter<O, F>
where
    O: Observer<R, F::Value>,
    F: Factory<R>,
{
    type Value = F::Value;
    fn build(&self, input: R) -> u32 {
        self.0.observe(input)
    }
}

pub struct Source;
pub struct Record;
impl Factory<u32> for Source {
    type Value = u8;
    fn build(&self, input: u32) -> u32 { input }
}
impl Observer<u32, u8> for Record {
    fn observe(&self, input: u32) -> u32 { input + 2 }
}

pub fn sample<F: Factory<u32>>(factory: F) -> u32 {
    factory.build(40)
}

pub trait Read<T> {
    fn read(&self) -> T;
}

pub struct Byte;
impl Read<u8> for Byte {
    fn read(&self) -> u8 { 42 }
}

trait Value {
    fn value(&self) -> u32;
}

struct Wrapped<R, T>(R, std::marker::PhantomData<T>);

impl<R: Read<T>, T: Into<u32>> Value for Wrapped<R, T> {
    fn value(&self) -> u32 { self.0.read().into() }
}

pub fn erase<T: Into<u32> + 'static>(reader: impl Read<T> + 'static) -> u32 {
    let wrapped: std::sync::Arc<dyn Value> = std::sync::Arc::new(Wrapped(reader, std::marker::PhantomData));
    wrapped.value()
}

pub fn advance<T>(
    value: &mut std::pin::Pin<Box<dyn std::future::Future<Output = T>>>,
    cx: &mut std::task::Context<'_>,
) -> std::task::Poll<T> {
    value.as_mut().poll(cx)
}

pub struct Pair<T>(pub T, pub T);

impl<T: Copy> Pair<T> {
    pub fn duplicate(value: T) -> Self {
        Self(value, value)
    }
}

pub trait Width {
    const WIDTH: usize;
    fn width() -> usize;
}

impl<T> Width for Pair<T> {
    const WIDTH: usize = std::mem::size_of::<T>();
    fn width() -> usize { Self::WIDTH }
}

trait Size: Sized {
    const ZERO: bool = std::mem::size_of::<Self>() == 0;
}

impl<T> Size for T {}

union Slot {
    data: u32,
    flag: u32,
}

pub fn selected<T>() -> u32 {
    let slot = Slot { data: if T::ZERO { 7 } else { 42 } };
    unsafe { slot.flag }
}

// MAIN
use std::future::Future;
use std::io::{BufRead, BufWriter, Write};
use std::net::{Ipv4Addr, TcpListener};
use std::task::{Context, Poll, Waker};

fn main() {
    assert_eq!(source::erase(source::Byte), 42);
    assert_eq!(source::selected::<u32>(), 42);
    assert_eq!(source::selected::<()>(), 7);
    let view: &[u8] = b"abc";
    assert_eq!(std::ptr::NonNull::from(view).len(), 3);
    assert_eq!(source::sample(source::Adapter(source::Record, source::Source)), 42);
    let mut cx = Context::from_waker(Waker::noop());
    let mut ready: std::pin::Pin<Box<dyn Future<Output = u32>>> = Box::pin(std::future::ready(42u32));
    let Poll::Ready(answer) = source::advance(&mut ready, &mut cx) else { panic!() };
    assert_eq!(source::Pair::duplicate(answer).1, 42);
    assert_eq!(<source::Pair<u32> as source::Width>::width(), 4);
    let mut f = Box::pin(source::delayed(41u16));
    let Poll::Ready(n) = f.as_mut().poll(&mut cx) else { panic!() };
    assert_eq!(source::Rows(&[1u32, 2]).values().next(), Some(2));
    let boxed: Box<str> = Box::from("abc");
    let ptr = boxed.as_ptr();
    let text = boxed.into_string();
    assert_eq!(text.as_ptr(), ptr);
    assert_eq!(text, "abc");
    let left = std::path::Path::new("x/aa");
    let right = std::path::Path::new("x/ab");
    assert_eq!(left.file_name().cmp(&right.file_name()), std::cmp::Ordering::Less);
    let path = std::env::args().nth(1).unwrap();
    let mut writer = BufWriter::new(std::fs::File::create(&path).unwrap());
    writer.write_all(b"written").unwrap();
    writer.flush().unwrap();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "written");
    let mut input = std::io::stdin().lock();
    assert_eq!(input.fill_buf().unwrap().len(), 4);
    input.consume(2);
    let text = std::str::from_utf8(input.fill_buf().unwrap()).unwrap();
    let a = TcpListener::bind(("127.0.0.1", 0u16)).unwrap();
    let b = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let socket_path = std::path::PathBuf::from("probe.sock");
    let socket = std::os::unix::net::UnixDatagram::bind(&socket_path).unwrap();
    let bytes: &[u8] = b"hi";
    assert_eq!(socket.send_to(bytes, socket_path.as_path()).unwrap(), 2);
    let mut payload = [0; 8];
    assert_eq!(socket.recv(&mut payload).unwrap(), 2);
    assert_eq!(payload[1], b'i');
    std::fs::remove_file(&socket_path).unwrap();
    let distinct = a.local_addr().unwrap().port() != b.local_addr().unwrap().port();
    println!("values={} input={} case={}{} sockets={}", n, text, 'a'.to_uppercase(), 'Z'.to_lowercase(), distinct);
}
