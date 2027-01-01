// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/dep/src" "%t.dir/runtime/src"
// RUN: printf '[package]\nname="c63_w7_selfhost_nanomanaged"\nversion="0.1.0"\nedition="2024"\n[workspace]\nmembers=["dep","runtime"]\n[dependencies]\nsource={package="cross_dep",path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="cross_dep"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nruntime={path="../runtime"}\n' > "%t.dir/dep/Cargo.toml"
// RUN: printf '[package]\nname="runtime"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/runtime/Cargo.toml"
// RUN: sed '/^\/\/ DEP/,$d' "%s" | grep -v '^//' > "%t.dir/runtime/src/lib.rs"
// RUN: sed -n '/^\/\/ DEP/,/^\/\/ MAIN/p' "%s" > "%t.dir/dep/src/lib.rs"
// RUN: sed -n '/^\/\/ MAIN/,$p' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin ./out/debug/c63_w7_selfhost_nanomanaged | %FileCheck "%s"
// CHECK: native qZ 7 5 ip-ok

use std::future::Future;

pub fn run<F: FnMut(u32) -> u32>(mut f: F) -> u32 {
    f(40)
}

pub fn spawn<T>(f: impl Future<Output = T> + Send) -> u32 {
    drop(f);
    let z = 2;
    run(|v| v + z)
}

// DEP
use std::future::Future;

pub struct Writer<T>(T);

impl<T: Copy + Send + 'static> Writer<T> {
    fn inner<S: Send + 'static>(value: T, source: S) -> (Self, impl Future<Output = ()> + Send) {
        let task = async move { drop(source) };
        (Self(value), task)
    }

    pub fn new<S: Send + 'static>(value: T, source: S) -> (Self, impl Future<Output = ()> + Send) {
        Self::inner(value, source)
    }

    pub fn spawn<S: Send + 'static>(value: T, source: S) -> u32 {
        let (_, future) = Self::new(value, source);
        runtime::spawn(future)
    }
}

pub trait Sink {
    fn push(&mut self, v: u32);
}

pub trait Store {
    fn write(&self, sink: &mut dyn Sink);

    fn wrapped(&self, sink: &mut dyn Sink) {
        struct Filter<'a>(&'a mut dyn Sink);
        impl Sink for Filter<'_> {
            fn push(&mut self, v: u32) {
                self.0.push(v + 1);
            }
        }
        self.write(&mut Filter(sink));
    }
}

pub trait Value {
    fn get(&self) -> u32;
}

fn read<T: Value>(v: T) -> u32 {
    v.get()
}

pub fn first<T>(_t: T) -> u32 {
    struct Visitor;
    impl Value for Visitor {
        fn get(&self) -> u32 {
            17
        }
    }
    read(Visitor)
}

pub fn second<T>(_t: T) -> u32 {
    struct Visitor;
    impl Value for Visitor {
        fn get(&self) -> u32 {
            25
        }
    }
    read(Visitor)
}

// MAIN
use source::Store;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::future::{Future, IntoFuture, Ready, ready};
use std::io::{BufReader, BufWriter, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::num::NonZeroU32;
use std::task::{Poll, Waker};

struct Log(u32);

impl source::Sink for Log {
    fn push(&mut self, value: u32) {
        self.0 += value;
    }
}

impl Store for Log {
    fn write(&self, sink: &mut dyn source::Sink) {
        sink.push(self.0);
    }
}

struct Context {
    label: String,
    id: u32,
}

struct Owner {
    ctx: Context,
}

impl Owner {
    fn scoped(&self) -> Context {
        Context {
            label: self.ctx.label.clone(),
            ..self.ctx
        }
    }
}

fn log(value: u128, base: u128) -> Option<u32> {
    value.checked_ilog(base)
}

fn same(a: IpAddr, b: IpAddr) -> bool {
    a == b
}

macro_rules! fragment {
    () => {
        "middle"
    };
}

struct Payload(u32);

impl IntoFuture for Payload {
    type Output = u32;
    type IntoFuture = Ready<u32>;

    fn into_future(self) -> Ready<u32> {
        ready(self.0 + 1)
    }
}

async fn pair() -> Result<(String, u32), u8> {
    Ok((String::from("left"), 12))
}

async fn sequential() -> u8 {
    let a = ready([11u8; 4096]).await[0];
    let b = ready([31u8; 4096]).await[0];
    a + b
}

async fn compare() -> Result<bool, u8> {
    let number = Payload(41).await;
    assert!(number == 42);
    Ok(pair().await?.0 == pair().await?.0)
}

struct Tools {
    names: Vec<String>,
}

struct State {
    name: &'static str,
    edges: &'static [(&'static str, &'static [&'static str])],
}
const ACTIVE: State = State {
    name: "active",
    edges: &[("start", &["end"])],
};
fn count<T>(v: usize) -> usize {
    v + std::mem::size_of::<T>()
}
fn first(v: usize) -> usize {
    v + 111
}
type Drive = fn(usize) -> usize;
const DRIVEN: [(&State, Drive); 2] = [(&ACTIVE, count::<u64>), (&ACTIVE, first)];
fn drive() {
    assert!(DRIVEN.iter().any(|(s, _)| s.name == "active"));
    let r: Vec<_> = DRIVEN
        .iter()
        .flat_map(|&(s, f)| {
            let n = s.edges.len();
            (0..n).map(move |i| (f, i))
        })
        .collect();
    assert!((r[0].0)(1) == 9);
}

async fn length(text: String) -> usize {
    text.len()
}

fn poll_pinned<F: Future<Output = usize>>(future: F) -> usize {
    let mut task: std::pin::Pin<&mut dyn Future<Output = usize>> = std::pin::pin!(future);
    let mut cx = std::task::Context::from_waker(Waker::noop());
    match task.as_mut().poll(&mut cx) {
        Poll::Ready(len) => len,
        Poll::Pending => 0,
    }
}

struct Pool {
    keys: BTreeMap<String, u8>,
    refs: BTreeMap<String, String>,
    values: BTreeMap<String, u32>,
}
impl Pool {
    fn pending(&self) -> impl Iterator<Item = &u32> {
        self.keys
            .keys()
            .filter_map(|key| self.refs.get(key))
            .filter_map(|id| self.values.get(id))
            .filter(|v| **v > 20)
    }
}
#[inline(never)]
fn overwrite() -> u64 {
    let mut a = [0u64; 1024];
    a[3] = 42;
    std::hint::black_box(a)[3]
}
fn filter_refs() {
    let p = Pool {
        keys: BTreeMap::from([(String::from("k"), 0)]),
        refs: BTreeMap::from([(String::from("k"), String::from("v"))]),
        values: BTreeMap::from([(String::from("v"), 42)]),
    };
    let it = p.pending();
    assert!(overwrite() == 42);
    assert!(it.count() == 1);
}

fn call<F: FnOnce(&mut u32) + 'static>(job: F) {
    let result: Result<Box<dyn FnOnce(&mut u32)>, ()> = Ok(Box::new(job));
    let mut state = 0;
    let delivered = result.is_ok_and(|letter| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| letter(&mut state))).is_ok());
    assert!(delivered && state == 42);
}
fn consume_job() {
    let s = String::from("42");
    call(move |n| *n = s.parse().unwrap());
}

struct Info {
    id: Option<String>,
    body: String,
}
enum Kind {
    One(Box<Info>),
    Two,
}
struct Delivered {
    kind: Kind,
    other: String,
}
fn guarded_move() {
    let delivered = Delivered {
        kind: Kind::One(Box::new(Info {
            id: Some("hi".to_owned()),
            body: "body".to_owned(),
        })),
        other: "other".to_owned(),
    };
    let key = "hi".to_owned();
    assert!(matches!(delivered.kind,Kind::One(m) if m.id.as_ref()==Some(&key)));
}

struct Golden {
    name: &'static str,
    edges: &'static [(&'static str, &'static [&'static str])],
}
const G: Golden = Golden {
    name: "a",
    edges: &[("b", &["c", "d"]), ("e", &["f", "g"])],
};
const ALL: [(&Golden, u32); 1] = [(&G, 0)];
fn check_edges() {
    let expected: BTreeSet<(&str, &str, &str)> = ALL
        .iter()
        .flat_map(|(golden, _)| {
            golden
                .edges
                .iter()
                .flat_map(|(from, tos)| tos.iter().map(|to| (golden.name, *from, *to)))
        })
        .collect();
    assert!(expected.contains(&("a", "b", "d")));
    assert!(expected.len() == 4);
}

fn main() {
    guarded_move();
    check_edges();
    filter_refs();
    consume_job();
    #[cfg(target_arch = "x86_64")]
    unsafe {
        let info = core::arch::x86_64::__cpuid(1);
        assert!(std::arch::is_x86_feature_detected!("aes") == (info.ecx & (1u32 << 25) != 0));
        let leaf = core::arch::x86_64::__cpuid_count(7, 0);
        assert!(std::arch::is_x86_feature_detected!("bmi1") == (core::arch::x86_64::__cpuid(0).eax >= 7 && leaf.ebx & 8 != 0));
    }
    assert!("example.org".parse::<Ipv4Addr>().is_err());
    assert!("127.0.0.1".parse::<Ipv4Addr>().unwrap() == Ipv4Addr::LOCALHOST);
    assert!(poll_pinned(length(String::from("abc"))) == 3);
    assert!(source::first(1u8) + source::second(2u8) == 42);
    let mut output = Log(0);
    Log(41).wrapped(&mut output);
    assert!(output.0 == 42);
    assert!(source::Writer::spawn(42u32, "hi".to_string()) == 42);
    drive();
    let mut batch = vec![1u32, 2, 3, 4, 5, 6];
    let removed: Vec<_> = batch
        .extract_if(1..5, |x| {
            *x += 10;
            *x % 2 == 0
        })
        .collect();
    assert!(removed == [12, 14]);
    assert!(batch == [1, 13, 15, 6]);
    let mut rest = batch.extract_if(.., |x| *x > 10);
    assert!(rest.next() == Some(13));
    drop(rest);
    assert!(batch == [1, 15, 6]);
    let mut task = Box::pin(compare());
    let mut cx = std::task::Context::from_waker(Waker::noop());
    let future = sequential();
    assert!(std::mem::size_of_val(&future) < 8192);
    let mut seq = Box::pin(future);
    assert!(matches!(seq.as_mut().poll(&mut cx), Poll::Ready(42)));
    assert!(matches!(task.as_mut().poll(&mut cx), Poll::Ready(Ok(true))));
    let items = vec![vec!["name"]];
    let names = items.iter().flat_map(|row| row.iter().map(|s| (*s).into())).collect();
    let tools = Tools { names };
    assert!(tools.names[0] == "name");
    assert!(concat!("left:", fragment!(), ":right") == "left:middle:right");
    let row = vec![Some(String::from("column"))];
    let field = |index| row.get(index).and_then(Option::as_deref);
    assert!(field(0) == Some("column"));
    let mut deque = VecDeque::with_capacity(3);
    deque.push_back(String::from("old"));
    deque.push_back(String::from("head"));
    deque.push_back(String::from("middle"));
    deque.pop_front();
    deque.push_back(String::from("tail"));
    assert!(deque.contains(&String::from("tail")));
    assert!(!deque.contains(&String::from("old")));
    let mut map = BTreeMap::new();
    map.insert(String::from("one"), 1u32);
    map.insert(String::from("two"), 2u32);
    let mut first = map.iter();
    let mut second = first.clone();
    assert!(*first.next().unwrap().1 == 1);
    assert!(*second.next().unwrap().1 == 1);
    assert!(Ipv4Addr::new(192, 0, 2, 12).is_documentation());
    assert!(Ipv4Addr::new(198, 51, 100, 99).is_documentation());
    assert!(Ipv4Addr::new(203, 0, 113, 255).is_documentation());
    assert!(!Ipv4Addr::new(192, 0, 3, 12).is_documentation());
    let file = std::fs::File::create("buffered.out").unwrap();
    let mut writer = BufWriter::new(file);
    writer.write_all(b"flushed").unwrap();
    writer.flush().unwrap();
    assert!(std::fs::read_to_string("buffered.out").unwrap() == "flushed");
    let f = std::fs::File::open("buffered.out").unwrap();
    let mut bytes = BufReader::new(f.take(2)).bytes();
    assert!(bytes.next().unwrap().unwrap() == b'f');
    assert!(bytes.next().unwrap().unwrap() == b'l');
    assert!(bytes.next().is_none());
    let mut source = BufReader::new(std::fs::File::open("buffered.out").unwrap());
    assert!(std::io::copy(&mut (&mut source).take(3), &mut std::io::sink()).unwrap() == 3);
    let file = std::fs::File::open("buffered.out").unwrap();
    assert!(std::io::read_to_string(&file).unwrap() == "flushed");
    assert!(std::io::read_to_string(&b"\xff"[..]).is_err());
    assert!("4294967295".parse::<NonZeroU32>().unwrap().get() == u32::MAX);
    assert!("0".parse::<NonZeroU32>().is_err());
    assert!("4294967296".parse::<NonZeroU32>().is_err());
    let mut frame = [0; 12];
    let mut dst = &mut frame[..];
    write!(dst, "id: {}", 42).unwrap();
    assert!(dst.len() == 6);
    frame.copy_within(0..6, 6);
    assert!(&frame == b"id: 42id: 42");
    let edges = BTreeSet::from([("a", "b", "c"), ("c", "d", "e")]);
    let covered = BTreeSet::from([("c", "d", "e")]);
    let missing: Vec<_> = edges.difference(&covered).collect();
    assert!(missing.len() == 1 && missing[0].0 == "a");
    assert!(covered.difference(&edges).next().is_none());
    assert!(edges.intersection(&covered).next().unwrap().0 == "c");
    let mut keys = BTreeSet::from([9u64, 12]);
    keys.clone_from(&BTreeSet::from([2, 3]));
    assert!(keys.contains(&2) && !keys.contains(&9));
    let group = [
        Tools {
            names: vec![String::from("a")],
        },
        Tools { names: Vec::new() },
    ];
    let (loaded, fresh): (Vec<_>, Vec<_>) = group.iter().partition(|g| !g.names.is_empty());
    assert!(loaded.iter().any(|t| t.names[0] == "a") && fresh.len() == 1);
    let owner = Owner {
        ctx: Context {
            label: String::from("native"),
            id: 7,
        },
    };
    let scoped = owner.scoped();
    assert!(scoped.label == owner.ctx.label);
    drop(scoped);
    let mut lower = 'Q'.to_lowercase();
    let text = format!("{}{}", lower, 'z'.to_uppercase());
    assert!(lower.next() == Some('q'));
    assert!(format!("<{}>", lower) == "<>");
    assert!('X'.to_lowercase().to_string() == "x");
    assert!(format!("{}", '🦀'.to_uppercase()) == "🦀");
    assert!(255u8.checked_ilog(2) == Some(7));
    assert!(243i16.checked_ilog(3) == Some(5));
    assert!(log(1, 2) == Some(0));
    assert!(log(0, 2).is_none());
    assert!(log(10, 0).is_none());
    assert!(log(10, 1).is_none());
    assert!(log(u128::MAX, 2) == Some(127));
    assert!((-7i128).checked_ilog(3).is_none());
    assert!(7i128.checked_ilog(-2).is_none());
    let a = IpAddr::V4(Ipv4Addr::new(127, 0, 0, 1));
    let b = IpAddr::V6(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 1));
    let sa = SocketAddr::new(a, 255);
    assert!(sa < SocketAddr::new(a, 256));
    assert!(sa < SocketAddr::new(b, 1));
    assert!(SocketAddr::new(b, 1) == SocketAddr::new(b, 1));
    assert_eq!(a, Ipv4Addr::LOCALHOST);
    assert!(Ipv4Addr::LOCALHOST == a && b != Ipv4Addr::LOCALHOST);
    assert!(b == Ipv6Addr::LOCALHOST && Ipv6Addr::LOCALHOST != a);
    assert!(same(a, a) && same(b, b));
    assert!(!same(a, b) && b != a);
    assert!(!same(a, IpAddr::V4(Ipv4Addr::new(127, 0, 0, 2))));
    assert!(!same(b, IpAddr::V6(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 2))));
    println!("{} {} {} {} ip-ok", owner.ctx.label, text, owner.scoped().id, log(244, 3).unwrap());
}
