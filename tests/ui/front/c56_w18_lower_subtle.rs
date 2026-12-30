// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w18_lower_subtle_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w18_lower_subtle_bin" | FileCheck "%s"
// CHECK: pin 42 9 42
// CHECK-NEXT: abs (1, 100000100)
// CHECK-NEXT: abs (1, 100000100)
// CHECK-NEXT: abs (0, 0)
// CHECK-NEXT: deque true
// CHECK-NEXT: deque false
// CHECK-NEXT: steers true
// CHECK-NEXT: steers false
// CHECK-NEXT: join /usr/bin:/bin
// CHECK-NEXT: join a:b:c
// CHECK-NEXT: join x:y
// CHECK-NEXT: join rejected
// CHECK-NEXT: join only
// CHECK-NEXT: join []
// CHECK-NEXT: join m:n
// CHECK-NEXT: join /usr/bin:/bin
// CHECK-NEXT: join true
// CHECK-NEXT: neg Delta(-5) -2.5 3
// CHECK-NEXT: serde 8 9
// CHECK-NEXT: w18-lower-subtle-ok

use std::collections::{BTreeMap, VecDeque};
use std::ffi::{OsStr, OsString};
use std::future::Future;
use std::ops::Neg;
use std::path::{Path, PathBuf};
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
use std::time::Duration;

trait Speak {
    fn id(&self) -> u32;
}

struct Dog(u32);

impl Speak for Dog {
    fn id(&self) -> u32 {
        self.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Steer {
    Say { seq: u64, body: String },
    Drop { upto: u64 },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Steers {
    queues: BTreeMap<u32, VecDeque<Steer>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Delta(i64);

impl Neg for Delta {
    type Output = Delta;

    fn neg(self) -> Delta {
        Delta(-self.0)
    }
}

fn negate_value<T: Neg<Output = T>>(value: T) -> T {
    -value
}

trait Visitor {
    fn visit(self) -> u32;
}

struct Seven;

impl Visitor for Seven {
    fn visit(self) -> u32 {
        7
    }
}

trait Source: Sized {
    fn any<V: Visitor>(self, visitor: V) -> u32;
    fn seq<V: Visitor>(self, visitor: V) -> u32;
    fn record<V: Visitor>(self, name: &'static str, visitor: V) -> u32;
}

macro_rules! forward_method {
    ($name:ident<$v:ident>($($arg:ident : $ty:ty),*)) => {
        fn $name<$v: Visitor>(self, $($arg: $ty,)* visitor: $v) -> u32 {
            $(let _ = $arg;)*
            self.any(visitor)
        }
    };
}

macro_rules! forward_helper {
    (seq<$v:ident>) => {
        forward_method! {seq<$v>()}
    };
    (record<$v:ident>) => {
        forward_method! {record<$v>(name: &'static str)}
    };
}

macro_rules! forward_all {
    ($($name:ident)*) => {
        $(forward_helper! {$name<V>})*
    };
}

struct Reader {
    taken: u32,
}

impl Source for &mut Reader {
    fn any<V: Visitor>(self, visitor: V) -> u32 {
        self.taken += 1;
        visitor.visit() + self.taken
    }

    forward_all! {seq record}
}

fn read_seq<D: Source>(source: D) -> u32 {
    source.seq(Seven)
}

fn read_record<D: Source>(source: D) -> u32 {
    Source::record(source, "Record", Seven)
}

fn poll_once(mut future: Pin<Box<dyn Future<Output = u32>>>) -> u32 {
    let mut cx = Context::from_waker(Waker::noop());
    match future.as_mut().poll(&mut cx) {
        Poll::Ready(value) => value,
        Poll::Pending => 0,
    }
}

fn pinned_sized() -> u32 {
    let pinned: Pin<Box<u32>> = Box::into_pin(Box::new(41));
    *pinned + 1
}

fn pinned_dyn() -> u32 {
    let boxed: Box<dyn Speak> = Box::new(Dog(9));
    let pinned: Pin<Box<dyn Speak>> = Box::into_pin(boxed);
    pinned.id()
}

fn pinned_future(n: u32) -> u32 {
    poll_once(Box::into_pin(Box::new(async move { n * 2 })))
}

fn diff(a: Duration, b: Duration) -> (u64, u32) {
    let d = a.abs_diff(b);
    (d.as_secs(), d.subsec_nanos())
}

fn deque_refs(a: &VecDeque<u32>, b: &VecDeque<u32>) -> bool {
    a == b
}

fn joined<I, T>(items: I) -> String
where
    I: IntoIterator<Item = T>,
    T: AsRef<OsStr>,
{
    match std::env::join_paths(items) {
        Ok(joined) => joined.to_str().unwrap_or("non-utf8").to_string(),
        Err(_) => String::from("rejected"),
    }
}

fn main() {
    println!("pin {} {} {}", pinned_sized(), pinned_dyn(), pinned_future(21));
    println!("abs {:?}", diff(Duration::new(5, 100), Duration::new(3, 900_000_000)));
    println!("abs {:?}", diff(Duration::new(3, 900_000_000), Duration::new(5, 100)));
    println!("abs {:?}", diff(Duration::new(2, 5), Duration::new(2, 5)));
    let mut x: VecDeque<u32> = VecDeque::new();
    let mut y: VecDeque<u32> = VecDeque::new();
    for i in 0..5 {
        x.push_back(i);
        y.push_front(4 - i);
    }
    println!("deque {}", deque_refs(&x, &y));
    y.pop_back();
    println!("deque {}", deque_refs(&x, &y));
    let mut s1 = Steers::default();
    let mut s2 = Steers::default();
    let mut q = VecDeque::new();
    q.push_back(Steer::Say { seq: 1, body: String::from("hi") });
    q.push_back(Steer::Drop { upto: 2 });
    s1.queues.insert(7, q.clone());
    s2.queues.insert(7, q);
    println!("steers {}", s1 == s2);
    s2.queues.get_mut(&7).unwrap().pop_back();
    println!("steers {}", s1 == s2);
    let dirs = vec![PathBuf::from("/usr/bin"), PathBuf::from("/bin")];
    println!("join {}", joined(&dirs));
    println!("join {}", joined(["a", "b", "c"]));
    println!("join {}", joined(vec![String::from("x"), String::from("y")]));
    println!("join {}", joined(vec![OsString::from("p"), OsString::from("q:r")]));
    println!("join {}", joined(["only"]));
    let none: [&str; 0] = [];
    println!("join [{}]", joined(none));
    let slice: &[&Path] = &[Path::new("m"), Path::new("n")];
    println!("join {}", joined(slice));
    println!("join {}", std::env::join_paths(&dirs).unwrap().to_string_lossy());
    println!("join {}", std::env::join_paths(["a:b"]).is_err());
    println!("neg {:?} {} {}", negate_value(Delta(5)), negate_value(2.5f64), negate_value(-3i32));
    let mut reader = Reader { taken: 0 };
    let a = read_seq(&mut reader);
    let b = read_record(&mut reader);
    println!("serde {a} {b}");
    println!("w18-lower-subtle-ok");
}
