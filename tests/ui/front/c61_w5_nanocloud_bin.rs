// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/app/src"
// RUN: printf '[package]\nname = "series"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: printf '[package]\nname = "consumer"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nseries = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: sed '/^\/\/ CONSUMER/,$d' "%s" | grep -v '^//' > "%t/dep/src/lib.rs"
// RUN: sed -n '/^\/\/ CONSUMER/,/^\/\/ MAIN/p' "%s" > "%t/app/src/lib.rs"
// RUN: sed -n '/^\/\/ MAIN/,$p' "%s" > "%t/app/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_MAX_THREADS=2 NANORUST_STORE="%t/store" %nanorust build --manifest-path "%t/app/Cargo.toml" --target-dir "%t/out" --lib -j 2
// RUN: env PATH=/usr/bin:/bin NANORUST_MAX_THREADS=2 NANORUST_STORE="%t/store" %nanorust build --manifest-path "%t/app/Cargo.toml" --target-dir "%t/out" --bin consumer -j 2
// RUN: "%t/out/debug/consumer" | %FileCheck "%s"
// CHECK: values=20,21
// CHECK-NEXT: thread=7
// CHECK-NEXT: total=42

pub trait Seed {
    fn start(self) -> i64;
}

macro_rules! seeds {
    ($($ty:ty),*) => {$(
        impl Seed for $ty {
            fn start(self) -> i64 { self as i64 }
        }
    )*};
}

seeds!(u8, u16, u32, i8, i16, i32);

async fn resolve(seed: impl Seed) -> std::io::Result<Vec<i64>> {
    let first = seed.start();
    Ok(vec![first, first + 1])
}

pub async fn lookup(seed: impl Seed) -> std::io::Result<impl Iterator<Item = i64>> {
    resolve(seed).await.map(Vec::into_iter)
}

// CONSUMER
pub async fn collect() -> std::io::Result<Vec<i64>> {
    Ok(series::lookup(20u32).await?.collect())
}

// MAIN
use std::future::Future;
use std::task::{Context, Poll, Waker};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

fn main() {
    let mut cx = Context::from_waker(Waker::noop());
    let mut f = Box::pin(consumer::collect());
    if let Poll::Ready(Ok(v)) = f.as_mut().poll(&mut cx) {
        println!("values={},{}", v[0], v[1]);
    }
    assert_eq!(closest(5, vec!["aaaa", "bb", "cc"]), Some("bb"));
    assert!(closest(0, ["aa", "b"]).is_none());
    assert_eq!(gather(&["a", "a", "b"]), Ok(2));
    assert_eq!(gather(&["a", "", "b"]), Err(1));
    assert_eq!(take(Ok(Pieces(vec![String::from("yes")])))[0], "yes");
    let bytes = std::ffi::OsString::from("test").into_encoded_bytes();
    assert_eq!(bytes[0], b't');
    let line = vec![1u8, 2, 0];
    assert_eq!(line.strip_suffix(&[0]).unwrap().len(), 2);
    assert_eq!(line.strip_prefix(&[1]).unwrap()[0], 2);
    check_calls();
}

fn closest<'a, I: IntoIterator<Item = &'a str>>(limit: usize, xs: I) -> Option<&'a str> {
    xs.into_iter()
        .filter_map(|s| (s.len() <= limit).then_some((s.len(), s)))
        .min_by_key(|pair| pair.0)
        .map(|pair| pair.1)
}

static READY: AtomicBool = AtomicBool::new(false);
static TOTAL: AtomicUsize = AtomicUsize::new(0);
fn rebox<F: FnOnce() + Send + 'static>(f: F) -> Box<dyn FnOnce() + Send> {
    Box::new(f)
}
fn run(body: Box<dyn FnOnce() + Send>) {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)).unwrap();
}
type Work = Box<dyn FnOnce(i32, i32) -> [i32; 6] + Send>;
fn wrap<F: FnOnce(i32, i32) -> [i32; 6] + Send + 'static>(f: F) -> Work {
    Box::new(f)
}
static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Mark(usize);
impl Mark {
    fn amount(&self) -> usize { self.0 }
}
impl Drop for Mark {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::Relaxed);
    }
}
fn check_calls() {
    let mark = Mark(3);
    let borrowed: Box<dyn FnOnce() + Send> = Box::new(move || assert_eq!(mark.amount(), 3));
    run(rebox(borrowed));
    assert_eq!(DROPS.load(Ordering::Relaxed), 3);
    let mark = Mark(5);
    let owned: Box<dyn FnOnce() + Send> = Box::new(move || drop(mark));
    run(rebox(owned));
    assert_eq!(DROPS.load(Ordering::Relaxed), 8);
    let pair = (Mark(7), Mark(11));
    let owned_pair: Box<dyn FnOnce() + Send> = Box::new(move || drop(pair));
    run(rebox(owned_pair));
    assert_eq!(DROPS.load(Ordering::Relaxed), 26);
    let payload = String::from("four");
    let first: Work = Box::new(move |a, b| {
        let len = payload.len() as i32;
        drop(payload);
        [a, b, len, 0, 0, 21]
    });
    let second = wrap(first);
    let result = second(9, 8);
    assert_eq!(result[0] + result[1] + result[2] + result[5], 42);
    let payload = String::from("rust");
    let work: Box<dyn FnOnce() + Send> = Box::new(move || {
        TOTAL.store(payload.len() + 38, Ordering::Release);
        drop(payload);
    });
    run(rebox(work));
    let msg = String::from("panic");
    let failure: Box<dyn FnOnce() + Send> = Box::new(move || panic!("{}", msg));
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(rebox(failure))).is_err());
    let start = std::num::NonZeroU8::new(250).unwrap();
    assert_eq!(start.saturating_add(1).get(), 251);
    assert_eq!(start.saturating_add(6).get(), 255);
    assert!(start.checked_add(6).is_none());
    let handle = std::thread::spawn(|| {
        while !READY.load(Ordering::Acquire) {
            std::hint::spin_loop();
        }
        7u32
    });
    assert!(!handle.is_finished());
    READY.store(true, Ordering::Release);
    while !handle.is_finished() {
        std::hint::spin_loop();
    }
    println!("thread={}", handle.join().unwrap());
    println!("total={}", TOTAL.load(Ordering::Acquire));
}

fn gather(xs: &[&str]) -> Result<usize, i32> {
    let set: std::collections::BTreeSet<String> = xs.iter()
        .map(|x| if x.is_empty() { Err(1) } else { Ok((*x).to_owned()) })
        .collect::<Result<_, _>>()?;
    Ok(set.len())
}

struct Pieces(Vec<String>);
fn take(x: Result<Pieces, std::convert::Infallible>) -> Vec<String> {
    let Ok(Pieces(items)) = x;
    items
}
