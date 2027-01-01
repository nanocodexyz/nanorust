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

fn main() {
    let mut cx = Context::from_waker(Waker::noop());
    let mut f = Box::pin(consumer::collect());
    if let Poll::Ready(Ok(v)) = f.as_mut().poll(&mut cx) {
        println!("values={},{}", v[0], v[1]);
    }
}
