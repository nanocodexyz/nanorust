// RUN: rm -rf "%t" && mkdir -p "%t/core_deser/src" "%t/app/src"
// RUN: printf '[package]\nname = "core_deser"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/core_deser/Cargo.toml"
// RUN: printf "use core::marker::PhantomData;\npub trait Deser<'de> { type Error; fn read_u64(self) -> Result<u64, Self::Error>; }\npub trait IntoDeser<'de, E> { type Deserializer: Deser<'de, Error = E>; fn into_deser(self) -> Self::Deserializer; }\npub struct U64Deser<E>(pub u64, pub PhantomData<E>);\nimpl<'de, E> Deser<'de> for U64Deser<E> { type Error = E; fn read_u64(self) -> Result<u64, E> { Ok(self.0) } }\nimpl<'de, E> IntoDeser<'de, E> for u64 { type Deserializer = U64Deser<E>; fn into_deser(self) -> Self::Deserializer { U64Deser(self, PhantomData) } }\npub struct ExtAnchor { pub val: u64 }\npub struct ExtIndexVec<I, T>(pub Vec<T>, PhantomData<I>);\nimpl<I, T> FromIterator<T> for ExtIndexVec<I, T> { fn from_iter<J: IntoIterator<Item = T>>(iter: J) -> Self { Self(iter.into_iter().collect(), PhantomData) } }\n" > "%t/core_deser/src/lib.rs"
// RUN: printf '[package]\nname = "c55_w3_prim_assoc_norm_bin"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\ncore_deser = { path = "../core_deser" }\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w3_prim_assoc_norm_bin" | FileCheck "%s"
// CHECK: c55-w3-prim-assoc-norm-ok

use core::borrow::Borrow;
use core::future::Future;
use core::marker::PhantomData;
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use core_deser::{Deser, ExtAnchor, ExtIndexVec, IntoDeser};
use std::collections::BTreeMap;
use std::sync::Arc;

struct ContentDeser<'de, E>(u64, PhantomData<(&'de (), E)>);

impl<'de, E> Deser<'de> for ContentDeser<'de, E> {
    type Error = E;
    fn read_u64(self) -> Result<u64, E> {
        Ok(self.0)
    }
}

impl<'de, E> IntoDeser<'de, E> for ContentDeser<'de, E> {
    type Deserializer = Self;
    fn into_deser(self) -> Self::Deserializer {
        self
    }
}

trait IdentifierDeser<'de, E> {
    type Deserializer: Deser<'de, Error = E>;
    fn from(self) -> Self::Deserializer;
}

impl<'de, E> IdentifierDeser<'de, E> for u64 {
    type Deserializer = <u64 as IntoDeser<'de, E>>::Deserializer;
    fn from(self) -> Self::Deserializer {
        self.into_deser()
    }
}

trait MultiConvert<T> {
    type Err;
    fn conv(self) -> Result<T, Self::Err>;
}

struct Tag(u32);

impl MultiConvert<u32> for Tag {
    type Err = &'static str;
    fn conv(self) -> Result<u32, Self::Err> {
        Ok(self.0)
    }
}

impl MultiConvert<String> for Tag {
    type Err = u8;
    fn conv(self) -> Result<String, Self::Err> {
        Err(1)
    }
}

fn het_eq<V1: PartialEq<V2>, V2>(a: &V1, b: &V2) -> bool {
    *a == *b
}

#[derive(Clone, Copy)]
struct NumA(u32);

#[derive(Clone, Copy)]
struct NumB(u32);

impl PartialEq<NumB> for NumA {
    fn eq(&self, other: &NumB) -> bool {
        self.0 == other.0
    }
}

type BoxFut<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

fn make_ready_fut<'a>() -> BoxFut<'a, Result<Option<u64>, &'static str>> {
    Box::pin(core::future::ready(Ok(Some(77))))
}

fn poll_once<F: Future>(mut fut: Pin<&mut F>) -> F::Output {
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("expected Ready"),
    }
}

fn measure_future<T>(
    mut call: impl Future<Output = Result<T, &'static str>> + Unpin,
    measure: impl FnOnce(&T) -> u64,
) -> (Result<T, &'static str>, u64) {
    let ans = poll_once(Pin::new(&mut call));
    let m = ans.as_ref().map_or(0, measure);
    (ans, m)
}

struct OrdMap<K, V>(BTreeMap<K, V>);

impl<K: Ord, V> OrdMap<K, V> {
    fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.0.get_mut(key)
    }
}

struct LocalVal(u64);

impl From<LocalVal> for ExtAnchor {
    fn from(v: LocalVal) -> Self {
        Self { val: v.0 }
    }
}

struct DataKey;

struct DataHolder {
    datas: ExtIndexVec<DataKey, u32>,
}

fn collect_ext_index_vec(src: &[u32]) -> DataHolder {
    let datas = src.iter().map(|x| *x + 1).collect();
    DataHolder { datas }
}

fn main() {
    let anc = ExtAnchor::from(LocalVal(42));
    assert_eq!(anc.val, 42);
    let holder = collect_ext_index_vec(&[10, 20, 30]);
    assert_eq!(holder.datas.0, vec![11, 21, 31]);

    let d: core_deser::U64Deser<&'static str> = IdentifierDeser::from(99u64);
    assert_eq!(d.read_u64(), Ok(99));

    let c: ContentDeser<'_, &'static str> = ContentDeser(55, PhantomData);
    assert_eq!(c.into_deser().read_u64(), Ok(55));

    let r1: Result<u32, &'static str> = Tag(7).conv();
    assert_eq!(r1, Ok(7));
    let r2: Result<String, u8> = Tag(7).conv();
    assert_eq!(r2, Err(1));

    assert!(het_eq(&NumA(12), &NumB(12)));
    assert!(!het_eq(&NumA(12), &NumB(13)));

    let (ans, measured) = measure_future(make_ready_fut(), |opt| opt.as_ref().copied().unwrap_or(0));
    assert_eq!(ans, Ok(Some(77)));
    assert_eq!(measured, 77);

    let mut rows: OrdMap<(u32, Arc<str>, u64), u64> = OrdMap(BTreeMap::new());
    rows.0.insert((1, Arc::from("alpha"), 10), 100);
    if let Some(v) = rows.get_mut(&(1, Arc::from("alpha"), 10)) {
        *v += 23;
    }
    assert_eq!(rows.0.get(&(1, Arc::from("alpha"), 10)), Some(&123));

    println!("c55-w3-prim-assoc-norm-ok");
}
