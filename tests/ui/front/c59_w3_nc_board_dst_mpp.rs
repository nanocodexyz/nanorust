// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/table/src" "%t.dir/empty"
// RUN: printf '[package]\nname="w3a"\nversion="0.1.0"\nedition="2024"\n[dependencies]\ntable={path="table"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="table"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/table/Cargo.toml"
// RUN: sed -n '/^pub struct Table/,/^pub struct Number/p' "%s" > "%t.dir/table/src/lib.rs"
// RUN: sed '/^pub struct Table/,/^pub struct Number/d' "%s" > "%t.dir/src/lib.rs"
// RUN: echo 'fn main() { w3a::run(); }' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --lib -j 2
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --bin w3a -j 2
// RUN: "%t.dir/target/debug/w3a" | %FileCheck "%s"
// CHECK: ok
// RUN: echo 'struct Invalid; pub fn bad() { let _: Result<Packet<3, true, Invalid>, ()> = Packet::parse(); }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --lib -j 2 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: trait bound not satisfied
pub struct Table<K, V>(pub Vec<(K, V)>);
impl<K: Clone, V: Clone> FromIterator<(K, V)> for Table<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut result = Vec::new();
        for pair in iter {
            result.push(pair);
        }
        Self(result)
    }
}
pub trait Readable {}
impl<P: std::ops::Deref> Readable for std::pin::Pin<P> where P::Target: Readable {}
pub trait ReadExt {
    fn choose(&self) -> u8 {
        1
    }
}
impl<T: Readable> ReadExt for T {}
pub trait WaitExt {
    fn choose(&self) -> u8 {
        2
    }
}
impl<T: std::future::Future> WaitExt for T {}
pub fn adapt_poll<T>(value: T) -> std::task::Poll<Result<T, u8>> {
    std::task::Poll::Ready(value).map(|v| Ok(v))
}
pub struct Text(pub String);
impl Readable for Text {}
impl PartialEq<str> for Text {
    fn eq(&self, other: &str) -> bool {
        self.0.as_str() == other
    }
}
pub fn convert_from<T, U: TryFrom<T>>(input: T) -> Result<U, U::Error> {
    U::try_from(input)
}
impl std::ops::Deref for Text {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Debug)]
pub struct Number(pub u64);

fn check_external_types() {
    use std::collections::BTreeSet;
    use table::{Number, Text};
    let text: Result<Text, u8> = Ok(Text(String::from("value")));
    assert_eq!(text.as_deref().unwrap(), "value");
    let owned = table::convert_from::<_, Text>(Text(String::from("value"))).unwrap();
    assert!(&owned != "other");
    assert!(&owned == "value");
    use table::{ReadExt, WaitExt};
    let object: Pin<Box<dyn table::Readable>> = Box::pin(owned);
    assert_eq!(object.choose(), 1);
    let future: Pin<Box<dyn std::future::Future<Output = u8>>> = Box::pin(std::future::ready(9u8));
    assert_eq!(future.choose(), 2);
    let mut bytes = [1u8, 2, 3];
    let slice = bytes.as_mut_slice();
    slice[2] = 4;
    assert_eq!(bytes[2], 4);
    let mut set = BTreeSet::new();
    set.insert(Number(1));
    set.insert(Number(2));
    set.retain(|number| number.0 == 2);
    assert_eq!(set.len(), 1);
    assert!(set.contains(&Number(2)));
    assert!(Number(1) == Number(1));
}

fn check_slices() {
    use std::io::IoSlice;
    let mut buf = [IoSlice::new(b""), IoSlice::new(b"ab"), IoSlice::new(b"cde")];
    let mut slices = &mut buf[..];
    IoSlice::advance_slices(&mut slices, 0);
    assert_eq!(slices.len(), 2);
    IoSlice::advance_slices(&mut slices, 3);
    assert_eq!(slices.len(), 1);
    assert_eq!(&*slices[0], b"de");
    IoSlice::advance_slices(&mut slices, 2);
    assert!(slices.is_empty());
}

#[derive(Clone)]
struct Named {
    name: String,
}
fn name(value: &mut std::borrow::Cow<'_, Named>) -> usize {
    let borrowed = value.as_ref();
    borrowed.name.len()
}
fn check_cow() {
    let start = Named { name: String::from("hi") };
    let mut value = std::borrow::Cow::Borrowed(&start);
    assert_eq!(name(&mut value), 2);
    value.to_mut().name.push('!');
    value.to_mut().name.push('?');
    assert_eq!(value.name, "hi!?");
    assert_eq!(start.name, "hi");
    use std::task::Poll;
    let Poll::Ready(Ok(v)) = table::adapt_poll(5u64) else { panic!() };
    assert_eq!(v, 5);
    let Poll::Ready(Ok(v)) = table::adapt_poll([8u8; 128]) else {
        panic!()
    };
    assert_eq!(v[127], 8);
}

use std::num::NonZeroU32;
use std::time::Duration;
const COUNT: NonZeroU32 = NonZeroU32::new(5).unwrap();
const BASE: Duration = Duration::from_millis(950);
const TOTAL: Duration = BASE.saturating_add(Duration::from_millis(150));
fn check_const_and_membership() {
    use std::collections::HashSet;
    assert_eq!(COUNT.get(), 5);
    assert_eq!(TOTAL.as_millis(), 1100);
    let mut n = Some(3u8);
    n.as_mut_slice()[0] = 5;
    assert_eq!(n.as_slice()[0], 5);
    let none: Option<&str> = None;
    assert!(none.as_slice().is_empty());
    let mut left = HashSet::new();
    let mut right = HashSet::new();
    assert!(left.is_subset(&right));
    right.insert("a");
    right.insert("b");
    left.insert("b");
    assert!(left.is_subset(&right));
    assert!(!right.is_subset(&left));
    left.insert("c");
    assert!(!left.is_subset(&right));
}
fn check_duration() {
    use std::time::Duration;
    assert_eq!(Duration::try_from_secs_f32(1.25).unwrap().as_millis(), 1250);
    assert_eq!(Duration::from_secs_f64(1.25).as_millis(), 1250);
    assert_eq!(Duration::try_from_secs_f64(-0.0).unwrap().as_secs(), 0);
    let full = Duration::new(u64::MAX, 900_000_000).saturating_add(Duration::from_millis(200));
    assert_eq!(full.as_secs(), u64::MAX);
    assert_eq!(full.subsec_nanos(), 999_999_999);
    assert_eq!(
        Duration::from_millis(900).saturating_add(Duration::from_millis(150)).as_millis(),
        1050
    );
    assert!(Duration::try_from_secs_f64(-1.0).is_err());
    assert!(Duration::try_from_secs_f64(f64::NAN).is_err());
    assert!(Duration::try_from_secs_f64(18446744073709551616.0).is_err());
    assert_eq!(Duration::try_from_secs_f64(3.25).unwrap().as_millis(), 3250);
    assert_eq!(Duration::try_from_secs_f64(0.9999999999).unwrap().as_secs(), 1);
    assert_eq!(Duration::try_from_secs_f64(1.0 / 1024.0).unwrap().subsec_nanos(), 976562);
    assert_eq!(Duration::try_from_secs_f64(3.0 / 1024.0).unwrap().subsec_nanos(), 2929688);
}

struct Factory<T> {
    create: Box<dyn Fn() -> Option<T>>,
}
fn wrap<T: 'static>(create: Box<dyn Fn() -> Option<T>>) -> impl Fn() -> Option<T> {
    let factory = Arc::new(Factory { create });
    move || (factory.create)()
}

struct Report(Box<dyn std::error::Error + Send + Sync>);
impl std::fmt::Debug for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Report").field("cause", &self.0).finish()
    }
}
fn check_error() {
    let value = Report("bad".into());
    assert_eq!(format!("{:?}", value), "Report { cause: \"bad\" }");
}
use std::sync::Arc;
use table::Table;
trait Parse: Sized {
    fn parse() -> Result<Self, ()> {
        Self::read()
    }
    fn read() -> Result<Self, ()>;
}
struct Packet<const N: u8, const FLAG: bool, T: Parse>(T);
impl Parse for u8 {
    fn read() -> Result<Self, ()> {
        Ok(8)
    }
}
impl<const N: u8, const FLAG: bool, T: Parse> Parse for Packet<N, FLAG, T> {
    fn read() -> Result<Self, ()> {
        Ok(Self(T::read()?))
    }
}
struct Values {
    tag: Packet<3, true, u8>,
    table: Table<(Arc<str>, u64), Arc<str>>,
}
type Rows = Vec<(u64, String)>;
fn values(data: Vec<(String, Rows)>) -> Result<Values, ()> {
    Ok(Values {
        tag: Packet::parse()?,
        table: data
            .into_iter()
            .flat_map(|(key, rows)| {
                let key: Arc<str> = Arc::from(key);
                rows.into_iter()
                    .map(move |(index, text)| ((Arc::clone(&key), index), Arc::from(text)))
            })
            .collect(),
    })
}
use std::pin::Pin;
trait Source: Unpin {
    type Item;
    fn pop(&mut self) -> Option<Self::Item>;
}
struct Items<I>(I);
impl<I: Iterator + Unpin> Source for Items<I> {
    type Item = I::Item;
    fn pop(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}
struct Map<S, F>(S, F);
impl<S: Source, F: FnMut(S::Item) -> U + Unpin, U> Source for Map<S, F> {
    type Item = U;
    fn pop(&mut self) -> Option<U> {
        self.0.pop().map(&mut self.1)
    }
}
fn convert(data: impl Source<Item = u8>) -> impl Source<Item = u16> {
    Map(data, |x: u8| x as u16)
}
fn items<I: IntoIterator>(input: I) -> Items<I::IntoIter> {
    Items(input.into_iter())
}
fn make(flag: bool) -> Pin<Box<dyn Source<Item = Result<u8, String>>>> {
    Box::pin(items(flag.then(|| Ok(5u8))))
}

fn check_objects() {
    let mut boxed = make(true);
    let value: Option<Result<u8, String>> = boxed.as_mut().pop();
    assert_eq!(value.unwrap().unwrap(), 5u8);
    let mut mapped: Pin<Box<dyn Source<Item = u16>>> = Box::pin(convert(Items(Some(5u8).into_iter())));
    let value: Option<u16> = mapped.as_mut().pop();
    assert_eq!(value.unwrap(), 5u16);
}

fn check_result() {
    let mut plus = |v: u8| v as u16 + 2;
    let success: Result<u8, u8> = Ok(5);
    let fail: Result<u8, u8> = Err(11);
    assert_eq!(success.map(&mut plus).unwrap(), 7u16);
    assert_eq!(fail.map(&mut plus).unwrap_err(), 11u8);
    assert_eq!(fail.map_err(&mut plus).unwrap_err(), 13u16);
}

fn check_pinned_option() {
    let mut state = Box::pin(Some(String::from("old")));
    state.as_mut().as_pin_mut().unwrap().get_mut().push('!');
    assert_eq!(state.as_ref().as_pin_ref().unwrap().get_ref(), "old!");
    state.set(None);
    assert!(state.as_mut().as_pin_mut().is_none());
    state.set(Some(String::from("later")));
    assert_eq!(state.as_ref().as_pin_ref().unwrap().get_ref(), "later");
    fn turn(value: Result<Option<String>, u8>) -> Option<Result<String, u8>> {
        value.transpose()
    }
    assert_eq!(turn(Ok(Some(String::from("x")))).unwrap().unwrap(), "x");
    assert!(turn(Ok(None)).is_none());
    assert_eq!(turn(Err(7)).unwrap().unwrap_err(), 7);
}

macro_rules! local {
    ($caller:expr) => {{
        let output = 3u8;
        (output, $caller)
    }};
}
fn check_macro_and_collect() {
    let output = 7u8;
    assert_eq!(local!(output), (3, 7));
    let all: Option<Box<[u32]>> = (1u32..4).map(Some).collect();
    assert_eq!(&*all.unwrap(), &[1, 2, 3]);
    let missing: Option<Box<[String]>> = (0u8..3).map(|i| (i != 1).then(|| String::from("a"))).collect();
    assert!(missing.is_none());
    let values: Box<[u32]> = (1u32..4).collect();
    assert_eq!(values.len(), 3);
}
macro_rules! repeated_tail {
    (@value $e:expr) => {
        $e
    };
    (@done) => {};
    ($e:expr) => {
        repeated_tail! { @value $e }
        repeated_tail! { @done }
    };
}
fn forwarded_tail() -> u32 {
    repeated_tail! { 42u32 }
}
macro_rules! branch {
    (@run $body:expr) => { $body };
    ($body:expr) => { branch!(@run $body) };
}
fn brace_statement() -> usize {
    let mut n = 1usize;
    branch! { n += 3 }
    n += 2;
    branch! { n }
}
pub fn run() {
    assert_eq!(forwarded_tail(), 42u32);
    assert_eq!(brace_statement(), 6);
    let factory = wrap(Box::new(|| Some(17u32)));
    assert_eq!(factory(), Some(17u32));
    check_external_types();
    check_result();
    check_pinned_option();
    check_objects();
    check_slices();
    check_duration();
    check_const_and_membership();
    check_cow();
    check_macro_and_collect();
    check_error();
    let result = values(vec![(String::from("k"), vec![(1, String::from("a"))])]).unwrap();
    assert_eq!(result.tag.0, 8);
    assert_eq!(result.table.0.len(), 1);
    println!("ok");
}
