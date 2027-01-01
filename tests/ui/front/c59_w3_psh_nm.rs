// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c59_w3_psh_nm"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: mkdir -p "%t.dir/registry/src"
// RUN: printf '[dependencies]\nregistry={path="registry"}\n' >> "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="registry"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/registry/Cargo.toml"
// RUN: printf 'pub static EXPORTED: &[fn(u32) -> u32] = &[plus];\nfn plus(x: u32) -> u32 { x + 19 }\n' > "%t.dir/registry/src/lib.rs"
// RUN: printf 'pub fn lookup(x: u32) -> u32 { (registry::EXPORTED[0])(x) }\n' > "%t.dir/src/lib.rs"
// RUN: env PATH=/usr/bin:/bin %nanorust build --lib --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: rm "%t.dir/src/lib.rs"
// RUN: cp "%s" "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c59_w3_psh_nm" | %FileCheck "%s"
// CHECK: projections-ok
// RUN: sed '/^fn main()/,$d' "%s" > "%t.dir/src/main.rs"
// RUN: echo 'fn main() { let _: Envelope<4, String> = Envelope::parse(); }' >> "%t.dir/src/main.rs"
// RUN: not env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BOUND
// BOUND: does not implement crate::Parse
// RUN: sed '/^fn main()/,$d' "%s" > "%t.dir/src/main.rs"
// RUN: echo "fn bad(i: Stream<'static, u32>) -> Stream<'static, u8> { i } fn main() { drop(bad(once(2))); }" >> "%t.dir/src/main.rs"
// RUN: not env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 2>&1 | %FileCheck "%s" --check-prefix=ITEM
// ITEM: crate::bad: Type("mismatched types:

use std::cell::RefCell;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

#[derive(Clone, Debug)]
struct Flags {
    r#false: u32,
    r#true: u32,
}

fn usize(n: u32) -> usize {
    usize::try_from(n).unwrap()
}

fn inc(x: u32) -> u32 {
    x + 1
}

fn double(x: u32) -> u32 {
    x * 2
}

fn first(input: &[u8]) -> Option<u8> {
    input.first().copied()
}

fn width(input: &[u32], f: &dyn Fn(&u32) -> u32) -> u32 {
    input.iter().map(f).max().unwrap()
}

type Stream<'a, T> = Box<dyn Iterator<Item = T> + 'a>;

fn once<'a, T: 'a>(x: T) -> Stream<'a, T> {
    Box::new(std::iter::once(x))
}

fn project<'a, T: 'a, U: 'a>(x: T, f: impl Fn(T) -> Stream<'a, U>) -> Stream<'a, U> {
    f(x)
}

trait Value {
    fn get(&self) -> u32;
}

impl Value for u32 {
    fn get(&self) -> u32 {
        *self
    }
}

fn take(cell: &RefCell<dyn Value>) -> u32 {
    cell.borrow().get()
}

struct Delay(bool);

impl Future for Delay {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u32> {
        if self.0 {
            Poll::Ready(5)
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

async fn receiver(n: u32) -> u32 {
    n.max(Delay(false).await)
}

type Action = fn(u32) -> u32;
struct Entry {
    data: &'static [u16],
    action: Action,
}
static TABLE: &[Entry] = &[Entry {
    data: &[11, 17, 23],
    action: {
        fn wrap(x: u32) -> u32 {
            inc(x)
        }
        wrap as Action
    },
}];

trait Parse: Sized {
    fn parse() -> Self {
        Self::make()
    }
    fn make() -> Self;
}

struct Envelope<const ID: u8, T>(T);

impl Parse for u8 {
    fn make() -> Self {
        27
    }
}

impl<const ID: u8, T: Parse> Parse for Envelope<ID, T> {
    fn make() -> Self {
        Self(T::parse())
    }
}

struct Data {
    indexes: &'static [usize],
    values: &'static [u16],
}
impl Data {
    const fn get(&self, index: usize) -> u16 {
        self.values[self.indexes[index]]
    }
}
struct Expanded<const N: usize>([u16; N]);
impl<const N: usize> Expanded<N> {
    const fn expand(data: &Data) -> Self {
        let mut out = [0; N];
        let mut i = 0;
        while i < N {
            out[i] = data.get(i);
            i += 1;
        }
        Self(out)
    }
}
static DATA: Data = Data {
    indexes: &[1, 0, 1],
    values: &[13, 20],
};
static EXPANDED: Expanded<3> = Expanded::expand(&DATA);

fn clone_call<F: Fn() -> String + Clone>(f: F) -> String {
    let g = f.clone();
    drop(f);
    g()
}

trait Convert {
    type Out;
    fn into_out(self) -> Self::Out;
}

struct Deferred<F>(F);

impl<F: FnOnce() -> I, I: Iterator<Item = u32>> Convert for Deferred<F> {
    type Out = I;
    fn into_out(self) -> Self::Out {
        (self.0)()
    }
}

struct Sequence<I, E>(I, E);

impl<I: Iterator<Item = T>, T, E> Convert for Sequence<I, E> {
    type Out = E;
    fn into_out(self) -> Self::Out {
        self.1
    }
}

enum Reply<T> {
    Later(Pin<Box<dyn Future<Output = std::io::Result<T>>>>),
}

impl<T: 'static> Reply<T> {
    fn map<U: 'static>(self, f: impl FnOnce(std::io::Result<T>) -> std::io::Result<U> + 'static) -> Reply<U> {
        match self {
            Reply::Later(task) => Reply::Later(Box::pin(async move { f(task.await) })),
        }
    }
}

struct Index<K>(K);

impl<K> Index<K> {
    fn range<R, Q: ?Sized>(&self, range: R) -> bool
    where
        R: std::ops::RangeBounds<Q>,
        K: std::borrow::Borrow<Q>,
    {
        matches!(range.start_bound(), std::ops::Bound::Included(_))
    }
}

fn collections() {
    thread_local! {
        static SCORE: RefCell<u32> = RefCell::new(0);
    }
    use std::borrow::Cow;
    use std::collections::{BTreeMap, HashSet};
    let index = Index((1u32, vec![9u8]));
    assert!(index.range((1u32, Vec::new())..));
    let mut tree = BTreeMap::new();
    tree.insert((1u32, vec![9u8]), 11u32);
    let rows: Vec<_> = tree.range((1, Vec::new())..).map(|(key, _)| key.clone()).collect();
    assert_eq!(rows[0].1[0], 9);
    let mut set = HashSet::new();
    for x in 0u8..36 {
        set.insert([x; 16]);
    }
    let mut entries = Vec::new();
    entries.extend(set.drain());
    assert_eq!(entries.len(), 36);
    assert!(set.is_empty());
    set.insert([19u8; 16]);
    assert!(set.contains(&[19u8; 16]));
    drop(set.drain());
    assert!(set.is_empty());
    let keys = [[1u8; 16], [7u8; 16], [15u8; 16]];
    assert_eq!(keys.binary_search(&[7u8; 16]).unwrap(), 1);
    let cow: Option<Cow<'_, Flags>> = Some(Cow::Owned(Flags { r#true: 9, r#false: 7 }));
    assert_eq!(cow.as_deref().unwrap().r#true, 9);
    SCORE.with_borrow_mut(|value| *value += 7);
    assert_eq!(SCORE.with_borrow(|value| *value), 7);
}

fn main() {
    collections();
    assert_eq!((registry::EXPORTED[0])(2), 21);
    let start = Reply::Later(Box::pin(std::future::ready(Ok(3u8))));
    let Reply::Later(mut task) = start.map(|result| result.map(u32::from));
    let mut context = Context::from_waker(Waker::noop());
    assert!(matches!(task.as_mut().poll(&mut context), Poll::Ready(Ok(3u32))));
    let sum = std::time::Duration::from_millis(700).saturating_add(std::time::Duration::from_millis(400));
    assert_eq!(sum.as_secs(), 1);
    assert_eq!(sum.subsec_millis(), 100);
    let ready = Deferred(|| std::iter::once(45u32));
    let seq = Sequence(ready.into_out(), 23u32);
    assert_eq!(seq.into_out(), 23);
    let wrapped: Envelope<7, u8> = Envelope::parse();
    assert_eq!(wrapped.0, 27);
    assert_eq!(EXPANDED.0[1], 13);
    let text = String::from("captured");
    assert_eq!(clone_call(move || text.clone()), "captured");
    let boxed: Box<[u8]> = [7u8, 9].into();
    assert_eq!(boxed[1], 9);
    let mut delayed = std::iter::once_with(|| 41);
    assert_eq!(delayed.next(), Some(41));
    assert_eq!(delayed.next(), None);
    assert!(1.5f64.is_normal());
    assert!(!0.0f32.is_normal());
    assert!(!f64::INFINITY.is_normal());
    let b = b"56-";
    assert_eq!(b.iter().take_while(|digit| (b'0'..=b'9').contains(digit)).count(), 2);
    let dst = RefCell::new(Vec::<u8>::new());
    use std::io::Write;
    write!(dst.borrow_mut(), "{}", 13).unwrap();
    assert_eq!(dst.borrow()[0], b'1');
    assert_eq!((TABLE[0].action)(TABLE[0].data[1] as u32), 18);
    let flags = Flags { r#true: 8, r#false: 3 }.clone();
    assert_eq!(usize(flags.r#false), 3);
    let mut n = flags.r#true;
    for step in [inc, double] {
        n = step(n);
    }
    assert_eq!(n, 18);
    let mut bytes = Vec::new();
    bytes.extend(b"a::b".split(|&b| b == b':').filter_map(first));
    let result: Vec<u8> = bytes;
    assert_eq!(result.len(), 2);
    assert_eq!(result[1], b'b');
    assert_eq!(width(&[2, 9], &|x| *x + 1), 10);
    assert_eq!(project(4u8, |v| once(Ok::<_, ()>(v))).next(), Some(Ok(4)));
    assert_eq!(take(&RefCell::new(11u32)), 11);
    let parts: Vec<&[u8]> = vec![b".."; 2];
    assert_eq!(parts[1].len(), 2);
    let callbacks: Box<[(u32, fn(Flags) -> u32)]> = Box::new([(1, |f| f.r#false), (2, |f| f.r#true)]);
    assert_eq!((callbacks[1].1)(flags), 8);
    let mut future = Box::pin(receiver(7));
    let mut cx = Context::from_waker(Waker::noop());
    assert!(future.as_mut().poll(&mut cx).is_pending());
    assert!(matches!(future.as_mut().poll(&mut cx), Poll::Ready(7)));
    println!("projections-ok");
}
