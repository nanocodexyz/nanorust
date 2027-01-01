// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/dep/src" "%t.dir/src"
// RUN: printf '[package]\nname="c58_w2_nc_board"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nreceiver={path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="receiver"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dep/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t.dir/dep/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: awk 'BEGIN { print "fn wide() -> usize { let mut sum = 0usize;"; for (i = 0; i <= 512; i++) print "sum += index::<" i ">();"; print "sum }" }' >> "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c58_w2_nc_board" | %FileCheck "%s"
// RUN: env PATH=/usr/bin:/bin NANORUST_TRACE_FILE="%t.dir/trace" NANORUST_STORE="%t.dir/traced-store" %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/traced" -j 2
// RUN: "%t.dir/traced/debug/c58_w2_nc_board" | %FileCheck "%s"
// CHECK: board-ok

// LIB-BEGIN
pub struct Walk<'a, 'b, T> {
    pub left: &'a T,
    pub right: &'b T,
}

impl<'a, 'b: 'a, T: Copy> Walk<'a, 'b, T> {
    pub fn select(&self, n: usize) -> T {
        match n {
            0 => *self.left,
            1 => *self.right,
            _ => self.select(n - 2),
        }
    }
}

pub struct Shared(pub u32);

impl Shared {
    pub fn add(self: std::sync::Arc<Self>, n: u32) -> u32 {
        self.0 + n
    }

    pub fn sub(self: std::rc::Rc<Self>, n: u32) -> u32 {
        self.0 - n
    }
}

pub trait ReadValue {
    fn read(&self) -> u32;
}

pub struct Container<T>(pub T);
pub struct Source(pub Container<u16>);

impl std::ops::Deref for Source {
    type Target = Container<u16>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub struct Wrapper<C>(pub C);

impl<C, T> ReadValue for Wrapper<C>
where
    C: std::ops::Deref<Target = Container<T>>,
    T: Into<u32> + Copy,
{
    fn read(&self) -> u32 {
        self.0.0.into()
    }
}

pub fn generic_read<R: ReadValue>(reader: &R) -> u32 {
    reader.read()
}
// LIB-END

use receiver::{Container, Shared, Source, Wrapper, generic_read};
use std::num::{NonZero, NonZeroI16, NonZeroU32, NonZeroUsize};

const FIRST: NonZeroU32 = NonZeroU32::MIN;
const BITS: u32 = NonZeroI16::BITS;

fn consume(mut iter: impl ExactSizeIterator<Item = u32>) -> (usize, usize, u32) {
    let count = iter.len();
    let first = iter.next().unwrap_or(0);
    let left = iter.len();
    let mut sum = first;
    for item in iter {
        sum += item;
    }
    (count, left, sum)
}

struct Guard<'a>(&'a std::cell::Cell<u32>);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn accepted(value: &u32) -> bool {
    *value == 7
}

fn filtered(value: Option<u32>, ready: fn(&u32) -> bool) -> Option<u32> {
    value.filter(ready)
}

fn block_on<F: Future>(fut: F) -> F::Output {
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    let mut pinned = Box::pin(fut);
    loop {
        if let std::task::Poll::Ready(v) = std::pin::Pin::as_mut(&mut pinned).poll(&mut cx) {
            return v;
        }
    }
}

fn erased<T>(future: std::pin::Pin<&mut dyn Future<Output = T>>) -> T {
    block_on(future)
}

fn with_value<T>(work: impl AsyncFnOnce(&mut u32) -> T) -> T {
    block_on(async {
        let mut value = 5;
        work(&mut value).await
    })
}

fn twice(mut work: impl AsyncFnMut(&mut u32) -> u32) -> u32 {
    let a = with_value(async |value| work(value).await);
    let b = with_value(async |value| work(value).await);
    a + b
}

fn collect_pairs(input: &[u32]) -> Result<std::collections::BTreeMap<u32, u32>, u32> {
    input.iter().map(|&n| {
        if n == 0 {
            Err(n)
        } else {
            Ok((n % 2, n))
        }
    }).collect()
}

fn index<const I: usize>() -> usize {
    I
}

fn main() {
    assert_eq!(wide(), 513 * 256);
    let walk = receiver::Walk { left: &2u32, right: &3u32 };
    assert_eq!(walk.select(7), 3);
    let mut small = Box::pin(async { 17u32 });
    let mut large = Box::pin(async { (5u64, 7u64, 9u64) });
    assert_eq!(erased::<u32>(small.as_mut()), 17);
    assert_eq!(erased::<(u64, u64, u64)>(large.as_mut()), (5, 7, 9));
    let mut n = 0u32;
    let total = twice(async |value| {
        n += 1;
        *value += n;
        *value
    });
    assert_eq!(total, 13);
    assert_eq!(n, 2);
    let pairs = collect_pairs(&[1, 2, 3]).unwrap();
    assert_eq!(pairs.len(), 2);
    assert_eq!(pairs[&1], 3);
    assert_eq!(collect_pairs(&[1, 0, 3]).unwrap_err(), 0);
    assert_eq!(filtered(Some(7), accepted), Some(7));
    assert_eq!(filtered(Some(9), accepted), None);
    let drops = std::cell::Cell::new(0u32);
    let kept = Some(Guard(&drops)).filter(|_| true);
    assert_eq!(drops.get(), 0);
    drop(kept);
    assert_eq!(drops.get(), 1);
    assert!(Some(Guard(&drops)).filter(|_| false).is_none());
    assert_eq!(drops.get(), 2);
    let unused = Guard(&drops);
    let absent = None::<u32>.filter(move |_| {
        drop(unused);
        false
    });
    assert!(absent.is_none());
    assert_eq!(drops.get(), 3);
    assert_eq!(std::sync::Arc::new(Shared(5)).add(7), 12);
    assert_eq!(std::rc::Rc::new(Shared(9)).sub(4), 5);
    assert_eq!(generic_read(&Wrapper(Source(Container(73)))), 73);
    assert_eq!(FIRST.get(), 1);
    assert!(matches!(FIRST, NonZeroU32::MIN));
    assert_eq!(BITS, 16);
    assert_eq!(NonZeroI16::MIN.get(), i16::MIN);
    assert_eq!(NonZero::<u8>::MAX.get(), u8::MAX);
    assert_eq!(NonZeroUsize::BITS, usize::BITS);
    assert_eq!(NonZeroU32::new(0).unwrap_or(NonZeroU32::MIN).get(), 1);
    assert_eq!(consume(std::iter::empty()), (0, 0, 0));
    assert_eq!(consume(std::iter::repeat_n(4, 0)), (0, 0, 0));
    assert_eq!(consume(std::iter::repeat_n(4, 1)), (1, 0, 4));
    assert_eq!(consume(std::iter::repeat_n(4, 3)), (3, 2, 12));
    let values = [7u32, 9, 13];
    assert_eq!(consume(values.iter().copied()), (3, 2, 29));
    assert_eq!(consume(values.iter().cloned()), (3, 2, 29));
    println!("board-ok");
}
