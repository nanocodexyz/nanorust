// REQUIRES: x86_64
// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname="slices"\nversion="0.1.0"\nedition="2024"\n' > "%t/Cargo.toml"
// RUN: sed '/^fn main/,$d' "%s" | grep -v '^//' > "%t/src/lib.rs"
// RUN: sed -n '/^fn main/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin slices --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/slices" | %FileCheck "%s"
// CHECK: slices 3 1 18 3
// CHECK: powers 243 5 0 125
// CHECK: order 1 -1 0
// CHECK: lanes 42
// CHECK: traits 38 13 16 8
// CHECK: lengths 2 1 0
// CHECK: products 120 24
// RUN: echo 'pub fn invalid(p: *const [u8; 2]) -> *mut [u8] { p }' >> "%t/src/lib.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: mismatched types

use std::borrow::Cow;
use std::cmp::Ordering;
use std::ops::Add;

pub fn slice<T, const N: usize>(ptr: *mut [T; N]) -> *mut [T] { ptr }
pub fn single<T>(ptr: *mut T) -> *mut [T] { ptr as *mut [T; 1] }
pub fn read<T, const N: usize>(ptr: *const [T; N]) -> *const [T] { ptr }

type Digit = u8;
const fn powers(start: Digit) -> [(Digit, usize); 8] {
    let mut table = [(0, 0); 8];
    let mut i: Digit = start;
    while i < 8 {
        if !i.is_power_of_two() {
            let mut power = 1;
            let mut base = i;
            while let Some(b) = base.checked_mul(i) {
                base = b;
                power += 1;
            }
            table[i as usize] = (base, power);
        }
        i += 1;
    }
    table
}

pub fn entry(i: usize) -> (Digit, usize) {
    static TABLE: [(Digit, usize); 8] = powers(3);
    TABLE[i]
}

#[derive(Clone, Eq, PartialEq)]
pub struct Key(pub u32);
impl Ord for Key {
    fn cmp(&self, rhs: &Self) -> Ordering { rhs.0.cmp(&self.0) }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> { Some(self.cmp(rhs)) }
}
pub fn order(a: Cow<'_, Key>, b: Cow<'_, Key>) -> i8 {
    a.cmp(&b) as i8
}

pub trait Machine {
    type Lane: Add<Output = Self::Lane> + Copy;
    fn unpack<T: From<u8>>(&self, b: u8) -> T { T::from(b) }
}
pub struct Native;
impl Machine for Native { type Lane = u32; }
pub fn sum<M: Machine>(m: M, a: M::Lane) -> M::Lane where M::Lane: From<u8> {
    let b = m.unpack(2);
    a + b
}

pub struct Builder;
pub struct Count(u64);
impl std::hash::Hasher for Count {
    fn write(&mut self, bytes: &[u8]) { self.0 += bytes.len() as u64; }
    fn finish(&self) -> u64 { self.0 }
}
impl std::hash::BuildHasher for Builder {
    type Hasher = Count;
    fn build_hasher(&self) -> Count { Count(35) }
}
pub fn count<S: std::hash::BuildHasher>(builder: &S) -> u64 {
    use std::hash::Hasher;
    let mut h = builder.build_hasher();
    h.write(&[1, 2, 3]);
    h.finish()
}
pub fn pick<S: std::ops::Index<usize, Output = T> + ?Sized, T: Copy>(s: &S) -> T {
    s[1]
}

macro_rules! widths {
    ($n:expr, $id:ident, $($rest:ident,)*) => {
        pub const $id: usize = $n;
        widths!($n - 1, $($rest,)*);
    };
    ($n:expr,) => {};
    (!half $n:expr, $id:ident, $($rest:ident,)*) => {
        pub const $id: usize = $n;
        widths!(!half $n / 2, $($rest,)*);
    };
    (!half $n:expr,) => {};
}
widths!(!half 128, A, B, C, D,);

pub trait HasSource: Sized { type Reader: Source<Item = Self>; }
pub trait Source { type Item; }
pub trait Input<T> { fn value(self) -> T; }
impl<T: HasSource> Input<T> for T { fn value(self) -> T { self } }
pub struct Record<T: HasSource>(T);
impl<T: HasSource> Record<T> {
    pub fn new<I: Input<T>>(item: I) -> Record<T> { Record(item.value()) }
    pub fn size(&self) -> usize { std::mem::size_of::<T>() }
}
pub fn read_size<X: HasSource>(x: X) -> usize {
    let value = Record::new(x);
    value.size()
}
pub struct Reader;
pub fn size_result() -> usize { read_size(1u64) }
impl Source for Reader { type Item = u64; }
impl HasSource for u64 { type Reader = Reader; }

pub fn lengths(buf: &mut [u8], values: &[u8]) -> (usize, usize, usize) {
    let mut chunks = buf.chunks_exact_mut(3);
    let mut src = values.iter();
    let mut pairs = chunks.by_ref().zip(src.by_ref());
    let before = pairs.len();
    let _ = pairs.next();
    let after = pairs.len();
    let _ = pairs.next();
    (before, after, pairs.len())
}

pub fn product() -> u8 {
    const fn consecutive(start: u8) -> u8 {
        let mut acc = start;
        let mut i = start + 1;
        while let Some(next) = u8::checked_mul(acc, i) {
            acc = next;
            i += 1;
        }
        acc
    }
    const VALUE: u8 = consecutive(2);
    VALUE
}

pub trait Get<T> {
    fn get(&self) -> T;
    fn one(self) -> std::iter::Once<T> where Self: Sized { std::iter::once(self.get()) }
}
impl<T, D: Get<T> + ?Sized> Get<T> for &D {
    fn get(&self) -> T { (**self).get() }
}
pub struct Item(pub u32);
impl Get<u32> for Item {
    fn get(&self) -> u32 { self.0 }
}
pub fn received(item: &Item) -> usize {
    let mut it = item.one();
    it.next().unwrap() as usize
}

fn main() {
    use slices::*;
    use std::borrow::Cow;
    let mut a = [3u32, 8, 11];
    unsafe {
        let s = slice(&mut a);
        let t = single(&mut (*s)[1]);
        (*t)[0] += 10;
        let r = read(&a);
        println!("slices {} {} {} {}", (&*s).len(), (&*t).len(), a[1], (&*r).len());
    }
    println!("powers {} {} {} {}", entry(3).0, entry(3).1, entry(4).0, entry(5).0);
    let a = Key(2);
    let b = Key(7);
    println!("order {} {} {}", order(Cow::Borrowed(&a), Cow::Owned(Key(7))), order(Cow::Owned(Key(7)), Cow::Borrowed(&a)), order(Cow::Borrowed(&b), Cow::Borrowed(&b)));
    println!("lanes {}", sum(Native, 40));
    let values = [9u32, 13];
    let picked: u32 = pick(&values[..]);
    println!("traits {} {} {} {}", count(&Builder), picked, D, size_result());
    let (a, b, c) = lengths(&mut [0; 11], &[1, 2]);
    println!("lengths {} {} {}", a, b, c);
    println!("products {} {}", product(), received(&Item(24)));
}
