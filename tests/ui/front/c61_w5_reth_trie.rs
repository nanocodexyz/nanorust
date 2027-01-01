// REQUIRES: x86_64
// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/src" "%t/external/src"
// RUN: printf '[package]\nname="projection"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nexternal={path="external"}\n' > "%t/Cargo.toml"
// RUN: printf '[package]\nname="external"\nversion="0.1.0"\nedition="2024"\n' > "%t/external/Cargo.toml"
// RUN: sed '/^use external/,$d' "%s" | grep -v '^//' > "%t/external/src/lib.rs"
// RUN: sed -n '/^use external/,/^use core::fmt/{ /^use core::fmt/!p; }' "%s" > "%t/src/lib.rs"
// RUN: sed -n '/^use core::fmt/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin projection --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/projection" | %FileCheck "%s"
// CHECK: fields: 7 17 7 7
// CHECK: bytes: 4F
// CHECK: numeric ok
// RUN: sed -i 's/combine(\&other.first/combine(\&0u8/' "%t/src/lib.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: mismatched types

#[macro_export]
macro_rules! mark { ($e:expr) => { $e + 1 } }

macro_rules! define {
    ($($key:tt),*) => {
        #[macro_export]
        macro_rules! generated {
            $(($key, $x:expr) => { $crate::mark!($x) };)*
        }
    };
}
define!("first", "second");

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Stamp { pub bytes: [u8; 24], pub length: u8 }
impl Stamp {
    pub const fn read(s: &str) -> Self {
        let mut bytes = [0; 24];
        let mut i = 0;
        while i < s.len() {
            bytes[i] = s.as_bytes()[i];
            i += 1;
        }
        Self { bytes, length: s.len() as u8 }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub struct BytePair(pub u8, pub u8);
pub const fn split(n: u16) -> BytePair { BytePair((n >> 8) as u8, n as u8) }

const DEFAULT: usize = 5;
pub struct Capacity<const N: usize = DEFAULT>(pub [u8; N]);

pub trait Count { const COUNT: usize; }
pub struct Single;
impl Count for Single { const COUNT: usize = 1; }
pub struct Twice<T>(pub T);
impl<T: Count> Count for Twice<T> { const COUNT: usize = 2 * T::COUNT; }
pub mod sizes { pub type Two = super::Twice<super::Single>; }

pub trait Make<T> { fn make(&self) -> Result<T, u8>; }

pub trait Typed { type Value: Identity; }
pub trait Read: Typed { fn read() -> u64; }

pub trait Identity { const INITIAL: Self; }
impl Identity for u64 { const INITIAL: Self = 7; }

pub trait Pick { fn pick(&self, other: &Self, left: bool) -> Self; }
impl<T: Copy, const N: usize> Pick for [T; N] {
    fn pick(&self, other: &Self, left: bool) -> Self {
        if left { *self } else { *other }
    }
}

pub trait Combine<Rhs = Self> {
    type Output;
    fn combine(&self, other: &Rhs, base: &Self) -> Self::Output;
}

use external::{Capacity, BytePair, Stamp, split, Combine, Count, Identity, Make, Pick, Read, Typed, sizes};

const KEY: BytePair = split(0x1234);
pub fn pair(n: u16) -> bool { match split(n) { KEY => true, _ => false } }
const TAG: Stamp = Stamp::read("OK");
pub fn classify(s: &str) -> bool {
    match Stamp::read(s) { TAG => true, _ => false }
}

pub fn repeat() -> [u8; 3] { [9; sizes::Two::COUNT + 1] }
pub fn count(a: [u8; sizes::Two::COUNT]) -> usize { a.len() + <sizes::Two>::COUNT }

pub fn capacity(c: Capacity) -> usize { c.0.len() }

#[repr(transparent)]
struct View([u8]);
impl View {
    const fn borrow(bytes: &[u8]) -> &Self {
        unsafe { &*(core::ptr::from_ref::<[u8]>(bytes) as *const Self) }
    }
}
struct Record<'a> { view: &'a View }
impl<'a> Record<'a> {
    const EXAMPLE: Self = Self { view: View::borrow(&[8, 9]) };
}
pub fn second() -> u8 { Record::EXAMPLE.view.0[1] }

pub struct Document(u8);
struct Header<'a>(&'a u8);
pub struct Chunk<'a>(pub &'a u8);
impl<'a, T: Into<Header<'a>>> From<T> for Document {
    fn from(input: T) -> Self { Self(*input.into().0) }
}
impl From<Chunk<'_>> for Document {
    fn from(input: Chunk<'_>) -> Self { Document::from(&input) }
}
impl From<&Chunk<'_>> for Document {
    fn from(input: &Chunk<'_>) -> Self { Self(*input.0 + 1) }
}
pub fn document(n: u8) -> u8 { let doc: Document = Chunk(&n).into(); doc.0 }

use core::ops::Mul;
mod traits {
    pub trait First { fn value(&self) -> u8; }
    pub trait Second { fn value(&self) -> u16; }
    pub trait Product: core::ops::Mul<Self, Output = Self> + Sized {}
}
use traits::First;
pub trait Shapes {
    type Unit: traits::First + traits::Second + traits::Product + Mul<Self::Other, Output = Self::Other>;
    type Other;
}
pub fn scale<T: Shapes>(a: T::Unit, b: T::Unit) -> T::Unit { a * b }
pub fn pick<T: Shapes>(n: T::Unit) -> u8 { n.value() }
pub fn borrowed<T: Shapes>(n: &T::Unit) -> u8 { n.value() }

pub struct Source<T>(pub T);
pub struct Dest<T>(pub T);
pub struct Input<T>(pub T);
impl<T> From<Source<T>> for Dest<T> {
    fn from(source: Source<T>) -> Self { Self(source.0) }
}
impl<T: Copy> Make<Source<T>> for Input<T> {
    fn make(&self) -> Result<Source<T>, u8> { Ok(Source(self.0)) }
}
impl<T: Copy> Make<Dest<T>> for Input<T> {
    fn make(&self) -> Result<Dest<T>, u8> { Make::<Source<T>>::make(self).map(Into::into) }
}

struct Reader;
impl Typed for Reader { type Value = u64; }
impl Read for Reader { fn read() -> u64 { Self::Value::INITIAL } }
pub fn generated() -> u64 { external::generated!("second", Reader::read()) }

pub trait Width { const BITS: u32; }
pub trait Encoding: Width {
    const SHIFT: u32 = Self::BITS - 2;
    const MASK: usize = (1 << Self::SHIFT) - 1;
}
impl Width for u8 { const BITS: u32 = Self::BITS; }
impl Encoding for u8 {}
pub struct Table { pub cells: [u8; u8::MASK + 1] }
pub fn width<Width: Encoding>() -> usize { Width::MASK }
pub fn table() -> usize { Table { cells: [0; u8::MASK + 1] }.cells.len() }

const CODES: [u32; 3] = [2, 4, 9];
struct Cells { values: [u32; 3] }
impl Cells {
    const fn new() -> Self {
        let mut values = [0; 3];
        let mut i = 0;
        while i < 3 {
            values[i] = unsafe { *CODES.as_ptr().add(2 - i) };
            i += 1;
        }
        Self { values }
    }
}
struct Store { cells: Cells, offset: u32 }
static STORE: Store = Store { cells: Cells::new(), offset: 6 };
pub fn value() -> u32 { STORE.cells.values[0] + STORE.offset }

pub trait Family: Sized {
    type Item: Combine<Output = Self::Item>;
    type Key: Combine<Self, Output = Self::Item>;
}

pub struct Pair<F: Family> { pub first: F::Item, pub second: F::Item }
impl<F: Family> Pair<F> {
    pub fn merged(&self, other: &Self) -> F::Item {
        self.first.combine(&other.first, &self.second)
    }
}

pub fn keyed<F: Family>(key: &F::Key, family: &F) -> F::Item { key.combine(family, key) }
pub fn choose<const N: usize>(a: &[u64; N], b: &[u64; N], c: bool) -> [u64; N] { a.pick(b, c) }

type Index = u64;
pub fn initial() -> Index { Index::INITIAL }
pub fn qualified() -> Index { <Index as Identity>::INITIAL }

pub struct Data<const N: usize> { pub entries: [u16; N] }
pub struct Wrap<T>(pub T);
impl<T> core::ops::Deref for Wrap<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}

pub trait Mix<Rhs> {
    type Output;
    fn mix(&self, rhs: &Rhs) -> Self::Output;
}
impl<const N: usize> Mix<Data<N>> for Wrap<Data<N>> {
    type Output = Wrap<Data<N>>;
    fn mix(&self, rhs: &Data<N>) -> Self::Output { Wrap(Data { entries: rhs.entries }) }
}
impl<const N: usize> Mix<Wrap<Data<N>>> for Wrap<Data<N>> {
    type Output = Data<N>;
    fn mix(&self, rhs: &Wrap<Data<N>>) -> Self::Output { Data { entries: rhs.entries } }
}
impl<const N: usize> From<u16> for Data<N> {
    fn from(x: u16) -> Self { Self { entries: [x; N] } }
}
pub fn get(v: u16) -> u16 {
    let a = Wrap(Data { entries: [0; 3] });
    a.mix(&Data::from(v)).entries[0]
}

pub trait Size { const SIZE: usize; }
const fn double(n: usize) -> usize { n.checked_mul(2).expect("overflow") }
impl<const N: usize> Data<N> { pub const SIZE: usize = double(N); }
impl<const N: usize> Size for Data<N> { const SIZE: usize = Self::SIZE; }
impl<T: Size> Wrap<T> { pub const SIZE: usize = T::SIZE; }
impl<const N: usize> Wrap<Data<N>> { pub const CAP: usize = 1 + Self::SIZE; }
pub fn cap() -> usize { Wrap::<Data<3>>::CAP }

use core::fmt;

#[repr(transparent)]
struct Bytes([u8]);
impl fmt::UpperHex for Bytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{:X}", self.0[0]) }
}

fn main() {
    println!("fields: {} {} {} {}", projection::initial(), projection::get(17), projection::cap(), projection::qualified());
    assert_eq!(projection::capacity(external::Capacity([0; 5])), 5);
    assert_eq!(projection::document(12), 13);
    assert_eq!(projection::second(), 9);
    let bound = 2u8..=6;
    assert_eq!(*bound.start() + *bound.end(), 8);
    let boxed: Box<[u8]> = vec![1u8, 4, 7].into_boxed_slice();
    let p = boxed.as_ptr();
    let vec: Vec<u8> = boxed.into();
    assert!(vec.as_ptr() == p);
    assert_eq!(vec.len(), 3);
    assert_eq!(vec[2], 7);
    assert_eq!(projection::value(), 15);
    assert_eq!(projection::table(), 64);
    assert!(projection::pair(0x1234));
    assert!(!projection::pair(0x1200));
    assert!(projection::classify("OK"));
    assert!(!projection::classify("NO"));
    assert_eq!(projection::repeat()[2], 9);
    let bytes: &[u8] = &[79, 2, 3, 4, 5];
    let view = unsafe { &*(bytes as *const [u8] as *const Bytes) };
    println!("bytes: {view:X}");
    let mut chunks = bytes.rchunks(2);
    assert_eq!(chunks.next().unwrap()[0], 4);
    assert_eq!(chunks.next().unwrap()[0], 2);
    assert_eq!(chunks.next().unwrap().len(), 1);
    assert!(chunks.next().is_none());
    let mut values = [1, 2, 3];
    values.rchunks_mut(2).next().unwrap()[0] = 9;
    assert_eq!(values[1], 9);
    assert_eq!(1u64.overflowing_shl(65), (2, true));
    assert_eq!((-7i8).overflowing_shr(2), (-2, false));
    assert_eq!(0u8.isqrt(), 0);
    assert_eq!(15i32.isqrt(), 3);
    assert_eq!(81u64.isqrt(), 9);
    assert_eq!(u128::MAX.isqrt(), u64::MAX as u128);
    assert_eq!(projection::generated(), 8);
    assert_eq!(projection::count([1, 2]), 4);
    #[cfg(target_arch = "x86_64")]
    unsafe {
        use core::arch::x86_64::*;
        let info = __cpuid(0);
        let other = __cpuid_count(0, 0);
        assert_eq!(info.eax, other.eax);
        assert_ne!(info.ebx, 0);
        if __cpuid(1).ecx & (1 << 27) != 0 {
            assert_ne!(_xgetbv(0) & 1, 0);
        }
        let input = [3u64, 4, 5, 6];
        let a = _mm_loadu_si128(input.as_ptr().cast());
        let shifted = _mm_srli_epi64::<1>(_mm_slli_epi64(a, 8 - 5));
        let b = _mm256_loadu_si256(input.as_ptr().cast());
        let result = _mm256_insertf128_si256::<1>(b, shifted);
        let mut lanes = [0u64; 4];
        _mm256_storeu_si256(lanes.as_mut_ptr().cast(), result);
        assert_eq!(lanes, [3, 4, 12, 16]);
    }
    println!("numeric ok");
}
