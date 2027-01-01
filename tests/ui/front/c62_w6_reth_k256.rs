// REQUIRES: x86_64
// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/src" "%t/helper/src"
// RUN: printf '[package]\nname="inference"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nhelper={path="helper"}\n' > "%t/Cargo.toml"
// RUN: printf '[package]\nname="helper"\nversion="0.1.0"\nedition="2024"\n' > "%t/helper/Cargo.toml"
// RUN: sed '/^use helper/,$d' "%s" | grep -v '^//' > "%t/helper/src/lib.rs"
// RUN: sed -n '/^use helper/,/^fn main/{ /^fn main/!p; }' "%s" > "%t/src/lib.rs"
// RUN: sed -n '/^fn main/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin inference --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/inference" | %FileCheck "%s"
// CHECK: decoded 258 771
// CHECK: shifted 17
// RUN: sed -i 's/n >>= 1;/n >>= 1u32;/' "%t/src/lib.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: compound assignment through a trait
// RUN: sed -i 's/n >>= 1u32;/n >>= 1;/' "%t/src/lib.rs"
// RUN: echo 'pub fn strengthen(e: &dyn core::error::Error) -> &(dyn core::error::Error + core::panic::UnwindSafe) { e }' >> "%t/src/lib.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=NOADD
// NOADD: mismatched types

pub type Word = u16;
#[derive(Clone, Copy)]
pub struct Words<const N: usize>(pub [Word; N]);

impl<const N: usize> Words<N> {
    pub const fn decode(bytes: &[u8]) -> Self {
        let mut out = [0; N];
        let mut i = 0;
        while i < N {
            out[i] = Word::from_be_bytes([bytes[2 * i], bytes[2 * i + 1]]);
            i += 1;
        }
        Self(out)
    }

    pub const fn wrapping_sub(&self, rhs: &Self) -> Self {
        let mut out = [0; N];
        let mut i = 0;
        while i < N {
            out[i] = self.0[i] - rhs.0[i];
            i += 1;
        }
        Self(out)
    }
}

pub type Pair = Words<2>;
pub trait HasSize { type Width: Size; }
pub trait Size { type Buffer; }
impl Size for u16 { type Buffer = [u8; 2]; }
pub struct Packet<N: Size>(pub N::Buffer);
pub type Frame<T> = Packet<<T as HasSize>::Width>;

pub struct Other;
pub trait SliceView: AsRef<[u64]> {}
macro_rules! views {
    ($($t:ident),*) => {
        $(pub trait $t {})*
        pub trait Views: AsRef<Other> $(+ $t)* + SliceView {}
    }
}
views!(S0, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17, S18, S19, S20, S21, S22, S23, S24, S25, S26, S27, S28, S29, S30, S31, S32, S33, S34, S35, S36, S37, S38, S39, S40, S41, S42, S43, S44, S45, S46, S47, S48, S49, S50, S51, S52, S53, S54, S55, S56, S57, S58, S59, S60, S61, S62, S63, S64);

pub trait Sink {
    fn write_byte(&mut self, value: u8) { self.write_slice(&[value]); }
    fn write_slice(&mut self, data: &[u8]);
}
impl<T: Sink + ?Sized> Sink for &mut T {
    fn write_byte(&mut self, value: u8) { (**self).write_byte(value); }
    fn write_slice(&mut self, data: &[u8]) { (**self).write_slice(data); }
}
impl Sink for &mut [u8] {
    fn write_slice(&mut self, data: &[u8]) { self[0] = data[0]; }
}
pub struct Bytes<T>(pub [T; 3]);
impl<T> From<[T; 3]> for Bytes<T> {
    fn from(data: [T; 3]) -> Self { Self(data) }
}
pub fn from_block(data: impl Into<Bytes<u8>>) -> u8 { data.into().0[0] }
pub trait Numeric {}
pub struct Node;
pub struct Flag;
pub trait Expand<R> { type Width; }
impl Expand<Flag> for Node { type Width = u16; }
impl<T: Numeric> Expand<T> for Node { type Width = T; }
pub struct Buffer<S: Expand<Flag>>(pub S::Width);

pub trait Sum {
    fn sum<T: AsRef<[u64]>>(&self, words: T) -> u64 {
        words.as_ref()[0] + words.as_ref()[1]
    }
}

pub trait Visitor<'a> { type Output; }
pub trait Reader {
    fn read<'a, V: Visitor<'a>>(self, v: V) -> V::Output;
}
pub trait Provide<E> {}
pub trait Source<'a> { type Error; }
impl<'a, V: Source<'a>> Source<'a> for &mut V { type Error = V::Error; }
pub struct Input<I, E>(pub I, pub core::marker::PhantomData<E>);
impl<'a, I, T, E> Source<'a> for Input<I, E> where I: Iterator<Item = T>, T: Provide<E> {
    type Error = E;
}
pub trait Take {
    fn take<'a, S: Source<'a>>(&self, source: S);
}
pub trait Report { fn report(&self) -> u8; }
impl Report for () { fn report(&self) -> u8 { 1 } }

use helper::{Input, Provide, Reader, Sum, Take, Visitor};
use core::marker::PhantomData;

pub trait Records<I> {}
pub fn read<R, T, I>(r: R) -> T where R: Reader, T: Records<I> {
    struct Local<T, I>(PhantomData<T>, PhantomData<I>);
    impl<'a, T, I> Visitor<'a> for Local<T, I> where T: Records<I> {
        type Output = T;
    }
    let v = Local(PhantomData, PhantomData);
    r.read(v)
}

struct Item<E>(u8, PhantomData<E>);
impl<E> Provide<E> for Item<E> {}
pub fn consume<E, T: Take>(t: T, v: Vec<u8>) -> Result<(), E> {
    let values = v.into_iter().map(|x| Item(x, PhantomData));
    let mut input = Input(values, PhantomData);
    t.take(&mut input);
    finish(input)
}
fn finish<I, E>(_: Input<I, E>) -> Result<(), E> {
    Ok(())
}

mod prelude { pub use helper::Report; }
pub mod nested {
    use crate::prelude::*;
    pub mod child {
        use super::*;
        pub fn report<T: Report>(v: Option<T>) -> u8 {
            if let Some(x) = v { x.report() } else { ().report() }
        }
    }
}

use helper::{Frame, HasSize, Pair, Words};

pub fn buffer_size(v: helper::Buffer<helper::Node>) -> usize { core::mem::size_of_val(&v) }

pub fn words<T: helper::Views>(v: &T) -> &[u64] {
    let slice: &[u64] = v.as_ref();
    slice
}

pub fn repeat_byte() -> u64 {
    type Chunk = u64;
    const STEP: usize = core::mem::size_of::<Chunk>();
    const ONES: Chunk = Chunk::MAX / 255;
    ONES + STEP as u64
}

pub fn erase<'a>(
    error: &'a (dyn core::error::Error + Send + Sync + core::panic::UnwindSafe),
) -> &'a dyn core::error::Error { error }

pub fn fill(data: &mut [u8]) {
    let mut dst = data;
    let sink: &mut dyn helper::Sink = &mut dst;
    sink.write_byte(27);
}
pub struct Extra;
impl Into<u8> for Extra { fn into(self) -> u8 { 4 } }
fn make<const N: usize>() -> [u8; N] { [31; N] }
pub fn first_byte() -> u8 { helper::from_block(make()) }
pub struct Marker;
impl Sum for Marker {}
pub fn add() -> u64 { Marker.sum([25, 19]) }
impl HasSize for Marker { type Width = u16; }
type Message = Frame<Marker>;
pub fn empty<T, C: FromIterator<T>>() -> C { None.into_iter().collect() }

pub fn parse<T, C>(text: &str) -> Result<C, ()>
where T: core::str::FromStr, C: FromIterator<T>
{
    text.split(',').map(core::str::FromStr::from_str).collect::<Result<_, _>>().map_err(|_| ())
}

pub struct Show<I>(pub I);
impl<I> core::fmt::Display for Show<I>
where
    for<'a> &'a I: IntoIterator,
    for<'a> <&'a I as IntoIterator>::Item: core::fmt::Display,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut it = (&self.0).into_iter();
        if let Some(first) = it.next() { first.fmt(f)?; }
        Ok(())
    }
}

pub struct Count(pub u16);
impl core::ops::ShrAssign<usize> for Count {
    fn shr_assign(&mut self, rhs: usize) { self.0 >>= rhs; }
}
impl TryFrom<&Message> for Count {
    type Error = u8;
    fn try_from(v: &Message) -> Result<Self, u8> { Ok(Count(v.0[0] as u16)) }
}
impl TryFrom<Message> for Count {
    type Error = u8;
    fn try_from(v: Message) -> Result<Self, u8> { Count::try_from(&v) }
}
impl From<Count> for Message {
    fn from(n: Count) -> Self { Message::from(&n) }
}
impl From<&Count> for Message {
    fn from(n: &Count) -> Self { helper::Packet([n.0 as u8, 0]) }
}
pub fn shift(v: Message) -> u16 {
    let mut n = Count::try_from(v).unwrap();
    n >>= 1;
    n.0
}
const DATA: Pair = Pair::decode(&[1, 2, 3, 4]);
pub fn values() -> Pair {
    const LOWER: Pair = DATA.wrapping_sub(&Words([0, 1]));
    LOWER
}

fn main() {
    assert_eq!(inference::buffer_size(helper::Buffer::<helper::Node>(19u16)), 2);
    assert_eq!(inference::repeat_byte(), 0x0101010101010109u64);
    assert_eq!(inference::add(), 44u64);
    let mut buf = [0u8; 1];
    inference::fill(&mut buf);
    assert_eq!(buf[0], 27);
    assert_eq!(inference::first_byte(), 31);
    let words = inference::values();
    println!("decoded {} {}", words.0[0], words.0[1]);
    println!("shifted {}", inference::shift(helper::Packet([34, 0])));
}
