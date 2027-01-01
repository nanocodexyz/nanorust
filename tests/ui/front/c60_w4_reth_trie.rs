// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname="associated_array"\nversion="0.1.0"\nedition="2024"\n' > "%t/Cargo.toml"
// RUN: sed '/^use core::num/,$d' "%s" | grep -v '^//' > "%t/src/lib.rs"
// RUN: sed -n '/^use core::num/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin associated_array --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/associated_array" | %FileCheck "%s"
// CHECK: signed wrappers ok
// RUN: sed -i 's/Storage<u16>/Storage<u32>/' "%t/src/lib.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: mismatched types

macro_rules! forward { ($($token:tt)*) => { $($token)* } }
macro_rules! empty { () => {} }
macro_rules! value { () => { 17 } }

pub fn tail() -> i32 {
    forward! { value!() }
    empty! {}
}

macro_rules! conditional {
    () => { #[cfg(any())] forward! { 0 } }
}

pub fn conditional_tail() -> i32 {
    forward! { 42 }
    conditional! {}
}

pub fn separate() -> i32 {
    forward! { value!() }
    19
}

pub fn formatted(f: &mut core::fmt::Formatter<'_>, n: i32) -> core::fmt::Result {
    forward! { write!(f, "number {n}") }
    empty! {}
}

pub trait Shape {
    type Storage<T>: AsRef<[T]> + AsMut<[T]> + IntoIterator<Item = T>;
}
pub struct Pair;
impl Shape for Pair {
    type Storage<T> = [T; 2];
}

pub struct Array<T, S: Shape>(pub S::Storage<T>);

pub fn view<T, S: Shape>(array: &Array<T, S>) -> &[T] {
    array.0.as_ref()
}

pub fn view_mut<T, S: Shape>(array: &mut Array<T, S>) -> &mut [T] {
    array.0.as_mut()
}

pub fn first<T, S: Shape>(array: Array<T, S>) -> Option<T> {
    array.0.into_iter().next()
}

pub fn fixed() -> <Pair as Shape>::Storage<u16> { [1u16, 2] }

pub fn too_short<T>() -> Result<(), core::array::TryFromSliceError> {
    <&[T; 1]>::try_from([].as_slice()).map(|_| ())
}

pub trait Visit { type Value; }
pub trait Read {
    type Error;
    fn read<V: Visit>(self, v: V) -> Result<V::Value, Self::Error>;
}
struct Reader<T>(core::marker::PhantomData<T>);
impl<T, S: Shape> Visit for Reader<Array<T, S>> {
    type Value = Array<T, S>;
}
pub fn parse<T, S: Shape, R: Read>(r: R) -> Result<Array<T, S>, R::Error> {
    let reader = Reader(core::marker::PhantomData);
    r.read(reader)
}

pub trait Source { type Kind; }
pub struct Holder<C: Source>(pub C::Kind);
pub trait Build<I> {
    type Data;
    fn build(data: &Self::Data) -> Self;
}
pub trait Child<I>: Build<I> {
    fn wrap(data: &Self::Data) -> Self;
}
impl<C: Source, I> Build<I> for Holder<C> where C::Kind: Build<I> {
    type Data = <C::Kind as Build<I>>::Data;
    fn build(data: &Self::Data) -> Self { Self(C::Kind::build(data)) }
}
impl<C: Source, I> Child<I> for Holder<C> where Self: Build<I>, C::Kind: Build<I, Data=Self::Data> {
    fn wrap(data: &Self::Data) -> Self { Self::build(data) }
}

use core::ops::{Shl, ShlAssign};
#[derive(Copy, Clone)]
pub struct Flag(u32);
impl Flag {
    fn shl(&self, shift: u32) -> Self { Flag(self.0 << shift) }
}
impl Shl<usize> for Flag {
    type Output = Self;
    fn shl(self, shift: usize) -> Self { Flag::shl(&self, shift as u32) }
}
impl ShlAssign<usize> for Flag {
    fn shl_assign(&mut self, shift: usize) { *self = self.shl(shift); }
}
impl Flag { const WIDTH: u32 = 32; }
pub fn filled() -> [u8; 32] { [0u8; Flag::WIDTH as _] }

use core::num::{NonZeroI8, NonZeroI128};
fn signed(x: NonZeroI8) -> i8 { (-x).get() }
fn wide(x: NonZeroI128) -> i128 { (-x).get() }
fn borrowed(x: &NonZeroI8) -> i8 { (-x).get() }

fn main() {
    let small = NonZeroI8::new(17).unwrap();
    assert_eq!(signed(small), -17);
    assert_eq!(borrowed(&small), -17);
    let large = NonZeroI128::new(1i128 << 92).unwrap();
    assert_eq!(wide(large), -(1i128 << 92));
    println!("signed wrappers ok");
}
