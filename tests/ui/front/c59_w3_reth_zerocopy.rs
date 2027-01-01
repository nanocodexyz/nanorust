// RUN: rm -rf "%t" && mkdir -p "%t/app/src" "%t/bits/src"
// RUN: printf '[package]\nname="bits"\nversion="0.1.0"\nedition="2024"\n' > "%t/bits/Cargo.toml"
// RUN: printf '[package]\nname="projections"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nbits={path="../bits"}\n' > "%t/app/Cargo.toml"
// RUN: sed '/^use bits/,$d' "%s" | grep -v '^//' > "%t/bits/src/lib.rs"
// RUN: sed -n '/^use bits/,$p' "%s" > "%t/app/src/main.rs"
// RUN: printf '#[cfg_attr(all(),cfg(any()))] mod disabled { #[macro_export] macro_rules! selected_value { () => { 1 } } }\n#[cfg(all())] mod active { #[macro_export] macro_rules! selected_value { () => { 9 } } }\n' > "%t/app/src/options.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/app/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/projections" | %FileCheck "%s"
// CHECK: projections ok
// RUN: sed -i 's/let item = construct(n);/let item = construct(false);/' "%t/app/src/main.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/app/Cargo.toml" --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: mismatched types: expected usize, found bool

pub trait Number {
    const VALUE: usize;
}

pub struct One;
impl Number for One {
    const VALUE: usize = 1;
}

pub struct Append<N>(pub N);
impl<N: Number> Number for Append<N> {
    const VALUE: usize = (N::VALUE << 1) | 1;
}

use bits::{Append, Number, One};
mod options;
use core::ops::Deref;

fn value<N: Number>() -> usize { N::VALUE }

struct Words<const N: usize>([u8; N]);
trait Width<const N: usize> {
    const WORDS: Words<N>;
}
impl Width<2> for One {
    const WORDS: Words<2> = Words([2, 3]);
}

impl<const N: usize> Words<N> {
    fn make<T: Width<N>>() -> Self { T::WORDS }
}

trait ByteView: Deref<Target = [u8]> {}
impl ByteView for &[u8] {}

fn opaque<T: ByteView>(bytes: &T) -> &impl ByteView { bytes }
fn view<T: ByteView>(bytes: &T) -> &[u8] { opaque(bytes).deref() }

trait Shape {
    type Meta;
    fn create(meta: Self::Meta) -> Self;
}
impl Shape for usize {
    type Meta = usize;
    fn create(meta: usize) -> Self { meta }
}

fn construct<T: Shape>(meta: T::Meta) -> T { T::create(meta) }
fn delayed<T: Shape<Meta = usize>>(n: usize) -> T {
    let item = construct(n);
    item
}

struct Shared;
struct Unique;
struct Proof;
trait Access<A, R> {}
impl<T> Access<Shared, Proof> for T {}
impl<T> Access<Unique, ()> for T {}
trait Cast<T, A, R> {}
impl<T, A, R> Cast<T, A, (R,)> for T where T: Access<A, R> {}
fn guarded<T, R>(x: T) -> T where T: Cast<T, Shared, R> { x }
fn inferred<T>(x: T) -> T { guarded(x) }

trait Repr {
    type Bytes;
}
impl Repr for One {
    type Bytes = [u8; 4];
}
fn zero() -> [u8; 4] { <One as Repr>::Bytes::default() }

trait Combine<Rhs = Self> {
    fn combine(&self, rhs: Rhs) -> u8;
}
impl Combine for u8 {
    fn combine(&self, rhs: u8) -> u8 { *self + rhs }
}
fn plus<T: Combine>(x: T, y: T) -> u8 { x.combine(y) }

trait Count {
    fn count() -> usize;
    fn slice_count() -> usize where Self: Sized { <[Self]>::count() }
}
const _: () = {
    impl<T: Count> Count for [T] {
        fn count() -> usize { T::count() + 1 }
    }
};
impl Count for u8 {
    fn count() -> usize { 2 }
}

const fn tag(name: &str) -> u32 {
    let bytes = name.as_bytes();
    let mut result = [0u8; 4];
    let mut i = 0;
    while i < bytes.len() {
        result[i] = bytes[i];
        i += 1;
    }
    u32::from_le_bytes(result)
}

trait Label<const ID: u32> {
    fn label() -> u8;
}
impl Label<{ tag("ab") }> for One {
    fn label() -> u8 { 7 }
}

struct ErrPart<T>(u8, core::marker::PhantomData<T>);
struct ErrWhole<T>(ErrPart<T>);
impl<T> From<ErrPart<T>> for ErrWhole<T> {
    fn from(e: ErrPart<T>) -> Self { Self(e) }
}
impl<T> ErrPart<T> {
    fn new(code: u8) -> Self { Self(code, core::marker::PhantomData) }
}

fn convert<T>(item: Result<(), u8>) -> Result<(), ErrWhole<T>> {
    item.map_err(ErrPart::new)?;
    Ok(())
}

fn pointer_len(data: &mut [u8]) -> usize {
    let ptr = core::ptr::NonNull::new(data.as_mut_ptr()).unwrap();
    core::ptr::NonNull::slice_from_raw_parts(ptr, data.len()).as_ptr().len()
}

trait Field<Selector, const INDEX: usize> {
    type Item;
}
impl<T> Field<(), 0> for (T,) {
    type Item = T;
}
struct Read<T>(T);
impl<T, S, const INDEX: usize> Field<S, INDEX> for Read<T>
where T: Field<S, INDEX>
{
    type Item = <T as Field<S, INDEX>>::Item;
}

fn project<T: Field<S, 0>, S>(_: T) -> Option<T::Item> { None }
fn selected<T>(v: T) -> Option<T> { project(Read((v,))) }

struct State<T>(T);
trait HasValue {
    type Value;
}
impl<T> HasValue for State<T> {
    type Value = T;
}
struct Handle<S>(S);
impl<S: HasValue<Value = u8>> Handle<S> {
    fn size(self) -> usize { 1 }
}
fn open<V: Default>() -> Handle<State<V>> { Handle(State(V::default())) }
fn use_inferred() -> usize {
    let h = open();
    h.size()
}

struct Guard<T, Data, F> where F: FnMut(&Data, &mut T) {
    value: T,
    data: Data,
    action: F,
}
fn assign(slot: &mut u32, new: u32) {
    let mut guard = Guard {
        value: slot,
        data: new,
        action: |&data, ptr| { **ptr = data; },
    };
    (guard.action)(&guard.data, &mut guard.value);
}

fn sign(n: isize) -> i8 {
    if n.is_negative() { -1 } else if n.is_positive() { 1 } else { 0 }
}

fn relaxed(order: core::sync::atomic::Ordering) -> bool {
    order == core::sync::atomic::Ordering::Relaxed
}

struct Batch<T>(Vec<T>);
struct Invalid;
impl<T> TryFrom<Vec<T>> for Batch<T> {
    type Error = Invalid;
    fn try_from(rows: Vec<T>) -> Result<Self, Invalid> { Ok(Batch(rows)) }
}
fn batch<T>(rows: Vec<T>) -> Result<Batch<T>, Invalid> { rows.try_into() }

trait Digit: Number {}
impl Digit for Append<One> {}
trait Measure {
    type N: Digit;
}
trait SizedItem: Measure {
    fn len() -> usize { Self::N::VALUE }
}
impl Measure for One {
    type N = Append<One>;
}
impl SizedItem for One {}

trait Inner { type T; }
trait Wrap: Inner {}
struct Container;
impl Inner for Container { type T = One; }
impl Wrap for Container {}
impl<T: Inner> Measure for T where T::T: Measure {
    type N = <T::T as Measure>::N;
}
fn forwarded<T: Wrap>(n: <T as Measure>::N) -> <T::T as Measure>::N where T::T: SizedItem { n }

trait Base<X> { const ID: usize; }
trait Middle: Sized + Base<Option<Self>> {}
trait Top: Middle {}
impl Base<Option<u8>> for u8 { const ID: usize = 5; }
impl Middle for u8 {}
impl Top for u8 {}
fn through<T: Top>() -> usize { T::ID }

struct Record<T> { value: T }
trait Build {
    type Output;
    fn build(self) -> Self::Output;
}
impl Build for u8 {
    type Output = Record<u8>;
    fn build(self) -> Self::Output { Self::Output { value: self } }
}
trait Rebuild: Build {
    fn rebuild(self) -> Self::Output;
}
impl Rebuild for u8 {
    fn rebuild(self) -> Self::Output { Self::Output { value: self + 1 } }
}
struct Flag(u8);
impl From<u8> for Flag {
    fn from(n: u8) -> Self { Self(n) }
}
struct Buffer<T>([T; 2]);
impl<T> Deref for Buffer<T> {
    type Target = [T];
    fn deref(&self) -> &[T] { &self.0 }
}
impl<T: Default> Default for Buffer<T> {
    fn default() -> Self { Self([T::default(), T::default()]) }
}
fn make_buffer() -> Buffer<u8> {
    let data = Buffer::default();
    assert_eq!(data[..].len(), 2);
    data
}
trait Configured {
    #[cfg(any())]
    fn omitted(input: NotDefined);
}
const fn level(v: u8) -> u8 {
    #[allow(unused)]
    if v > 10 { return 10; }
    v
}
const LEVEL: u8 = level(9);
trait Accumulate<Rhs = Self>: core::ops::AddAssign<Rhs> {}
impl<T, Rhs> Accumulate<Rhs> for T where T: core::ops::AddAssign<Rhs> {}
trait ByRef<Rhs = Self>: for<'a> Accumulate<&'a Rhs> {}
struct Total(u32);
impl core::ops::AddAssign<&Total> for Total {
    fn add_assign(&mut self, rhs: &Total) { self.0 += rhs.0; }
}
impl ByRef for Total {}
fn accumulate<T: ByRef>(mut x: T, y: &T) -> T { x += y; x }

trait Sink { fn feed(&mut self); }
impl Sink for Vec<u8> { fn feed(&mut self) { self.push(1); } }
fn consume(sink: &mut dyn Sink) { sink.feed(); }
fn fill() -> usize {
    let mut data = Vec::new();
    consume(&mut data);
    data.len()
}
trait Mark {}
impl Mark for u8 {}
fn count_borrowed<B, T: ?Sized + Mark>(list: &[B]) -> usize where B: core::borrow::Borrow<T> {
    list.len()
}
fn count<T: Mark>(list: &[T]) -> usize { count_borrowed(list) }
struct Counter<const N: usize>(u8);
trait Factor { fn factor() -> usize; }
trait SizedCode<const WIDTH: usize> { fn width() -> usize; }
const fn encoded(n: usize) -> usize {
    if n < 6 { 1 } else { usize::BITS as usize - n.leading_zeros() as usize }
}
const fn half(n: usize) -> usize { n.div_ceil(2) }
const _: () = {
    {
        const N: usize = 9;
        const K: usize = half(N);
        impl Factor for Counter<K> { fn factor() -> usize { 2 } }
    }
    {
        const N: usize = 13;
        const K: usize = half(N);
        impl Factor for Counter<K> { fn factor() -> usize { 3 } }
        impl SizedCode<{ K + encoded(K) }> for Counter<K> { fn width() -> usize { 10 } }
    }
};
impl Factor for One { fn factor() -> usize { 5 } }
impl<const N: usize> Counter<N> {
    fn accept<const EXTRA: usize>(&self, v: &(impl Factor + ?Sized)) -> usize { N + EXTRA }
    fn run(&self) -> usize { self.accept::<2>(&One) }
}
fn numbers(x: f64, n: i32) {
    let wrapped = core::num::Wrapping(n);
    assert_eq!(wrapped.clone().0, n);
    assert_eq!(u128::from_be(1u128 << 120), 1);
    assert_eq!(0xf0u8.count_zeros(), 4);
    assert_eq!(1u128.count_zeros(), 127);
    assert_eq!(i32::checked_div_euclid(n, 3), Some(-3));
    assert_eq!(i32::checked_rem_euclid(n, 3), Some(2));
    assert!(i32::checked_div_euclid(n, 0).is_none());
    assert!(i32::checked_rem_euclid(i32::MIN, -1).is_none());
    assert!(x.is_normal());
    assert!(!0.0f64.is_subnormal());
    assert!(f32::from_bits(1).is_subnormal());
    assert!(!f32::INFINITY.is_normal());
    assert_eq!(unsafe { x.to_int_unchecked::<i32>() }, -7);
    assert_eq!(x.div_euclid(3.0), -3.0);
    assert_eq!(x.rem_euclid(-3.0), 2.0);
    assert_eq!(3.0f64.hypot(4.0), 5.0);
    assert_eq!(0.0f32.sin_cos(), (0.0, 1.0));
    assert_eq!(0.0f64.acos().to_degrees(), 90.0);
    assert_eq!(1.0f32.exp2().recip(), 0.5);
}
fn main() {
    assert_eq!(Counter::<5>::factor(), 2);
    assert_eq!(Counter::<7>::factor(), 3);
    assert_eq!(<Counter<7> as SizedCode<10>>::width(), 10);
    let counter: Counter<5> = Counter(0u8);
    assert_eq!(counter.run(), 7);
    numbers(-7.0, -7);
    assert_eq!(fill(), 1);
    assert_eq!(count(&[1u8, 2]), 2);
    assert_eq!(accumulate(Total(5), &Total(7)).0, 12);
    assert_eq!(make_buffer()[0], 0);
    assert_eq!(LEVEL, 9);
    let _: core::fmt::Error = core::fmt::Error::default();
    let flag: Flag = 1.into();
    assert_eq!(flag.0, 1);
    assert_eq!(2u8.build().value, 2);
    assert_eq!(2u8.rebuild().value, 3);
    assert_eq!(through::<u8>(), 5);
    use core::sync::atomic::{AtomicU32, Ordering};
    let counter = AtomicU32::new(12);
    assert_eq!(counter.fetch_nand(10, Ordering::SeqCst), 12);
    assert_eq!(counter.load(Ordering::SeqCst), !8u32);
    assert_eq!(One::len(), 3);
    let _ = forwarded::<Container>(Append(One));
    assert!(batch(Vec::<u8>::new()).is_ok());
    assert!(relaxed(core::sync::atomic::Ordering::Relaxed));
    assert!(!relaxed(core::sync::atomic::Ordering::Acquire));
    assert_eq!(u16::default(), 0);
    assert_eq!(crate::selected_value!(), 9);
    assert_eq!(sign(-1), -1);
    assert_eq!(sign(0), 0);
    assert_eq!(sign(2), 1);
    let mut slot = 0;
    assign(&mut slot, 19);
    assert_eq!(slot, 19);
    assert!(selected(1u8).is_none());
    assert_eq!(use_inferred(), 1);
    assert_eq!(<One as Label<25185>>::label(), 7);
    assert_eq!(pointer_len(&mut [1, 2, 3]), 3);
    assert!(convert::<u8>(Ok(())).is_ok());
    assert_eq!(plus(2u8, 9), 11);
    assert_eq!(u8::slice_count(), 3);
    assert_eq!(value::<Append<Append<One>>>(), 7);
    assert_eq!(Words::<2>::make::<One>().0[1], 3);
    let data: &[u8] = &[3, 5];
    assert_eq!(view(&data)[1], 5);
    assert_eq!(delayed::<usize>(9), 9);
    assert_eq!(inferred(11u8), 11);
    assert_eq!(zero()[0], 0);
    println!("projections ok");
}
