// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "allocator_layout"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/app/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/allocator_layout" | FileCheck "%s"
// CHECK: layout and receivers ok

use core::alloc::Layout;
use core::any::Any;
use core::mem::{MaybeUninit, size_of};
use core::ops::{Add, Deref, DerefMut, Mul, Neg};
use core::ptr::{self, NonNull};

struct Slot<T: ?Sized>(*mut T);

impl<T> Slot<T> {
    const INITIAL: usize = if size_of::<T>() == 1 { 8 } else if size_of::<T>() <= 1024 { 4 } else { 1 };
}

impl<T> Slot<MaybeUninit<T>> {
    fn initialized(self) -> *mut T {
        self.0 as *mut T
    }
}

impl<T> Slot<[MaybeUninit<T>]> {
    fn initialized(self) -> *mut [T] {
        self.0 as *mut [T]
    }
}

impl Slot<dyn Any> {
    fn tag(self) -> u32 { 1 }
}

impl Slot<dyn Any + Send> {
    fn tag(self) -> u32 { 2 }
}

impl Slot<dyn Any + Send + Sync> {
    fn tag(self) -> u32 { 3 }
}

struct Cell<T>(T);

impl<T> Deref for Cell<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}

impl<T> DerefMut for Cell<T> {
    fn deref_mut(&mut self) -> &mut T { &mut self.0 }
}

trait Sink {
    fn write(&mut self, bytes: &[u8]);
}

impl<T: Sink> Sink for Cell<T> {
    fn write(&mut self, bytes: &[u8]) { self.0.write(bytes); }
}

fn put<T>(slot: &mut Cell<MaybeUninit<T>>, value: T) {
    slot.write(value);
}

struct Vec<T>(std::vec::Vec<T>);

impl<T> Extend<T> for Vec<T> {
    fn extend<I: IntoIterator<Item=T>>(&mut self, items: I) { self.0.extend(items); }
}

impl<'a, T: Copy + 'a> Extend<&'a T> for Vec<T> {
    fn extend<I: IntoIterator<Item=&'a T>>(&mut self, items: I) { self.0.extend(items); }
}

fn copied<T: Copy>(items: &[T]) -> Vec<T> {
    let mut v = Vec(std::vec::Vec::new());
    v.extend(items);
    v
}

fn sum<A: Add<B>, B>(a: A, b: B) -> <A as Add<B>>::Output { a + b }
fn negate<A: Neg>(a: A) -> <A as Neg>::Output { -a }

struct Meters(u32);
struct Offset(u32);

impl Add<Offset> for Meters {
    type Output = u32;
    fn add(self, rhs: Offset) -> u32 { self.0 + rhs.0 }
}

trait Finish<X> {
    fn finish(self, value: X) -> u32;
}

impl Finish<u32> for u32 {
    fn finish(self, value: u32) -> u32 { self + value }
}

fn square_then<T: Copy + Mul>(x: T, offset: u32) -> u32
where <T as Mul>::Output: Finish<u32>
{
    (x * x).finish(offset)
}

mod internal {
    pub type Eq = usize;
}

mod middle {
    use crate::internal::*;
    pub fn number() -> Eq { 42 }
}

mod consumer {
    use crate::middle::*;
    pub struct Key;
    impl PartialEq for Key {
        fn eq(&self, _: &Self) -> bool { true }
    }
    impl Eq for Key {}
    pub fn answer() -> usize { number() }
}

trait Count {
    const COUNT: usize;
}

struct Five;

impl Count for Five {
    const COUNT: usize = 5;
}

trait Prior {
    type Previous;
}

impl Prior for u32 {
    type Previous = Five;
}

type Prev<N> = <N as Prior>::Previous;

fn previous_size<N: Prior>() -> usize where Prev<N>: Count {
    Prev::<N>::COUNT
}

unsafe fn take_pair<T>(raw: *const T) -> [T; 2] {
    let pair = unsafe { ptr::read(raw as _) };
    pair
}

#[repr(transparent)]
struct Tail([u8]);

struct Mark<T: ?Sized>(core::marker::PhantomData<T>, usize);

impl<T> From<T> for Mark<T> {
    fn from(_: T) -> Self { Mark(core::marker::PhantomData, 0) }
}

impl From<&Tail> for Mark<Tail> {
    fn from(_: &Tail) -> Self { Mark(core::marker::PhantomData, 1) }
}

fn choose(tail: &Tail) -> Mark<Tail> {
    (*tail).into()
}

#[derive(Clone, Copy)]
struct Pos(usize);

impl TryFrom<Pos> for usize {
    type Error = ();
    fn try_from(v: Pos) -> Result<usize, ()> { Ok(v.0) }
}

fn part(bytes: &[u8], start: Pos, end: Pos) -> Result<&[u8], ()> {
    bytes.get(start.try_into()?..end.try_into()?).ok_or(())
}

fn identity(value: Pos) -> Result<Pos, core::convert::Infallible> {
    value.try_into()
}

impl Add<Pos> for Result<Pos, ()> {
    type Output = Self;
    fn add(self, rhs: Pos) -> Self { Ok(Pos(self?.0 + rhs.0)) }
}

fn length(bytes: &[u8]) -> Result<Pos, ()> {
    bytes.iter().fold(Ok(Pos(0)), |acc, b| acc + Pos(*b as usize))
}

fn first_slice<T: Copy>(slice: &mut [T]) -> T { slice[0] }

const UNUSED: usize = usize::max_value();
const EMPTY: *mut u8 = 1 as *mut u8;
type Word = u32;
const fn word_bytes(word: Word) -> [u8; 4] { word.to_ne_bytes() }
const WORD_BYTES: [u8; 4] = word_bytes(0x01020304);

fn sentinel(p: *mut u8) -> bool {
    match p { EMPTY => true, _ => false }
}

trait Block {
    type Word;
    type Words: AsRef<[Self::Word]>;
}

struct Words<B: Block>(B::Words);

impl<B: Block<Word = u32>> Words<B> where B::Words: AsRef<[u32]> {
    fn count(&self) -> usize { self.0.as_ref().len() }
}

struct Pair;
impl Block for Pair {
    type Word = u32;
    type Words = [u32; 2];
}

mod guards {
    use super::*;
    pub fn check() {
        let state = core::cell::RefCell::new((4u32, 9u32));
        {
            let (mut a, mut b) = core::cell::RefMut::map_split(state.borrow_mut(), |s| (&mut s.0, &mut s.1));
            *a += 1;
            *b += 2;
            drop(a);
            assert!(state.try_borrow().is_err());
            assert_eq!(*b.deref(), 11);
        }
        let (a, b) = core::cell::Ref::map_split(state.borrow(), |s| (&s.0, &s.1));
        assert_eq!(*a, 5);
        drop(a);
        assert!(state.try_borrow_mut().is_err());
        drop(b);
        assert!(state.try_borrow_mut().is_ok());
        let buffers = core::cell::RefCell::new(([2u8, 3], [7u8, 11]));
        let (first, second) = core::cell::Ref::map_split(buffers.borrow(), |pair| (&pair.0[..], &pair.1[..]));
        assert_eq!(first.len(), 2);
        assert_eq!(second[1], 11);
    }
}

fn local_traits() -> usize {
    let a = {
        trait Width { const VALUE: usize; }
        impl Width for u8 { const VALUE: usize = 1; }
        <u8 as Width>::VALUE
    };
    let b = {
        trait Width { const VALUE: usize; }
        impl Width for u8 { const VALUE: usize = 2; }
        <u8 as Width>::VALUE
    };
    a * 10 + b
}

trait DefaultStatic {
    fn size() -> usize { 2 }
    fn slice_size() -> usize where Self: Sized { <[Self]>::size() }
}

impl DefaultStatic for u32 {}
impl<T: DefaultStatic> DefaultStatic for [T] {}

fn borrow_opaque<T: AsRef<[u8]>>(data: &T) -> &impl AsRef<[u8]> { data }
fn borrow_opaque_mut<T: AsMut<[u8]>>(data: &mut T) -> &mut impl AsMut<[u8]> { data }

fn main() {
    assert_eq!(<u32 as DefaultStatic>::slice_size(), 2);
    assert_eq!(local_traits(), 12);
    guards::check();
    let words = Words::<Pair>([11, 19]);
    assert_eq!(words.count(), 2);
    let second = |data: &[u32], index| data[index..=index + 1][1];
    assert_eq!(second(&[11, 19], 0), 19);
    static COUNTER: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(UNUSED);
    let count = COUNTER.load(core::sync::atomic::Ordering::Relaxed);
    assert!(matches!(count, UNUSED));
    assert!(sentinel(EMPTY));
    assert!(!sentinel(core::ptr::null_mut()));
    assert_eq!(WORD_BYTES[0], 4);
    let mut entries = std::vec::Vec::new();
    entries.push(67u32);
    assert_eq!(first_slice(entries.as_mut()), 67);
    let a = core::time::Duration::new(1, 2);
    let b = core::time::Duration::new(1, 3);
    assert!(a.partial_cmp(&b) == Some(core::cmp::Ordering::Less));
    let invalid = [0xffu8];
    let short_utf8 = [0xc2u8];
    let first = core::str::from_utf8(&invalid).unwrap_err();
    let second = core::str::from_utf8(&short_utf8).unwrap_err();
    assert!(first != second);
    assert!(first == first);
    assert_eq!(identity(Pos(2)).unwrap().0, 2);
    assert_eq!(consumer::answer(), 42);
    assert_eq!(previous_size::<u32>(), 5);
    let mut bytes = [4u8, 9];
    let alias = core::ptr::from_mut(borrow_opaque_mut(&mut bytes)) as *mut u8;
    assert!(alias == bytes.as_mut_ptr());
    let shared = core::ptr::from_ref(borrow_opaque(&bytes)) as *const u8;
    assert!(shared == bytes.as_ptr());
    assert_eq!(part(&bytes, Pos(1), Pos(2)).unwrap()[0], 9);
    assert_eq!(length(&bytes).unwrap().0, 13);
    let slice: &[u8] = &bytes;
    let tail = unsafe { &*(slice as *const [u8] as *const Tail) };
    assert_eq!(choose(tail).1, 1);
    assert_eq!(unsafe { take_pair(bytes.as_ptr())[1] }, 9);
    let layout = Layout::array::<u32>(3).unwrap();
    assert_eq!(layout.size(), 12);
    assert_eq!(layout.align(), 4);
    assert!(Layout::array::<u32>(usize::MAX / 4 + 1).is_err());
    assert_eq!(Layout::array::<()>(usize::MAX).unwrap().size(), 0);
    assert_eq!(Layout::new::<u64>().align(), 8);
    assert_eq!(NonNull::<u32>::dangling().as_ptr() as usize, 4);
    let mut data = [3u32, 7, 11];
    let raw = data.as_mut_ptr();
    let view = ptr::slice_from_raw_parts(raw, 3);
    let mutable = ptr::slice_from_raw_parts_mut(raw, 3);
    assert!(view == mutable);
    let short = ptr::slice_from_raw_parts(raw, 1);
    assert!(short != mutable);
    assert!(short < mutable);
    assert_eq!(unsafe { Layout::for_value(&*view).size() }, 12);
    let mut p = NonNull::new(raw).unwrap();
    unsafe { *p.as_mut() = 17; }
    assert_eq!(data[0], 17);
    assert_eq!(Slot::<u8>::INITIAL, 8);
    assert_eq!(Slot::<u32>::INITIAL, 4);
    assert_eq!(Slot::<[u8; 1025]>::INITIAL, 1);
    let arr = mutable as *mut [MaybeUninit<u32>];
    assert!(Slot::<[MaybeUninit<u32>]>::initialized(Slot(arr)) == mutable);
    let obj: &mut (dyn Any + Send + Sync) = &mut data[0];
    let ptr = obj as *mut (dyn Any + Send + Sync);
    assert_eq!(Slot(ptr).tag(), 3);
    assert_eq!(unsafe { *(ptr as *mut u32) }, 17);
    let mut cell = Cell(MaybeUninit::<u32>::uninit());
    put(&mut cell, 91);
    assert_eq!(unsafe { cell.0.assume_init() }, 91);
    let result = copied(&data);
    assert_eq!(result.0[1], 7);
    assert_eq!(sum(Meters(8), Offset(5)), 13);
    assert_eq!(square_then(6u32, 2), 38);
    assert_eq!(negate(5i32), -5);
    println!("layout and receivers ok");
}
