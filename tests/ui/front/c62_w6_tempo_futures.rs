// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/protocol/src"
// RUN: printf '[package]\nname="forwarded_calls"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nprotocol={path="protocol"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="protocol"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/protocol/Cargo.toml"
// RUN: sed -n '/^pub trait Source/,/^pub struct End;/p' "%s" > "%t.dir/protocol/src/lib.rs"
// RUN: grep -v '^//' "%s" | sed '/^pub trait Source/,/^pub struct End;/d' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build --lib -j 2
// RUN: mv "%t.dir/src/lib.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 2
// RUN: "%t.dir/target/debug/forwarded_calls"

pub trait Source {
    type Item;
}

pub trait Fallible: Source {
    type Success;
    fn success(&self) -> Option<Self::Success>;
}

impl<S, T, E> Fallible for S
where
    S: Source<Item = Result<T, E>>,
{
    type Success = T;
    fn success(&self) -> Option<T> {
        None
    }
}

pub trait Flush<Item> {
    type Error;
    fn flush(&mut self) -> Result<(), Self::Error>;
    fn restart(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
}

impl<S: Flush<Item>, Item> Flush<Item> for &mut S {
    type Error = S::Error;
    fn flush(&mut self) -> Result<(), S::Error> {
        (**self).flush()
    }
}

pub struct End;

use protocol::{Fallible, Flush, Source};
use std::io::IoSliceMut;
use std::num::Wrapping;
use std::pin::Pin;

struct Wrap<S>(S);

impl<S: Source> Source for Wrap<S> {
    type Item = S::Item;
}

fn success<S: Source<Item = Result<T, E>>, T, E>(s: Wrap<S>) -> Option<T> {
    s.success()
}

impl<S: Flush<I>, I> Flush<I> for Wrap<S> {
    type Error = S::Error;
    fn flush(&mut self) -> Result<(), Self::Error> {
        self.0.flush()
    }
}

fn forward<S: Flush<I, Error = E>, I, E>(mut s: Wrap<Wrap<&mut S>>) -> Result<(), E> {
    s.flush()
}

fn replace<T>(xs: &mut Pin<Box<[T]>>) -> Pin<Box<[T]>> {
    std::mem::replace(xs, Box::pin([]))
}

mod first {
    pub trait Read {
        fn read(self) -> u32;
    }

    impl<T> Read for super::Wrap<T> {
        fn read(self) -> u32 {
            42
        }
    }
}

mod second {
    pub trait Read {
        fn read(self) -> u32;
    }

    impl<T> Read for super::Wrap<T> {
        fn read(self) -> u32 {
            0
        }
    }
}

fn read<T>(wrapped: Wrap<T>) -> u32 {
    use first::Read;
    wrapped.read()
}

fn fill(buf: &mut IoSliceMut<'_>) {
    let bytes: &mut [u8] = &mut **buf;
    bytes[1] = 9;
}

fn main() {
    use std::mem::ManuallyDrop;
    use std::sync::Arc;

    let owned = ManuallyDrop::new(Arc::new(12u32));
    let copy = owned.clone();
    assert!(Arc::strong_count(&owned) == 2);
    drop(ManuallyDrop::into_inner(copy));
    assert!(Arc::strong_count(&owned) == 1);
    drop(ManuallyDrop::into_inner(owned));
    let mut data = [2u8, 3, 4];
    fill(&mut IoSliceMut::new(&mut data));
    assert!(data[1] == 9 && data[2] == 4);
    let mut x = Wrapping(13u64);
    x ^= x >> 1;
    assert!(x.0 == 11);
    x += Wrapping(u64::MAX);
    assert!(x.0 == 10);
    assert!(read(Wrap(1u8)) == 42);
    let mut pinned: Pin<Box<[u8]>> = Box::pin([5u8, 6]);
    let old = replace(&mut pinned);
    assert!(old.len() == 2 && old[1] == 6 && pinned.is_empty());
}
struct Map<S, F>(S, F);

impl<S: Flush<I>, I, E, F: FnOnce(S::Error) -> E> Flush<I> for Map<S, F> {
    type Error = E;
    fn flush(&mut self) -> Result<(), E> {
        Ok(())
    }
}

fn mapped<S: Flush<I>, I, E>(mut map: Map<S, fn(S::Error) -> E>) -> Result<(), E> {
    map.flush()
}

struct Worker<F>(F);

impl<F, I, E> Flush<I> for Worker<F>
where
    F: FnMut(I) -> E,
{
    type Error = E;
    fn flush(&mut self) -> Result<(), Self::Error> {
        self.restart()
    }

    fn restart(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
}

fn view<S: Fallible>(item: &mut S::Success) -> usize
where
    S::Success: AsRef<[u8]>,
{
    item.as_ref().len()
}

struct Pipeline<S: Source>(Wrap<S::Item>);

impl<I, S> Flush<I> for Pipeline<S>
where
    Wrap<S::Item>: Flush<I>,
    S: Source,
{
    type Error = <Wrap<S::Item> as Flush<I>>::Error;

    fn flush(&mut self) -> Result<(), Self::Error> {
        self.0.flush()
    }
}

trait Width {
    type Size;
}

trait Inner {
    type Value;
}

struct Layout<N>(N);

type Length<T> = Layout<<T as Width>::Size>;

trait Construct: Width + Sized {
    fn create(size: &Length<Self>) -> Self;
}

trait WrapValue: Inner + Sized {
    fn wrap(value: Self::Value) -> Self;
}

impl<T: Inner> Width for T
where
    T::Value: Width,
{
    type Size = <T::Value as Width>::Size;
}

impl<T: WrapValue> Construct for T
where
    T::Value: Construct,
{
    fn create(size: &Length<Self>) -> Self {
        Self::wrap(T::Value::create(size))
    }
}

struct Count<T>(usize, std::marker::PhantomData<T>);

impl<T> TryFrom<&[T]> for Count<T> {
    type Error = ();

    fn try_from(value: &[T]) -> Result<Self, ()> {
        Ok(Count(value.len(), std::marker::PhantomData))
    }
}

impl<T> TryFrom<&Vec<T>> for Count<T> {
    type Error = ();

    fn try_from(value: &Vec<T>) -> Result<Self, ()> {
        Self::try_from(value.as_slice())
    }
}
