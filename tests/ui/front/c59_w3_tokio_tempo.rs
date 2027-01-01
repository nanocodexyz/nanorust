// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="w3_tokio_tempo"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2
// RUN: "%t.dir/target/debug/w3_tokio_tempo" | %FileCheck "%s"
// CHECK: cursor projection deque ok

use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::io::{Cursor, IoSlice, Write};
use std::pin::Pin;

use std::marker::{PhantomData, PhantomPinned};
use std::ptr::NonNull;
use std::task::{Poll, RawWaker, RawWakerVTable, Waker};

type Byte = i8;

const fn signed_view(input: &[u8]) -> &[Byte] {
    let len = input.len();
    let ptr = input.as_ptr();
    unsafe { core::slice::from_raw_parts(ptr.cast::<Byte>(), len) }
}

const fn seed(n: u32) -> [Byte; 8] {
    let bytes = n.to_ne_bytes();
    let src = signed_view(&bytes);
    let mut out = [0; 8];
    let mut i = 0;
    while i < src.len() {
        out[i + 2] = src[i];
        i += 1;
    }
    out
}

const SEED: [Byte; 8] = seed(0x0102ff04);

struct Number(std::num::NonZeroU64);

impl std::fmt::Display for Number {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

struct Empty();

impl Empty {
    fn construct() -> Self {
        Self()
    }
}

fn poll_pinned<F: std::future::Future>(mut value: Pin<&mut F>, cx: &mut std::task::Context<'_>) -> Poll<F::Output> {
    value.as_mut().poll(cx)
}

fn forward<F: std::future::Future>(f: F) -> Option<F::Output> {
    fn accept<T: std::future::Future>(_f: T) -> Option<T::Output> {
        None
    }
    accept(Box::pin(f))
}

unsafe fn raw(ptr: *const ()) -> RawWaker {
    RawWaker::new(ptr, &RawWakerVTable::new(raw, notify, notify, notify))
}

unsafe fn notify(ptr: *const ()) {
    let counter = ptr as *mut u32;
    *counter += 1;
}

fn wake_and_drop() {
    let mut count = 0u32;
    let ptr = &mut count as *mut u32;
    let mut waker = std::mem::ManuallyDrop::new(unsafe { Waker::from_raw(raw(ptr.cast())) });
    waker.wake_by_ref();
    unsafe {
        let p = &mut *waker as *mut Waker;
        p.drop_in_place();
    }
    assert_eq!(count, 2);
    let mut copy = 0u32;
    unsafe { (&mut copy as *mut u32).copy_from_nonoverlapping(ptr, 1) };
    assert_eq!(copy, 2);
}

macro_rules! project {
    ([$name:ident $vis:vis]) => {
        struct $name<'a, T> {
            inner: &'a mut T,
        }
        const _: () = {
            struct Projection<'a, T> {
                field: &'a mut T,
            }
            impl<'a, T> $name<'a, T> {
                $vis fn project(self: Pin<&mut Self>) -> Projection<'_, T> {
                    let this = unsafe { self.get_unchecked_mut() };
                    Projection { field: this.inner }
                }
            }
        };
    };
}

project!([Wrapper]);

fn main() {
    assert_eq!(SEED[3], -1);
    assert_eq!(SEED[4], 2);
    let number = Number(std::num::NonZeroU64::new(9).unwrap());
    assert_eq!(format!("{}", number), "9");
    let mut option = Some(6u32);
    let mut pinned = Pin::new(&mut option);
    *pinned.as_mut().as_pin_mut().unwrap().get_mut() = 8;
    assert_eq!(*pinned.as_ref().as_pin_ref().unwrap().get_ref(), 8);
    pinned.set(None);
    assert!(option.is_none());
    wake_and_drop();
    let _empty = Empty::construct();
    let _marker: PhantomData<*mut u8> = Default::default();
    let mut word = 0u8;
    let ptr = NonNull::from(&mut word);
    let cloned = ptr.clone();
    assert_eq!(format!("{:?}", cloned), format!("{:p}", ptr.as_ptr()));
    assert_eq!(format!("{:?}", PhantomPinned), "PhantomPinned");
    assert_eq!(format!("{:?}", Poll::Ready(9u32)), "Ready(9)");
    let start = std::time::Instant::now();
    assert_eq!(start.partial_cmp(&start), Some(std::cmp::Ordering::Equal));
    let mut field = 4u32;
    let mut value = Wrapper { inner: &mut field };
    *Pin::new(&mut value).project().field += 1;
    assert_eq!(field, 5);

    let mut queue = VecDeque::new();
    queue.push_back(1u32);
    queue.push_back(2u32);
    queue.push_front(0u32);
    let mut iter = queue.into_iter();
    assert_eq!(iter.next(), Some(0));
    assert_eq!(iter.next_back(), Some(2));
    assert_eq!(iter.next(), Some(1));
    assert!(iter.next().is_none());

    let mut storage = [0u8; 4];
    let mut cursor = Cursor::new(&mut storage[..]);
    let bufs = [IoSlice::new(b"ab"), IoSlice::new(b"cd")];
    assert_eq!(cursor.write(b"!").unwrap(), 1);
    assert_eq!(cursor.write_vectored(&bufs).unwrap(), 3);
    cursor.flush().unwrap();
    assert_eq!(storage, *b"!abc");
    let mut bytes = vec![42u8; 2];
    let mut growing = Cursor::new(&mut bytes);
    assert_eq!(growing.write(b"e").unwrap(), 1);
    assert_eq!(growing.write_vectored(&bufs).unwrap(), 4);
    growing.flush().unwrap();
    assert_eq!(bytes.as_slice(), &b"eabcd"[..]);
    let mut owned = Cursor::new(Vec::<u8>::new());
    assert_eq!(owned.write_vectored(&bufs).unwrap(), 4);
    let mut fixed = Cursor::new(vec![0u8; 1].into_boxed_slice());
    assert_eq!(fixed.write_vectored(&bufs).unwrap(), 1);

    let values = (0..3usize).map(|n| n + 1).collect::<Box<_>>();
    let array: Box<[usize; 3]> = values.try_into().unwrap();
    assert_eq!(array[2], 3);
    assert_eq!(format!("{:?}", UnsafeCell::new(Some(7u8))), "UnsafeCell { .. }");
    println!("cursor projection deque ok");
}
