// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname="rebind"\nversion="0.1.0"\nedition="2024"\n' > "%t/Cargo.toml"
// RUN: cp "%s" "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin rebind --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/rebind" | %FileCheck "%s"
// RUN: mkdir -p "%t/source/src"
// RUN: printf '[dependencies]\nsource={path="source"}\n' >> "%t/Cargo.toml"
// RUN: printf '[package]\nname="source"\nversion="0.1.0"\nedition="2024"\n' > "%t/source/Cargo.toml"
// RUN: echo 'pub trait Pick { fn pick<T>(x: T) -> T; } pub mod layer { use crate::Pick; pub mod nested { use super::*; pub struct First; impl Pick for First { fn pick<T>(x: T) -> T { x } } } }' > "%t/source/src/lib.rs"
// RUN: echo 'use source::{Pick, layer::nested::First}; pub fn run() -> u32 { First::pick(37u32) }' > "%t/src/lib.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// CHECK: rebound: 9 12 17

macro_rules! rebind {
    ($($name:ident),*) => {
        $(
            let mut $name = $name;
            let mut $name = unsafe { core::pin::Pin::new_unchecked(&mut $name) };
        )*
    };
}

macro_rules! private_binding {
    ($value:expr) => {{
        let ref mut index = 5u32;
        *index += $value;
        *index
    }};
}

fn run(value: u32) -> u32 {
    rebind!(value);
    let mut change = || *value.as_mut().get_mut() += 2;
    change();
    *value.as_ref().get_ref()
}

use core::task::{RawWaker, RawWakerVTable, Waker};
use core::sync::atomic::{AtomicUsize, Ordering};

static WAKES: AtomicUsize = AtomicUsize::new(0);

unsafe fn copy_waker(_: *const ()) -> RawWaker { raw_waker() }
unsafe fn wake(_: *const ()) { WAKES.fetch_add(1, Ordering::SeqCst); }
unsafe fn discard(_: *const ()) {}
const TABLE: RawWakerVTable = RawWakerVTable::new(copy_waker, wake, wake, discard);

const fn raw_waker() -> RawWaker {
    RawWaker::new(core::ptr::null(), &TABLE)
}

fn waker() -> &'static Waker {
    struct Holder(RawWaker);
    unsafe impl Sync for Holder {}
    static INSTANCE: Holder = Holder(raw_waker());
    unsafe { &*(&INSTANCE.0 as *const RawWaker as *const Waker) }
}

trait Increment {
    fn increment(&mut self);
}

impl Increment for u32 {
    fn increment(&mut self) { *self += 1; }
}

fn erase<T: Increment + 'static>(item: &mut T) -> *mut dyn Increment {
    item as *mut dyn Increment
}

fn length<B: core::ops::Deref<Target = [u8]>>(bytes: B) -> usize {
    bytes.len()
}

fn main() {
    let bytes = [7u8, 2, 5];
    assert_eq!(length(&bytes[..]), 3);
    waker().wake_by_ref();
    assert_eq!(WAKES.load(Ordering::SeqCst), 1);
    let mut n = 10u32;
    let ptr = erase(&mut n);
    unsafe { (*ptr).increment(); }
    assert_eq!(n, 11);
    let first = 7u32;
    let second = 11u32;
    rebind!(first, second);
    *first.as_mut().get_mut() += 2;
    *second.as_mut().get_mut() += 1;
    let index = 12u32;
    let result = private_binding!(index);
    assert_eq!(run(5), 7);
    println!("rebound: {} {} {}", *first.as_ref().get_ref(), *second.as_ref().get_ref(), result);
}
