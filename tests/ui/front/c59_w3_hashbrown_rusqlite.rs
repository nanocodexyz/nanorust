// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/object/src"
// RUN: printf '[package]\nname="field_address"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nobject={path="object"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="object"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/object/Cargo.toml"
// RUN: echo 'pub struct Bag<T>(pub T); impl<T> Bag<T> { pub fn check(&self, test: impl Fn(&T) -> bool) -> bool { test(&self.0) } }' > "%t.dir/object/src/lib.rs"
// RUN: echo 'pub trait Args {} impl Args for [&dyn core::fmt::Debug; 0] {} impl<T> Args for [T; 1] {} impl<T> Bag<T> { pub fn count<P: Args>(&self, _: P) -> usize { 1 } }' >> "%t.dir/object/src/lib.rs"
// RUN: echo 'pub fn check() -> bool { object::Bag(7u32).check(|n| *n == 7) && object::Bag(7u8).count([]) == 1 }' > "%t.dir/src/lib.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 --lib
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 --bin field_address
// RUN: "%t.dir/out/debug/field_address" | %FileCheck "%s"
// CHECK: constant pointers ok

use core::ptr::NonNull;

#[derive(Clone, Copy)]
struct Tag(u8);

impl Tag {
    const EMPTY: Self = Self(237);
}

struct Group(u64);

impl Group {
    const WIDTH: usize = core::mem::size_of::<Self>();

    const fn tags() -> &'static [Tag; Group::WIDTH] {
        #[repr(C)]
        struct Storage {
            align: [Group; 0],
            prefix: u64,
            tags: [Tag; Group::WIDTH],
        }
        const DATA: Storage = Storage {
            align: [],
            prefix: 0,
            tags: [Tag::EMPTY; Group::WIDTH],
        };
        &DATA.tags
    }
}

struct Table {
    start: NonNull<u8>,
    count: usize,
}

impl Table {
    const EMPTY: Self = Table::new();

    const fn new() -> Self {
        Self {
            start: unsafe { NonNull::new_unchecked(Group::tags().as_ptr().cast_mut().cast()) },
            count: 0,
        }
    }

    fn first(&self) -> u8 {
        unsafe { *self.start.as_ptr() }
    }
}

fn clone_ptr<T: ?Sized>(ptr: NonNull<T>) -> NonNull<T> {
    ptr.clone()
}

trait Stream {
    type Item: ?Sized;
    type Error;

    fn all<F: FnMut(&Self::Item) -> bool>(&mut self, f: F) -> Result<bool, Self::Error>;

    fn any<F: FnMut(&Self::Item) -> bool>(&mut self, mut f: F) -> Result<bool, Self::Error>
    where
        Self: Sized,
    {
        self.all(|item| !f(item)).map(|v| !v)
    }
}

struct One(u32);

impl Stream for One {
    type Item = u32;
    type Error = ();

    fn all<F: FnMut(&u32) -> bool>(&mut self, mut f: F) -> Result<bool, ()> {
        Ok(f(&self.0))
    }
}

bitflags::bitflags! {
    /// Access mask
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub struct Mask: u32 {
        /// Read
        const READ = 1;
        /// Write
        const WRITE = 2;
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key(String);

impl std::borrow::Borrow<str> for Key {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

trait Params {
    fn size(&self) -> usize;
}

impl Params for [&dyn core::fmt::Debug; 0] {
    fn size(&self) -> usize {
        0
    }
}

impl<T> Params for [T; 1] {
    fn size(&self) -> usize {
        1
    }
}

struct Request;

impl Request {
    fn run<P: Params>(&self, p: P) -> usize {
        p.size()
    }
}

trait Buffer {
    type Item;
}

impl Buffer for [u8; 2] {
    type Item = u8;
}

struct Sink<A: Buffer>(Option<A>);

impl<A: Buffer> Sink<A> {
    fn write(&self, bytes: &[A::Item]) -> usize {
        bytes.len()
    }
}

struct Record<A: Buffer>(usize, core::marker::PhantomData<A>);

impl<'a, A: Buffer> From<&'a [A::Item]> for Record<A> {
    fn from(bytes: &'a [A::Item]) -> Self {
        Self(bytes.len(), core::marker::PhantomData)
    }
}

struct Geometry {
    size: usize,
    alignment: usize,
}

impl Geometry {
    const fn new<T>() -> Self {
        let layout = core::alloc::Layout::new::<T>();
        Self {
            size: layout.size(),
            alignment: if layout.align() > 2 { layout.align() } else { 2 },
        }
    }
}

impl<A: Buffer> Record<A> {
    const GEOMETRY: Geometry = Geometry::new::<A>();
}

fn check_inference() {
    let bytes = [8u8, 13, 21];
    let record = Record::<[u8; 2]>::from(&bytes[..]);
    assert_eq!(record.0, 3);
    let geometry = Record::<[u8; 2]>::GEOMETRY;
    assert_eq!(geometry.size, 2);
    assert_eq!(geometry.alignment, 2);
    assert_eq!(Request.run([]), 0);
    assert_eq!(object::Bag(7u8).count([]), 1);
    let sink = Sink(None);
    assert_eq!(sink.write(&[3u8, 5][..]), 2);
    let typed: Sink<[u8; 2]> = sink;
    assert!(typed.0.is_none());
}

fn check_ffi() {
    use std::ffi::{CStr, CString};
    let source = b"ab\0";
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(&source[..]) };
    assert_eq!(cstr.to_bytes().len(), 2);
    let err = CString::new("a\0b").unwrap_err();
    let copy = err.clone();
    assert!(copy == err);
    assert!(copy != CString::new("a\0c").unwrap_err());
    assert_eq!(format!("{:?}", copy), "NulError(1, [97, 0, 98])");
}

std::thread_local! {
    static TOTAL: std::cell::RefCell<usize> = const { std::cell::RefCell::new(1) };
}

fn check_collections() {
    let keys = [[1u8; 16], [3; 16], [5; 16]];
    assert_eq!(keys.binary_search(&[3; 16]), Ok(1));
    assert_eq!(keys.binary_search(&[4; 16]), Err(2));
    let mut set = std::collections::HashSet::new();
    for key in keys {
        set.insert(key);
    }
    let mut values = Vec::new();
    values.extend(set.drain());
    assert_eq!(values.len(), 3);
    assert!(set.is_empty());
    for item in values {
        assert!(set.insert(item));
    }
    let mut count = 0usize;
    for _ in set.drain() {
        count += 1;
    }
    assert_eq!(count, 3);
    assert!(set.is_empty());
    let mut map = std::collections::BTreeMap::<(u8, Vec<u8>), u8>::new();
    map.insert((1, vec![2]), 3);
    assert!(map.range((1, Vec::new())..).next().is_some());
}

fn check_borrows() {
    use std::borrow::Cow;
    let number = 29u32;
    let owned: Option<Cow<'_, u32>> = Some(Cow::Owned(17));
    let borrowed = Some(Cow::Borrowed(&number));
    assert_eq!(owned.as_deref(), Some(&17));
    assert_eq!(borrowed.as_deref(), Some(&29));
    std::thread_local! {
        static SAVED: std::cell::RefCell<Vec<u8>> = std::cell::RefCell::new(Vec::new());
    }
    SAVED.with_borrow_mut(|slot| slot.push(7));
    assert_eq!(SAVED.with_borrow(|slot| slot[0]), 7);
    let value = TOTAL.with_borrow_mut(|n| {
        *n += 3;
        *n
    });
    assert_eq!(value, 4);
    assert_eq!(TOTAL.with_borrow(|n| *n), 4);
}

fn main() {
    check_borrows();
    check_collections();
    assert!(object::Bag(23u32).check(|item| *item == 23));
    check_inference();
    check_ffi();
    let mut flags = Mask::READ;
    flags |= Mask::WRITE;
    assert!(flags.contains(Mask::READ));
    assert_eq!(flags.bits(), 3);
    let mut map = std::collections::BTreeMap::new();
    map.insert(Key(String::from("k")), 7u32);
    assert_eq!(map.get("k").copied(), Some(7));
    assert!(map.get("absent").is_none());
    assert!(One(9).any(|n| *n == 9).unwrap());
    assert_eq!(Table::EMPTY.first(), 237);
    const TAGS: &[Tag] = Group::tags();
    assert_eq!(TAGS.len(), Group::WIDTH);
    assert_eq!(TAGS[3].0, 237);
    let table = &Table::EMPTY;
    assert_eq!(table.count, 0);
    let thin = clone_ptr(table.start);
    assert_eq!(thin.as_ptr() as usize % 8, 0);
    assert_eq!(unsafe { *thin.as_ptr().add(7) }, 237);
    let values = [8u16, 13, 21];
    let wide = NonNull::from(&values[..]);
    let cloned = clone_ptr(wide);
    assert!(cloned == wide);
    let slice = unsafe { cloned.as_ref() };
    assert_eq!(slice.len(), 3);
    assert_eq!(slice[2], 21);
    println!("constant pointers ok");
}
