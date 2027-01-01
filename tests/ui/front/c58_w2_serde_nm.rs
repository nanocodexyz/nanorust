// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/table/src"
// RUN: printf '[package]\nname="lookup"\nversion="0.1.0"\nedition="2021"\n[dependencies]\ntable={path="table"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="table"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/table/Cargo.toml"
// RUN: sed -n '/^pub struct Table/,/^use table::Table/{ /^use table::Table/!p; }' "%s" > "%t.dir/table/src/lib.rs"
// RUN: sed -n '/^use table::Table/,$p' "%s" > "%t.dir/src/lib.rs"
// RUN: printf 'fn main() { lookup::run(); }\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin "%nanorust" build --lib -j 2
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin "%nanorust" build -j 2
// RUN: "%t.dir/target/debug/lookup" | %FileCheck "%s"
// CHECK: 17 29 2 3 true 4

pub struct Table<V>(pub V, pub V);

impl<V, Q: ?Sized> std::ops::Index<&Q> for Table<V> {
    type Output = V;

    fn index(&self, _: &Q) -> &V {
        &self.0
    }
}

impl<V> std::ops::Index<usize> for Table<V> {
    type Output = V;

    fn index(&self, _: usize) -> &V {
        &self.1
    }
}

pub trait Source {}

impl<S: Source + ?Sized> Source for Box<S> {}

pub trait ReadExt: Source {
    fn read(&mut self) -> bool {
        false
    }
}

impl<T: Source + ?Sized> ReadExt for T {}

pub trait Tag {}

impl Tag for u32 {}

pub trait Decode<E> {
    fn decode(self) -> Option<E>;
}

impl<E: Tag> Decode<E> for &str {
    fn decode(self) -> Option<E> {
        None
    }
}

use table::Table;
use table::{Decode, ReadExt};
use std::collections::VecDeque;
use std::ops::Index;

struct Map(Table<u32>);

impl<Q: ?Sized> Index<&Q> for Map {
    type Output = u32;

    fn index(&self, key: &Q) -> &u32 {
        self.0.index(key)
    }
}

impl Map {
    fn read(&mut self) -> u32 {
        *self.0.index(0usize)
    }
}

fn read_map(map: &mut Box<Map>) -> u32 {
    map.read()
}

impl PartialEq<u32> for Map {
    fn eq(&self, key: &u32) -> bool {
        self[key] == *key
    }
}

impl<T: ?Sized> PartialEq<&T> for Map
where
    Self: PartialEq<T>,
{
    fn eq(&self, other: &&T) -> bool {
        *self == **other
    }
}

fn code<E: Into<u32>>(error: E) -> usize {
    let converted = Err::<u32, E>(error).map_err(Into::into);
    match converted {
        Err(value) => std::mem::size_of_val(&value),
        Ok(_) => 0,
    }
}

pub fn decode_size<V>(value: V) -> usize
where
    Map: TryFrom<V>,
    <Map as TryFrom<V>>::Error: Into<u32>,
{
    match Map::try_from(value).map_err(Into::into) {
        Ok(_) => 0,
        Err(error) => std::mem::size_of_val(&error),
    }
}

trait Base {
    fn value(&self) -> u32;
}

impl Base for u32 {
    fn value(&self) -> u32 {
        *self
    }
}

trait Extra: Base {
    fn extra(&self) -> u32 {
        self.value() + 1
    }
}

impl<T: Base> Extra for T {}

fn number() -> impl Base {
    16u32
}

fn append(queue: &mut VecDeque<u32>, value: Option<u32>) {
    queue.extend(value);
}

fn decode_key(key: &str) -> Option<u32> {
    key.decode()
}

pub fn run() {
    assert!(decode_key("key").is_none());
    let mut map = Box::new(Map(Table(number().extra(), 29)));
    let keys: [&[u8]; _] = [b"a", b"abc"];
    let first = *map.index(keys[0]);
    let same = *map == &first;
    let mut queue = VecDeque::new();
    append(&mut queue, None);
    append(&mut queue, Some(read_map(&mut map)));
    let second = queue.pop_front().unwrap();
    assert!(queue.is_empty());
    println!("{} {} {} {} {} {}", first, second, keys.len(), keys[1].len(), same, code(1u8));
}
