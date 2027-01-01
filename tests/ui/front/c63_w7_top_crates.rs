// REQUIRES: x86_64
// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname="ecosystem"\nversion="0.1.0"\nedition="2021"\n' > "%t/Cargo.toml"
// RUN: cp "%s" "%t/src/lib.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t/store" "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: mv "%t/src/lib.rs" "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t/store" "%nanorust" build --bin ecosystem --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env RUST_LIB_BACKTRACE=0 RUST_BACKTRACE=1 "%t/out/debug/ecosystem" | %FileCheck "%s"
// CHECK: remainders 3 -5
// CHECK-NEXT: fields 1 2 2 3
// CHECK-NEXT: slices 17 23 0
// CHECK-NEXT: converted 4
// CHECK-NEXT: joined red.blue
// CHECK-NEXT: escaped \u{e9} \n A
// CHECK-NEXT: changed 9
// CHECK-NEXT: disabled true
// CHECK-NEXT: dynamic 3 7
// CHECK-NEXT: adapters 4 second 11
// CHECK-NEXT: imported 6
// CHECK-NEXT: order -1 0 1
// CHECK-NEXT: map 2
// CHECK-NEXT: boxed 7
// CHECK-NEXT: masks 2 2147549185
// RUN: env RUST_LIB_BACKTRACE=1 RUST_BACKTRACE=0 "%t/out/debug/ecosystem" | %FileCheck "%s" --check-prefix=ENABLED
// ENABLED: disabled false

use std::borrow::Cow;
use std::ops::{DerefMut, Rem};

#[cfg(test)]
thread_local! {
    static NEVER: MissingType = unreachable!();
}

fn wide<T>() -> [u8; 4294967296] {
    let mut bytes = [0u8; 4294967296];
    let _slice = &mut bytes as &mut [u8];
    bytes
}

fn payload(input: &[u8]) -> u8 {
    match (input.len(), input) {
        (1, s) | (3, [b'{', s @ .., b'}']) => s[0],
        _ => 0,
    }
}

struct Count(usize);
impl TryFrom<&str> for Count {
    type Error = u8;

    fn try_from(text: &str) -> Result<Self, Self::Error> {
        Ok(Count(text.len()))
    }
}
impl TryFrom<String> for Count {
    type Error = u8;

    fn try_from(text: String) -> Result<Self, Self::Error> {
        Count::try_from(text.as_ref())
    }
}

fn target<T: DerefMut>(val: &mut T) -> &mut T::Target {
    &mut *val
}

pub fn visit<'a, I, K, V>(data: &'a I)
where
    &'a I: IntoIterator<Item = (K, V)>,
{
    for (key, value) in data {
        let _ = (key, value);
    }
}

trait Store<T>: FromIterator<T> {}
impl<T> Store<T> for Vec<T> {}
pub fn gather<S: Store<u32>>(items: &[u32]) -> S {
    let out = items.iter().filter_map(|n| Some(*n + 1)).collect();
    out
}

trait Label {}
struct Tag;
impl Label for Tag {}
impl dyn Label {
    fn id(&self) -> u32 {
        3
    }
    fn get(&self) -> u32 {
        self.id()
    }
}
impl dyn Label + Send {
    fn take(#[allow(unused_mut)] mut self: Box<Self>) -> u32 {
        self.id()
    }
    fn id(&self) -> u32 {
        7
    }
    fn get(&self) -> u32 {
        self.id()
    }
}

struct Id(usize);
impl<T> std::ops::Index<Id> for [T] {
    type Output = T;

    fn index(&self, id: Id) -> &T {
        &self[id.0]
    }
}
fn lookup<T: AsRef<str>>(items: &[T]) -> &str {
    items[Id(1)].as_ref()
}

struct Pair<L, R>(L, R);
impl<L: AsRef<U>, R: AsRef<U>, U> AsRef<U> for Pair<L, R> {
    fn as_ref(&self) -> &U {
        self.0.as_ref()
    }
}
impl<L: AsRef<[U]>, R: AsRef<[U]>, U> AsRef<[U]> for Pair<L, R> {
    fn as_ref(&self) -> &[U] {
        self.0.as_ref()
    }
}
fn check<A: AsRef<[U]>, U>() {}
fn propagate<L: AsRef<[U]>, R: AsRef<[U]>, U>() {
    check::<Pair<L, R>, _>()
}

mod entries {
    pub const NUMBERS: &[u32] = &[7, 11];
}
fn table() -> u32 {
    use crate::entries as imported;
    const TABLE: &[(&str, &[u32])] = &[("seed", imported::NUMBERS)];
    TABLE[0].1[1]
}
fn sum() -> u32 {
    let mut n = 0;
    each!(val, {
        n += val;
    });
    n
}
macro_rules! each {
    ($name:tt, $body:expr) => {{
        let mut idx = 0;
        while idx < 3 {
            let $name = idx + 1;
            $body;
            idx += 1;
        }
    }};
}
pub(crate) use each;

mod input {
    use std::io as streams;

    pub fn first(mut reader: impl streams::Read) -> streams::Result<usize> {
        reader.read(&mut [0; 1])
    }
}

fn order(a: &[u8], b: &[u8]) -> i32 {
    let left = a.iter().map(|v| v.to_ascii_lowercase());
    let right = b.iter().map(|v| v.to_ascii_lowercase());
    left.partial_cmp(right).unwrap() as i32
}
fn map_count() -> usize {
    use std::any::TypeId;
    use std::collections::HashMap;
    let mut first = HashMap::new();
    first.insert(TypeId::of::<u8>(), 3u32);
    let mut second = HashMap::new();
    second.insert(TypeId::of::<u16>(), 4u32);
    second.extend(first);
    second.len()
}
fn masks() -> (u32, u32) {
    use std::arch::x86_64::*;
    let mut buf = [0u8; 33];
    buf[1] = 128;
    buf[17] = 255;
    buf[32] = 129;
    unsafe {
        let left = _mm_loadu_si128(buf.as_ptr().cast());
        let x = _mm_max_epu8(left, _mm_set1_epi8(64));
        let lo = _mm_movemask_epi8(_mm_andnot_si128(_mm_set1_epi8(15), x));
        let right = _mm256_lddqu_si256(buf.as_ptr().add(1).cast());
        let y = _mm256_max_epu8(right, _mm256_set1_epi8(64));
        let hi = _mm256_movemask_epi8(_mm256_andnot_si256(_mm256_set1_epi8(15), y));
        (lo as u32, hi as u32)
    }
}

fn main() {
    let a: f32 = <f32 as Rem>::rem(17.0, 7.0);
    let b: f64 = <f64 as Rem>::rem(-19.0, 7.0);
    println!("remainders {} {}", a as i32, b as i32);
    let mut parts = "a,bc,def".split(',');
    let one = parts.next().unwrap();
    let mut copy = parts.clone();
    let two = copy.next().unwrap();
    let other = parts.next().unwrap();
    let three = copy.next().unwrap();
    println!("fields {} {} {} {}", one.len(), two.len(), other.len(), three.len());
    println!("slices {} {} {}", payload(&[17]), payload(&[123, 23, 125]), payload(&[1, 2, 3]));
    let count = Count::try_from(String::from("rust")).unwrap();
    println!("converted {}", count.0);
    let words: [Cow<'_, str>; 2] = [Cow::Borrowed("red"), Cow::Owned(String::from("blue"))];
    println!("joined {}", words.join("."));
    let escaped = 'é'.escape_default().collect::<String>();
    let newline = '\n'.escape_default().collect::<String>();
    let plain = 'A'.escape_default().collect::<String>();
    println!("escaped {} {} {}", escaped, newline, plain);
    let mut n = Box::new(3u32);
    *target(&mut n) = 9;
    println!("changed {}", *n);
    let trace = std::backtrace::Backtrace::capture();
    println!("disabled {}", trace.status() == std::backtrace::BacktraceStatus::Disabled);
    let tag = Tag;
    let first: &dyn Label = &tag;
    let second: &(dyn Label + Send) = &tag;
    println!("dynamic {} {}", <dyn Label>::get(first), second.get());
    let values: Vec<u32> = gather(&[1, 2, 3]);
    println!("adapters {} {} {}", values[2], lookup(&["first", "second"]), table());
    println!("imported {}", sum());

    println!("order {} {} {}", order(b"a", b"B"), order(b"A", b"a"), order(b"ab", b"A"));
    println!("map {}", map_count());
    let boxed: Box<dyn Label + Send> = Box::new(Tag);
    println!("boxed {}", boxed.take());
    let (lo, hi) = masks();
    println!("masks {} {}", lo, hi);
}
