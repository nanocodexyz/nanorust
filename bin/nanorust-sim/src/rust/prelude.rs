pub const PRELUDE: &str = r#"#![allow(unused, dead_code, unused_mut, unused_variables, unused_assignments, unreachable_code, unused_parens, non_snake_case)]
#![allow(arithmetic_overflow, unconditional_panic, overflowing_literals, unused_must_use)]
use std::collections::{BTreeMap, HashMap};
use std::cell::RefCell;
use std::hash::{BuildHasherDefault, Hasher};
use std::num::NonZero;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

#[derive(Default)]
pub struct Fnv(pub u64);

impl Hasher for Fnv {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

#[derive(Clone, PartialEq)]
pub struct FMap<K: std::hash::Hash + Eq, V>(pub HashMap<K, V, BuildHasherDefault<Fnv>>);

impl<K: std::hash::Hash + Eq, V> Default for FMap<K, V> {
    fn default() -> Self {
        FMap(HashMap::default())
    }
}

impl<K: std::hash::Hash + Eq, V> std::ops::Deref for FMap<K, V> {
    type Target = HashMap<K, V, BuildHasherDefault<Fnv>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<K: std::hash::Hash + Eq, V> std::ops::DerefMut for FMap<K, V> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<K: std::hash::Hash + Eq, V> FromIterator<(K, V)> for FMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        FMap(iter.into_iter().collect())
    }
}

impl<K: std::hash::Hash + Eq + Ord + std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for FMap<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut entries: Vec<(&K, &V)> = self.0.iter().collect();
        entries.sort_by(|a, b| a.0.cmp(b.0));
        f.debug_map().entries(entries).finish()
    }
}

pub fn mix(h: u64, v: u64) -> u64 {
    (h ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(17) ^ (h >> 29)
}

pub static DROPS: AtomicU64 = AtomicU64::new(0);

pub fn drop_note(v: u64) {
    let _ = DROPS.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |d| Some(mix(d, v)));
}

pub fn cap(s: String) -> String {
    s.chars().take(48).collect()
}

pub fn vcap<T>(mut v: Vec<T>) -> Vec<T> {
    v.truncate(48);
    v
}

pub trait Hsh {
    fn hsh(&self) -> u64;
}

macro_rules! hsh_small {
    ($($t:ty),*) => { $(impl Hsh for $t { fn hsh(&self) -> u64 { *self as u64 } })* };
}
hsh_small!(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize);

macro_rules! hsh_nonzero {
    ($($t:ty),*) => { $(impl Hsh for NonZero<$t> { fn hsh(&self) -> u64 { mix(self.get().hsh(), 0x2e) } })* };
}
hsh_nonzero!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

impl Hsh for u128 {
    fn hsh(&self) -> u64 {
        mix(*self as u64, (*self >> 64) as u64)
    }
}

impl Hsh for i128 {
    fn hsh(&self) -> u64 {
        mix(*self as u64, (*self >> 64) as u64)
    }
}

impl Hsh for bool {
    fn hsh(&self) -> u64 {
        *self as u64 + 7
    }
}

impl Hsh for char {
    fn hsh(&self) -> u64 {
        *self as u64 ^ 0xc4a7
    }
}

impl Hsh for f32 {
    fn hsh(&self) -> u64 {
        if self.is_nan() { 0x7fc0_0000 } else { self.to_bits() as u64 }
    }
}

impl Hsh for f64 {
    fn hsh(&self) -> u64 {
        if self.is_nan() { 0x7ff8_0000_0000_0000 } else { self.to_bits() }
    }
}

impl Hsh for str {
    fn hsh(&self) -> u64 {
        self.bytes().fold(0x5717, |a, b| mix(a, b as u64))
    }
}

impl Hsh for String {
    fn hsh(&self) -> u64 {
        self.as_str().hsh()
    }
}

impl<T: Hsh> Hsh for [T] {
    fn hsh(&self) -> u64 {
        self.iter().fold(self.len() as u64, |a, x| mix(a, x.hsh()))
    }
}

impl<T: Hsh, const N: usize> Hsh for [T; N] {
    fn hsh(&self) -> u64 {
        self[..].hsh() ^ 0xa1
    }
}

impl<T: Hsh> Hsh for Vec<T> {
    fn hsh(&self) -> u64 {
        self[..].hsh() ^ 0xb2
    }
}

impl<T: Hsh> Hsh for Option<T> {
    fn hsh(&self) -> u64 {
        match self {
            Some(x) => mix(1, x.hsh()),
            None => 0x0e,
        }
    }
}

impl<T: Hsh + ?Sized> Hsh for Box<T> {
    fn hsh(&self) -> u64 {
        mix((**self).hsh(), 0xb0)
    }
}

impl<T: Hsh + ?Sized> Hsh for &T {
    fn hsh(&self) -> u64 {
        (**self).hsh()
    }
}

impl<A: Hsh> Hsh for (A,) {
    fn hsh(&self) -> u64 {
        mix(self.0.hsh(), 1)
    }
}

impl<A: Hsh, B: Hsh> Hsh for (A, B) {
    fn hsh(&self) -> u64 {
        mix(mix(self.0.hsh(), 2), self.1.hsh())
    }
}

impl<A: Hsh, B: Hsh, C: Hsh> Hsh for (A, B, C) {
    fn hsh(&self) -> u64 {
        mix(mix(mix(self.0.hsh(), 3), self.1.hsh()), self.2.hsh())
    }
}

impl<K: Hsh, V: Hsh> Hsh for BTreeMap<K, V> {
    fn hsh(&self) -> u64 {
        self.iter().fold(0xbbbb, |a, (k, v)| mix(mix(a, k.hsh()), v.hsh()))
    }
}

impl<K: Hsh + std::hash::Hash + Eq, V: Hsh> Hsh for FMap<K, V> {
    fn hsh(&self) -> u64 {
        self.iter().fold(0xcccc, |a, (k, v)| a.wrapping_add(mix(k.hsh(), v.hsh())))
    }
}

pub fn g_fold<T: Hsh>(xs: &[T], seed: u64) -> u64 {
    xs.iter().fold(seed, |a, x| mix(a, x.hsh()))
}

pub fn g_pick<T: Clone>(xs: &[T], i: usize, fallback: T) -> T {
    if xs.is_empty() { fallback } else { xs[i % xs.len()].clone() }
}

pub fn g_pair<A: Hsh, B: Hsh>(a: &A, b: &B) -> u64 {
    mix(a.hsh(), b.hsh().rotate_left(7))
}

pub fn g_count<T: PartialEq>(xs: &[T], probe: &T) -> usize {
    xs.iter().filter(|x| *x == probe).count()
}

pub fn g_dyn(x: &dyn Hsh) -> u64 {
    x.hsh() ^ 0x5555
}

pub fn g_max<T: PartialOrd + Copy>(a: T, b: T) -> T {
    if a > b { a } else { b }
}

#[inline(never)]
pub fn g_id<T>(x: T) -> T {
    x
}

#[inline(never)]
pub fn g_pick2<T>(a: T, b: T, first: bool) -> T {
    if first { a } else { b }
}

pub fn g_apply<F: Fn(u64) -> u64>(f: F, x: u64) -> u64 {
    f(f(x))
}

pub fn g_swap<A: Clone, B: Clone>(pair: &(A, B)) -> (B, A) {
    (pair.1.clone(), pair.0.clone())
}

"#;
