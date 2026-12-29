// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_collection_terminals"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_collection_terminals" | %FileCheck "%s" --match-full-lines
// CHECK: deque 2 2 1 4 true
// CHECK-NEXT: heap 4 0 2 1 3 true
// CHECK-NEXT: sum 14 0
// CHECK-NEXT: keys Keys { values: {} }
// CHECK-NEXT: keys Keys { values: {41} }
// CHECK-NEXT: set {41}
// CHECK-NEXT: map {7: 9}

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct Identity(u64);

impl Hasher for Identity {
    fn write(&mut self, _: &[u8]) {}
    fn write_u64(&mut self, n: u64) {
        self.0 = n;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Default, Debug)]
struct Keys {
    values: HashSet<u64, BuildHasherDefault<Identity>>,
}

fn total(values: impl Iterator<Item = u64>) -> u64 {
    values.map(|x| x as u32).filter(|x| *x > 1).map(u64::from).sum()
}

fn main() {
    let mut deque = VecDeque::with_capacity(4);
    deque.push_back(9);
    deque.push_back(1);
    deque.push_back(4);
    deque.push_back(1);
    deque.pop_front();
    deque.push_back(7);
    let mut iter = deque.iter();
    let mut calls = 0;
    let index = iter.rposition(|x| {
        calls += 1;
        *x == 1
    });
    let front = *iter.next().unwrap();
    let back = *iter.next_back().unwrap();
    println!("deque {} {} {} {} {}", index.unwrap(), calls, front, back, iter.rposition(|_| true).is_none());

    let scores = [8u64, 5, 8, 3];
    let mut heap: BinaryHeap<(u64, Reverse<usize>)> = scores.iter().enumerate().map(|(i, n)| (*n, Reverse(i))).collect();
    let len = heap.len();
    let mut indices = [0usize; 4];
    for i in 0..4 {
        let (_, Reverse(index)) = heap.pop().unwrap();
        indices[i] = index;
    }
    println!("heap {} {} {} {} {} {}", len, indices[0], indices[1], indices[2], indices[3], heap.is_empty());
    println!("sum {} {}", total((0u64..6).map(|x| x)), total(0u64..0));

    let mut keys = Keys::default();
    println!("keys {:?}", keys);
    keys.values.insert(41);
    println!("keys {:?}", keys);
    println!("set {:?}", keys.values);
    let mut map = HashMap::<u64, u64>::new();
    map.insert(7, 9);
    println!("map {:?}", map);
}
