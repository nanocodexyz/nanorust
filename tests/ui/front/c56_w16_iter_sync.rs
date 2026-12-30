// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w16_iter_sync_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w16_iter_sync_bin" | FileCheck "%s"
// CHECK: c56-w16-iter-sync-ok

use std::borrow::Cow;
use std::collections::{BTreeSet, VecDeque};
use std::sync::Once;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Debug, PartialEq)]
struct Steer(u32);

struct Board {
    queues: Vec<VecDeque<Steer>>,
}

impl Board {
    fn steers(&self, index: usize) -> impl Iterator<Item = &Steer> {
        self.queues.get(index).into_iter().flatten()
    }
}

fn fetch_update_pair(start: usize) -> (Result<usize, usize>, usize) {
    let a = AtomicUsize::new(start);
    let r = a.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |v| if v < 10 { Some(v + 3) } else { None });
    (r, a.load(Ordering::SeqCst))
}

fn once_new() -> (bool, u32, bool) {
    let once = Once::new();
    let before = once.is_completed();
    let mut count = 0u32;
    once.call_once(|| count += 1);
    once.call_once(|| count += 10);
    (before, count, once.is_completed())
}

fn vec_extend_btreeset() -> Vec<String> {
    let mut set = BTreeSet::new();
    set.insert(String::from("b"));
    set.insert(String::from("a"));
    set.insert(String::from("c"));
    let mut v = vec![String::from("z")];
    v.extend(set);
    v
}

fn rev_skip_range(n: usize, k: usize) -> Vec<usize> {
    (0..n).skip(k).rev().collect()
}

fn rev_skip_range_next(n: usize, k: usize) -> Option<usize> {
    let mut it = (0..n).skip(k).rev();
    it.next()
}

fn zip_chain_repeat_with(lines: Vec<u32>, links: Vec<Vec<u8>>) -> Vec<(u32, usize)> {
    lines
        .into_iter()
        .zip(links.into_iter().chain(std::iter::repeat_with(Vec::new)))
        .map(|(line, link)| (line, link.len()))
        .collect()
}

fn rfind_enumerate(items: &[String]) -> Option<(usize, String)> {
    items.iter().cloned().enumerate().rfind(|(_, s)| s.len() == 1)
}

fn collect_owned(spans: Vec<String>) -> String {
    spans.into_iter().map(|s| s).collect::<String>()
}

fn collect_cow(spans: Vec<Cow<'static, str>>) -> String {
    spans.into_iter().map(|s| s).collect()
}

fn btree_range(set: &BTreeSet<(u64, u32)>, from: (u64, u32)) -> Vec<(u64, u32)> {
    set.range(from..).copied().collect()
}

fn btree_range_next(set: &BTreeSet<(u64, u32)>, from: (u64, u32)) -> Option<(u64, u32)> {
    let mut it = set.range(from..);
    it.next().copied()
}

fn deque_eq(a: &VecDeque<u64>, b: &VecDeque<u64>) -> bool {
    *a == *b
}

fn deque_steer_eq(a: &VecDeque<Steer>, b: &VecDeque<Steer>) -> bool {
    *a == *b
}

fn map_set_to_deque(set: &BTreeSet<u32>) -> VecDeque<(usize, u32)> {
    set.iter().map(|&t| (t as usize * 2, t)).collect()
}

fn main() {
    assert_eq!(fetch_update_pair(5), (Ok(5), 8));
    assert_eq!(fetch_update_pair(20), (Err(20), 20));
    assert_eq!(once_new(), (false, 1, true));
    assert_eq!(vec_extend_btreeset(), ["z", "a", "b", "c"]);
    assert_eq!(rev_skip_range(6, 2), [5, 4, 3, 2]);
    assert_eq!(rev_skip_range_next(6, 2), Some(5));
    assert_eq!(rev_skip_range_next(2, 5), None);
    assert_eq!(zip_chain_repeat_with(vec![1, 2, 3], vec![vec![1, 2]]), [(1, 2), (2, 0), (3, 0)]);
    let items = vec![String::from("a"), String::from("bb"), String::from("c"), String::from("dd")];
    assert_eq!(rfind_enumerate(&items), Some((2, String::from("c"))));
    assert_eq!(collect_owned(vec![String::from("x"), String::from("y")]), "xy");
    assert_eq!(collect_cow(vec![Cow::Borrowed("p"), Cow::Owned(String::from("q"))]), "pq");
    let set: BTreeSet<(u64, u32)> = [(1, 1), (3, 3), (5, 5), (7, 7)].into_iter().collect();
    assert_eq!(btree_range(&set, (3, 0)), [(3, 3), (5, 5), (7, 7)]);
    assert_eq!(btree_range_next(&set, (4, 0)), Some((5, 5)));
    assert_eq!(btree_range_next(&set, (8, 0)), None);
    let a: VecDeque<u64> = [1, 2, 3].into_iter().collect();
    let mut b: VecDeque<u64> = VecDeque::new();
    b.push_back(2);
    b.push_back(3);
    b.push_front(1);
    assert!(deque_eq(&a, &b));
    assert!(!deque_eq(&a, &VecDeque::new()));
    let sa: VecDeque<Steer> = [Steer(1), Steer(2)].into_iter().collect();
    let sb: VecDeque<Steer> = [Steer(1), Steer(3)].into_iter().collect();
    assert!(deque_steer_eq(&sa, &sa.clone()));
    assert!(!deque_steer_eq(&sa, &sb));
    let board = Board { queues: vec![sa.clone(), VecDeque::new()] };
    let collected: Vec<&Steer> = board.steers(0).collect();
    assert_eq!(collected, [&Steer(1), &Steer(2)]);
    assert_eq!(board.steers(0).last(), Some(&Steer(2)));
    assert_eq!(board.steers(1).last(), None);
    assert_eq!(board.steers(9).last(), None);
    let mut flat = board.steers(0);
    assert_eq!((flat.next(), flat.next(), flat.next()), (Some(&Steer(1)), Some(&Steer(2)), None));
    let tasks: BTreeSet<u32> = [4, 2, 9].into_iter().collect();
    let queue = map_set_to_deque(&tasks);
    assert_eq!(queue.iter().copied().collect::<Vec<_>>(), [(4, 2), (8, 4), (18, 9)]);
    println!("c56-w16-iter-sync-ok");
}
