// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c58_w2_nanocloud"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'set -eu; cd "$2"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_STORE="$2/store" "$1" build -j 2' _ "%nanorust" "%t.dir"
// RUN: "%t.dir/target/debug/c58_w2_nanocloud" | %FileCheck "%s"
// CHECK: w2-nanocloud-ok

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, VecDeque};
use std::future::Future;
use std::io::{self, BufRead, BufReader};
use std::ops::{Bound, Index, IndexMut, RangeBounds};
use std::path::{Path, PathBuf};
use std::pin::Pin;
use std::sync::mpsc;
use std::task::{Context, Poll, Waker};
use std::time::Duration;

struct Extent {
    lo: usize,
    hi: usize,
}

static BOUNDS: Extent = Extent { lo: 3, hi: 7 };
const WIDTH: usize = BOUNDS.hi - BOUNDS.lo;
struct Table<const N: usize>([u8; N]);
static TABLE: Table<WIDTH> = Table([5, 6, 7, 8]);

struct Hook {
    callback: Option<fn(u32) -> u32>,
}
const HOOKS: &[Hook] = &[Hook {
    callback: Some(|x| {
        static OFFSET: u32 = 2;
        x + OFFSET
    }),
}];

impl Index<Extent> for [u8] {
    type Output = [u8];
    fn index(&self, index: Extent) -> &[u8] {
        &self[index.lo..index.hi]
    }
}
impl IndexMut<Extent> for [u8] {
    fn index_mut(&mut self, index: Extent) -> &mut [u8] {
        &mut self[index.lo..index.hi]
    }
}

enum Step<A, B> {
    First(A),
    Last(B),
}

const fn as_float(bits: u64) -> f64 {
    f64::from_bits(bits)
}

fn front() {
    const ONE: f64 = as_float(0x3ff0_0000_0000_0000);
    const TWO: f32 = f32::from_bits(0x4000_0000);
    assert!(ONE == 1.0 && TWO == 2.0);
    let mut keys = BTreeMap::new();
    keys.insert(String::from("b"), 3u32);
    let mut range = keys.range::<str, _>((Bound::Included("a"), Bound::Unbounded));
    assert_eq!(*range.next().unwrap().1, 3);
    const WIDTH8: usize = '界'.len_utf8();
    const WIDTH16: usize = '🦀'.len_utf16();
    assert_eq!(WIDTH8 + WIDTH16, 5);
    assert_eq!(TABLE.0[3], 8);
    assert_eq!((HOOKS[0].callback.unwrap())(3), 5);
    let mut data = [0u8, 1, 2, 3];
    let slice = &mut data[..];
    slice[Extent { lo: 1, hi: 3 }][0] = 9;
    assert_eq!(slice[Extent { lo: 1, hi: 3 }][0], 9);
    let step = Step::<u32, u8>::First(77);
    assert!(matches!(step, Step::First(77)));
    let maps = [1u32, 2].iter().map(|&x| [x].iter().map(|&n| (n, n + 1)).collect()).collect();
    let maps: Vec<HashMap<u32, u32>> = maps;
    assert_eq!(maps[1].get(&2), Some(&3));
}

fn collections() {
    let mut slot = std::cell::OnceCell::new();
    slot.set(Some(String::from("kept"))).unwrap();
    assert_eq!(slot.take().unwrap().unwrap(), "kept");
    assert!(slot.take().is_none());
    let mut heap = BinaryHeap::new();
    heap.push(4u32);
    heap.push(9);
    let mut iter = heap.iter();
    assert_eq!(iter.next(), Some(&9));
    assert_eq!(iter.next(), Some(&4));
    assert_eq!(iter.next(), None);
    let mut dq = VecDeque::new();
    dq.push_front(1u32);
    dq.push_back(3);
    dq.insert(1, 2);
    dq.insert(0, 0);
    dq.insert(4, 4);
    for i in 0..5 {
        assert_eq!(dq.pop_front(), Some(i));
    }
    let first = BTreeSet::from_iter(vec![4u32, 2, 1, 2]);
    let second = BTreeSet::from([2u32, 3, 5]);
    assert!(!first.is_subset(&second));
    assert!(BTreeSet::from([1u32, 4]).is_subset(&first));
    let mut union = first.union(&second);
    for i in 1..=5 {
        assert_eq!(union.next(), Some(&i));
    }
    assert!(union.next().is_none());
    let (tx, rx) = mpsc::channel();
    tx.send(12u32).unwrap();
    let mut available = rx.try_iter();
    assert_eq!(available.next(), Some(12));
    assert_eq!(available.next(), None);
    tx.send(13).unwrap();
    assert_eq!(available.next(), Some(13));
}

fn once_box<T: 'static>(item: T) -> Box<dyn Iterator<Item = T>> {
    Box::new(std::iter::once(item))
}

fn result_box() -> Box<dyn Iterator<Item = Result<u32, u8>>> {
    once_box(Ok(3))
}

fn boundary<R: RangeBounds<str>>(range: R) -> bool {
    matches!(range.start_bound(), Bound::Included("abc")) && matches!(range.end_bound(), Bound::Unbounded)
}

fn pieces() {
    assert!(boundary((Bound::Included("abc"), Bound::Unbounded)));
    let bytes: &[u8] = b"ab";
    assert_eq!(bytes.repeat(2).as_slice(), b"abab");
    assert!(bytes.repeat(0).is_empty());
    assert_eq!(result_box().next(), Some(Ok(3)));
    let mut limited = [1u32, 2, 4, 1].into_iter().take_while(|&x| x < 3);
    assert_eq!(limited.next(), Some(1));
    assert_eq!(limited.next(), Some(2));
    assert_eq!(limited.next(), None);
    assert_eq!(limited.next(), None);
    let bytes = b"abcd";
    assert_eq!(bytes.first_chunk::<2>().unwrap(), b"ab");
    assert_eq!(bytes.last_chunk::<2>().unwrap(), b"cd");
    let (prefix, rest) = bytes.split_first_chunk::<1>().unwrap();
    assert_eq!(prefix, b"a");
    assert_eq!(rest, b"bcd");
    let (head, tail) = bytes.split_last_chunk::<2>().unwrap();
    assert_eq!(head, b"ab");
    assert_eq!(tail, b"cd");
    assert!(bytes.split_last_chunk::<5>().is_none());
    let mut copy = *bytes;
    let (head, tail) = copy.split_last_chunk_mut::<1>().unwrap();
    head[0] = b'x';
    tail[0] = b'y';
    assert_eq!(&copy, b"xbcy");
    let mut pieces = "a🦀b,c,".rsplit([',', '🦀']);
    assert_eq!(pieces.next(), Some(""));
    assert_eq!(pieces.next(), Some("c"));
    assert_eq!(pieces.next(), Some("b"));
    assert_eq!(pieces.next(), Some("a"));
    assert_eq!(pieces.next(), None);
    let mut parts = b"a//bc/".split(|&b| b == b'/').filter(|s| !s.is_empty()).rev();
    assert_eq!(parts.next().unwrap(), b"bc");
    assert_eq!(parts.next().unwrap(), b"a");
    assert!(parts.next().is_none());
    let boxed: Box<[u32]> = vec![1, 3, 5].into_boxed_slice();
    let mut owned = boxed.into_iter();
    assert_eq!(owned.next(), Some(1));
    assert_eq!(owned.next(), Some(3));
}

fn system() {
    let mut duration = Duration::from_millis(850);
    duration += Duration::from_millis(450);
    assert_eq!(duration.as_millis(), 1300);
    assert!(1.0f64.atan2(0.0) > 1.5);
    assert!(100.0f64.log10() == 2.0);
    let error = "x".parse::<u32>().unwrap_err();
    let duplicate = error.clone();
    assert_eq!(std::mem::size_of_val(&duplicate), std::mem::size_of_val(&error));
    let error = io::Error::from(io::ErrorKind::NotFound);
    assert_eq!(error.kind(), io::ErrorKind::NotFound);
    let mut path = PathBuf::from("/");
    for part in Path::new("tmp").components() {
        path.push(part);
    }
    assert_eq!(path.to_str(), Some("/tmp"));
    assert!(path.as_path().metadata().unwrap().is_dir());
    let mut reader = BufReader::new(&b"a\nb"[..]);
    let mut line = Vec::new();
    assert_eq!(reader.read_until(b'\n', &mut line).unwrap(), 2);
    assert_eq!(line.as_slice(), b"a\n");
}

fn block_on<F: Future>(fut: F) -> F::Output {
    let mut cx = Context::from_waker(Waker::noop());
    let mut pinned = Box::pin(fut);
    loop {
        if let Poll::Ready(v) = Pin::as_mut(&mut pinned).poll(&mut cx) {
            return v;
        }
    }
}

async fn twice(n: u32) -> u32 {
    let read = async || {
        let v = std::future::ready(n).await;
        v
    };
    let first = read().await;
    let second = read().await;
    first + second
}

fn main() {
    front();
    pieces();
    collections();
    system();
    assert_eq!(block_on(twice(9)), 18);
    println!("w2-nanocloud-ok");
}
