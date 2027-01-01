// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c62_w6_backend_claude"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_HOME="%t.dir/home" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c62_w6_backend_claude" | %FileCheck "%s"
// CHECK: adapters-ok

use std::borrow::{Borrow, Cow};
use std::collections::VecDeque;
use std::fmt;
use std::sync::Arc;

#[derive(Clone)]
struct Label(String);

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "<{}>", self.0)
    }
}

fn render(label: Cow<'_, Label>) -> String {
    label.to_string()
}

const fn local() -> usize {
    struct Count {
        value: usize,
    }
    let count = Count { value: 19 };
    count.value
}

const COUNT: usize = local();

fn borrowed<P: Borrow<Label>>(value: &P) -> &str {
    value.borrow().0.as_str()
}

struct Tail(Vec<usize>);
impl IntoIterator for Tail {
    type Item = usize;
    type IntoIter = std::vec::IntoIter<usize>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

struct Range(usize, usize);

impl Iterator for Range {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == self.1 {
            return None;
        }
        self.0 += 1;
        Some(self.0 - 1)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.1 - self.0;
        (left, Some(left))
    }
}
impl DoubleEndedIterator for Range {
    fn next_back(&mut self) -> Option<usize> {
        if self.0 == self.1 {
            return None;
        }
        self.1 -= 1;
        Some(self.1)
    }
}
impl ExactSizeIterator for Range {}

trait AsItem<T> {
    fn empty(self) -> bool;
}
impl<T> AsItem<T> for &Option<Arc<T>> {
    fn empty(self) -> bool {
        self.is_none()
    }
}
fn empty<T, A: AsItem<T>>(item: A, _: Arc<T>) -> bool {
    item.empty()
}

struct Event<T>(T);
fn decide<P: Borrow<Event<Label>>>(f: impl FnOnce() -> Option<P>) -> bool {
    f().is_none()
}

fn join(parts: &[&str]) -> Option<String> {
    parts.iter().map(|p| if p.is_empty() { None } else { Some(*p) }).collect()
}

const HOST: &str = std::env::consts::OS;
type Handler = Arc<dyn Fn(usize, usize) -> usize>;
fn fallback() -> Option<String> {
    Some(String::from("fallback"))
}
fn choose(value: Option<String>) -> Option<String> {
    value.or_else(fallback)
}
fn total(items: &[u64]) -> Result<u64, String> {
    items
        .iter()
        .map(|n| {
            if *n == 0 {
                return Err(String::from("zero"));
            }
            assert!(*n < 100);
            Ok(*n)
        })
        .sum::<Result<u64, _>>()
}
fn adapters() {
    assert!(total(&[]).unwrap() == 0);
    assert!(total(&[7, 8]).unwrap() == 15);
    assert!(total(&[3, 0, 500]).unwrap_err() == "zero");
    assert!(choose(None).unwrap() == "fallback");
    assert!(choose(Some(String::from("text"))).unwrap() == "text");

    assert!(HOST == std::env::consts::OS);
    let handler = Arc::new(move |a, b| a + b) as Handler;
    assert!(handler(4, 5) == 9);
    let labels = vec![String::from("a"), String::from("b")];
    assert!(labels.starts_with(&[String::from("a")]));
    assert!(!labels.starts_with(&[String::from("b")]));
    let mut source = vec![1u8, 2];
    let mut target: Vec<u32> = vec![4];
    let input = source.drain(..).map(|n| n.into());
    drop(target.splice(0..0, input));
    assert!(target == vec![1, 2, 4]);
    let mut split = "aβbβc".splitn(2, |ch: char| ch == 'β');
    assert!(split.next().unwrap() == "a");
    assert!(split.next().unwrap() == "bβc");
    assert!(split.next().is_none());
    assert!("hi".splitn(0, |_: char| true).next().is_none());
    let mut peek = "ab".chars().peekable();
    assert!(peek.next_if_eq(&'b').is_none());
    assert!(peek.next_if_eq(&'a') == Some('a'));
    assert!(peek.next() == Some('b'));
    assert!(join(&["good", "day"]).unwrap() == "goodday");
    assert!(join(&["hello", "", "bye"]).is_none());
    let values = [10usize, 20, 30];
    let x = 20usize;
    let test = |v: &usize| *v == x;
    assert!(values.iter().any(&test));
    let mut custom = values.iter().cloned().chain(Tail(vec![40]));
    assert!(custom.next() == Some(10));
    assert!(custom.next() == Some(20));
    assert!(custom.next() == Some(30));
    assert!(custom.next() == Some(40));
    let mut chain = values.iter().chain(values.iter());
    assert!(chain.clone().count() == 6);
    assert!(chain.next() == Some(&10));
    let mut zipped = Range(1, 5).skip(2).rev().zip(values.iter().rev());
    let (index, val) = zipped.next().unwrap();
    assert!(index == 4 && *val == 30);
    assert!(zipped.next().unwrap().0 == 3);
    assert!(zipped.next().is_none());
    assert!(Range(3, 8).rposition(|i| i == 6) == Some(3));
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash, Hasher};
    let h = BuildHasherDefault::<DefaultHasher>::default();
    let mut plain = DefaultHasher::new();
    "key".hash(&mut plain);
    assert!(h.hash_one("key") == plain.finish());
    assert!(h.hash_one("key") != h.hash_one("other"));
}

fn main() {
    adapters();
    assert!(empty(&None, Arc::new(2u32)));
    assert!(decide(|| None::<Event<_>>));
    assert!(COUNT == 19);
    let label = Label(String::from("hello"));
    assert!(render(Cow::Borrowed(&label)) == "<hello>");
    assert!(render(Cow::Owned(label.clone())) == "<hello>");
    let shared = Arc::new(label);
    assert!(borrowed(&shared) == "hello");
    assert!(Arc::strong_count(&shared) == 1);
    let source = VecDeque::from(vec![String::from("a"), String::from("bb"), String::from("c")]);
    let (mut short, mut long) = source.into_iter().partition::<VecDeque<String>, _>(|s| s.len() == 1);
    short.shrink_to_fit();
    assert!(short.get(1).unwrap() == "c");
    assert!(short.get(2).is_none());
    assert!(short.pop_front().unwrap() == "a");
    assert!(short.pop_front().unwrap() == "c");
    assert!(short.is_empty());
    assert!(long.pop_back().unwrap() == "bb");
    assert!(long.is_empty());
    println!("adapters-ok");
}
