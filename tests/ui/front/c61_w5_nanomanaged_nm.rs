// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c61_w5_nanomanaged_nm"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: cp "%s" "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/c61_w5_nanomanaged_nm" | %FileCheck "%s"
// CHECK: captures-ok
// RUN: printf 'use std::ops::ControlFlow;\nfn bad(x: ControlFlow<u16, u8>) -> ControlFlow<u32, u8> { ControlFlow::Continue(x?) }\nfn main() { let _ = bad(ControlFlow::Break(1)); }\n' > "%t.dir/src/main.rs"
// RUN: not env PATH=/usr/bin:/bin %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2 2>&1 | %FileCheck "%s" --check-prefix=BAD
// BAD: incompatible ControlFlow residual

use std::ops::ControlFlow;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Waker};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Token(usize);

impl Drop for Token {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct Settings {
    cwd: Option<String>,
    path: Result<Token, Token>,
    other: String,
}

fn check(settings: Settings, expected: usize) {
    let mut work = Box::pin(async move {
        let mut count = 0;
        if let Some(cwd) = settings.cwd {
            count += cwd.len();
        }
        if let Ok(path) = settings.path
            && path.0 != 0
        {
            count += path.0;
        }
        count
    });
    let other = settings.other;
    let mut cx = Context::from_waker(Waker::noop());
    match work.as_mut().poll(&mut cx) {
        Poll::Ready(n) => assert_eq!(n, expected),
        Poll::Pending => panic!(),
    }
    assert_eq!(other, "untouched");
}

fn walk(value: ControlFlow<String, usize>) -> ControlFlow<String, u8> {
    let len = value?;
    ControlFlow::Continue((len + 1) as u8)
}

fn visit(steps: usize) -> ControlFlow<()> {
    for i in 0..steps {
        let step = if i == 2 {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        };
        step?;
    }
    ControlFlow::Continue(())
}

fn check_flow() {
    assert!(visit(3).is_break());
    assert!(visit(2).is_continue());
    let stopped = walk(ControlFlow::Break(String::from("stop")));
    assert!(!stopped.is_continue());
    match stopped {
        ControlFlow::Break(text) => assert_eq!(text, "stop"),
        _ => panic!(),
    }
    let completed = walk(ControlFlow::Continue(4));
    assert!(!completed.is_break());
    match completed {
        ControlFlow::Continue(n) => assert_eq!(n, 5),
        _ => panic!(),
    }
}

struct Family(String);
impl std::str::FromStr for Family {
    type Err = std::convert::Infallible;
    fn from_str(value: &str) -> Result<Self, Self::Err> {
        Ok(Self(value.to_owned()))
    }
}
fn parse(text: &str) -> Result<Family, String> {
    let family: Family = text.parse().map_err(|error| format!("invalid: {error}"))?;
    Ok(family)
}

fn check_callbacks() {
    assert_eq!(parse("family").unwrap().0, "family");
    let convert: fn(std::convert::Infallible) -> String = |error| format!("{error:?}");
    let ok = Ok::<u8, std::convert::Infallible>(4);
    assert_eq!(ok.map_err(convert).unwrap(), 4);
    let err = Err::<u8, String>(String::from("failure"));
    assert_eq!(err.map_err(|e| format!("seen: {e}")).unwrap_err(), "seen: failure");
}

fn check_ordering() {
    use std::cmp::Ordering;
    use std::collections::{BTreeMap, BTreeSet};

    let mut a = BTreeMap::new();
    let mut b = BTreeMap::new();
    assert_eq!(a.cmp(&b), Ordering::Equal);
    a.insert(String::from("b"), String::from("0"));
    assert_eq!(a.cmp(&b), Ordering::Greater);
    b.insert(String::from("a"), String::from("9"));
    b.insert(String::from("b"), String::from("0"));
    assert_eq!(a.cmp(&b), Ordering::Greater);
    a.insert(String::from("a"), String::from("8"));
    assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
    assert!(a != b);
    a.insert(String::from("a"), String::from("9"));
    assert!(a == b);
    assert_eq!(a.cmp(&b), Ordering::Equal);
    b.insert(String::from("c"), String::from("4"));
    assert_eq!(a.cmp(&b), Ordering::Less);
    let mut x = BTreeSet::new();
    let mut y = BTreeSet::new();
    for i in 0..40 {
        x.insert(i);
        y.insert(39 - i);
    }
    assert_eq!(x.partial_cmp(&y), Some(Ordering::Equal));
    x.insert(42);
    y.insert(41);
    assert_eq!(x.cmp(&y), Ordering::Greater);
}

mod keys {
    pub const PRESENT: &str = "present";
    pub const ABSENT: &str = "absent";
}
mod serde_json {
    pub type Map = std::collections::BTreeMap<String, Value>;
    pub enum Value {
        Bool(bool),
        Object(Map),
    }
}
fn check_qualified_keys() {
    let object = serde_json::json!({ crate::keys::PRESENT: true, keys::ABSENT: false });
    if let serde_json::Value::Object(map) = object {
        assert!(matches!(map.get("present"), Some(serde_json::Value::Bool(true))));
        assert!(matches!(map.get("absent"), Some(serde_json::Value::Bool(false))));
    } else {
        panic!();
    }
}

struct Record(String);

impl Record {
    fn name(&self) -> &str {
        &self.0
    }
    fn read<R>(&self, read: impl FnOnce(&Record) -> R) -> R {
        read(self)
    }
}

fn check_callback_block() {
    let value = Record(String::from("name"));
    let found = value.read({
        let key = String::from("name");
        move |record| record.name() == key
    });
    assert!(found);
}

struct Choice(usize);

impl Choice {
    fn double(n: usize) -> Self {
        Self(2 * n)
    }
    fn single(n: usize) -> Self {
        Self(n)
    }
}
fn choose(double: bool) -> Option<Choice> {
    Some(3).map(if double { Choice::double } else { Choice::single })
}
fn check_function_items() {
    assert_eq!(choose(true).unwrap().0, 6);
    assert_eq!(choose(false).unwrap().0, 3);
}

fn main() {
    check_function_items();
    check_callback_block();
    check_qualified_keys();
    check_ordering();
    check_flow();
    check_callbacks();
    check(
        Settings {
            cwd: Some(String::from("home")),
            path: Ok(Token(3)),
            other: String::from("untouched"),
        },
        7,
    );
    check(
        Settings {
            cwd: None,
            path: Err(Token(8)),
            other: String::from("untouched"),
        },
        0,
    );
    check(
        Settings {
            cwd: None,
            path: Ok(Token(0)),
            other: String::from("untouched"),
        },
        0,
    );
    assert_eq!(DROPS.load(Ordering::SeqCst), 3);
    println!("captures-ok");
}
