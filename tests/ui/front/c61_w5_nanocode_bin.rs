// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c61_w5_nanocode_bin"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: timeout 15 "%t.dir/out/debug/c61_w5_nanocode_bin" | %FileCheck "%s"
// CHECK: nested-moves-ok

use std::future::Future;
use std::path::Path;
use std::task::{Context, Poll, Waker};
use std::time::Duration;

struct Summary {
    title: String,
    preview: Option<String>,
}

struct Entry {
    summary: Summary,
    other: String,
}

fn entry() -> Entry {
    Entry {
        summary: Summary {
            title: String::from("title"),
            preview: Some(String::from("preview")),
        },
        other: String::from("other"),
    }
}

fn finish<F: Future>(f: F) -> F::Output {
    let mut future = Box::pin(f);
    let mut cx = Context::from_waker(Waker::noop());
    match future.as_mut().poll(&mut cx) {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("not ready"),
    }
}

enum Event {
    Ready { summary: Summary },
    Busy { summary: Summary },
}

fn extract(event: Event) -> Option<String> {
    match event {
        Event::Ready { summary } | Event::Busy { summary } => summary.preview,
    }
}

fn captures() {
    let record = (String::from("outside"), entry());
    let read = move || record.1.summary.preview;
    assert!(read().unwrap() == "preview");
    assert!(record.0 == "outside");
    let previous = entry();
    let future = async move {
        let value = std::future::ready(None::<String>).await;
        let text = value.or(previous.summary.preview);
        assert!(previous.summary.title == "title");
        text
    };
    assert!(previous.other == "other");
    assert!(finish(future).unwrap() == "preview");
    let previous = entry();
    let take = move || previous.summary.preview;
    assert!(take().unwrap() == "preview");
    assert!(previous.other == "other");
}

const BASE: Duration = Duration::from_millis(1750);
const TWICE: Duration = BASE.saturating_mul(2);

use std::collections::BTreeMap;
use std::ops::Index;
trait End {
    type Error;
    fn end(self) -> Result<u32, Self::Error>;
}
struct Finish;
impl End for Finish {
    type Error = String;
    fn end(self) -> Result<u32, String> {
        Ok(9)
    }
}
struct Visit<M: End> {
    map: M,
    state: Result<(), M::Error>,
}
fn visit<M: End>(map: M, state: Result<(), M::Error>) -> Result<u32, M::Error> {
    let visitor = Visit { map, state };
    visitor.state?;
    visitor.map.end()
}
fn lookup(m: &BTreeMap<String, String>, s: &str) -> usize {
    m.index(s).len()
}

fn object(i: u32) -> u32 {
    i + 1
}
macro_rules! indirect {
    ($expr:expr) => {
        $expr
    };
}
macro_rules! field {
  (@a $name:ident $item:expr) => { $name.push($item); };
  ($($item:tt)*) => {{
     let mut object = Vec::new();
     field!(@a object std::vec![indirect!($($item)*)]);
     object
  }};
}
fn axis() -> u32 {
    let v = field!(object(11));
    v[0][0]
}

fn unpack(text: std::borrow::Cow<'_, str>) -> String {
    match text {
        std::borrow::Cow::Borrowed(value) => value.to_owned(),
        std::borrow::Cow::Owned(value) => value,
    }
}

fn main() {
    assert!(unpack(std::borrow::Cow::Owned(String::from("owned"))) == "owned");
    assert!(unpack(std::borrow::Cow::Borrowed("borrowed")) == "borrowed");
    assert!(axis() == 12);
    let mut out = String::new();
    let byte = 11u8;
    std::fmt::write(&mut out, format_args!("%{byte:02X}")).unwrap();
    assert!(out == "%0B");
    let map = BTreeMap::from([(String::from("key"), String::from("value"))]);
    assert!(lookup(&map, "key") == 5);
    assert!(visit(Finish, Ok(())).unwrap() == 9);
    assert!(visit(Finish, Err(String::from("oops"))).unwrap_err() == "oops");

    captures();
    assert!(extract(Event::Ready { summary: entry().summary }).unwrap() == "preview");
    assert!(extract(Event::Busy { summary: entry().summary }).unwrap() == "preview");
    assert!(TWICE.as_secs() == 3 && TWICE.subsec_nanos() == 500_000_000);
    let file = Path::new("run.log");
    assert!(file.with_added_extension(String::from("old")) == Path::new("run.log.old"));
    assert!(file.with_added_extension("") == file);
    assert!(Path::new("/").with_added_extension("gz") == Path::new("/"));
    let units = [0x41u16, 0xd83d, 0xde80, 0xd800, 0x20ac, 0xdc00, 0xd800];
    assert!(String::from_utf16_lossy(&units) == "A🚀�€��");
    assert!(String::from_utf16_lossy(&[]).is_empty());
    println!("nested-moves-ok");
}
