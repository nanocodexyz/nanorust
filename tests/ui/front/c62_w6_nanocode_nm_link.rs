// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/dep/src"
// RUN: printf '[package]\nname="c62_w6_nanocode_nm_link"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nsource_alias={package="inner_source",path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inner_source"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dep/Cargo.toml"
// RUN: printf 'pub fn wrap<T>(_: T, n: u32) -> u32 { fn factorial(n: u32) -> u32 { if n == 0 { 1 } else { n * factorial(n - 1) } } factorial(n) }\n' > "%t.dir/dep/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: env PATH=/usr/bin:/bin timeout 10 "%t.dir/out/debug/c62_w6_nanocode_nm_link" | %FileCheck "%s"
// CHECK: inspected=2 port=4321

use std::collections::VecDeque;
use std::io::Write;
use std::net::SocketAddr;
use std::process::{Command, Stdio};

fn inspect_rows(rows: impl Iterator<Item = (usize, usize)>) -> usize {
    let mut seen = 0;
    let mut updates = rows.inspect(|row| seen += row.1).peekable();
    assert_eq!(updates.peek().unwrap().0, 4);
    assert_eq!(updates.peek().unwrap().0, 4);
    assert_eq!(updates.next().unwrap().0, 4);
    assert_eq!(updates.next().unwrap().0, 5);
    assert!(updates.peek().is_none());
    assert!(updates.next().is_none());
    seen
}

fn main() {
    assert_eq!(source_alias::wrap(true, 4), 24);
    assert!(duplicate::<Table>(String::from("record")) == "record");
    let mut jobs = vec![Job::Edit {
        scope: String::from("own"),
        id: 1,
        edit: String::from("new"),
    }];
    assert!(answer_edit(&mut jobs, Ok(String::new())) == "own");
    jobs.push(Job::Idle);
    let missing = std::panic::AssertUnwindSafe(|| answer_edit(&mut jobs, Err(String::from("unused"))));
    assert!(std::panic::catch_unwind(missing).is_err());
    resume_message();
    let seen = inspect_rows([(4, 1), (5, 1)].into_iter());
    let mut total = 0;
    let mut rev = (2..5).inspect(|n| total += *n);
    assert_eq!(rev.next_back(), Some(4));
    assert_eq!(rev.next(), Some(2));
    assert_eq!(total, 6);

    let mut rows = VecDeque::with_capacity(ROWS);
    assert!(rows.get(0).is_none());
    for n in 0..3 {
        rows.push_back(vec![n]);
    }
    rows.pop_front();
    rows.push_back(vec![11]);
    rows.get_mut(2).unwrap()[0] += 1;
    assert_eq!(rows.get(2).unwrap()[0], 12);
    assert_eq!(rows.get(0).unwrap()[0], 1);
    assert!(rows.get(3).is_none());
    assert!(rows.get_mut(usize::MAX).is_none());

    let mut prefix = rows.range(..2);
    assert_eq!(prefix.next().unwrap()[0], 1);
    assert_eq!(prefix.next_back().unwrap()[0], 2);
    assert!(prefix.next().is_none());
    for item in rows.range_mut(1..=2) {
        item[0] += 1;
    }
    assert_eq!(rows.range(2..).next().unwrap()[0], 13);
    rows.extend(vec![vec![21], vec![34]]);
    let mut drain = rows.drain(1..4);
    assert_eq!(drain.next_back().unwrap()[0], 21);
    assert_eq!(drain.next().unwrap()[0], 3);
    drop(drain);
    assert_eq!(rows.len(), 2);
    assert_eq!(rows.front().unwrap()[0], 1);
    assert_eq!(rows.back().unwrap()[0], 34);
    assert_eq!(rows.drain(..).next_back().unwrap()[0], 34);
    assert!(rows.is_empty());

    let addr = SocketAddr::from(([127, 0, 0, 1], 4321));
    assert!(addr.ip().is_loopback());
    let mut child = Command::new("/bin/cat")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input.write_all(b"pipe").unwrap();
    input.flush().unwrap();
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.stdout.len(), 4);
    println!("inspected={} port={}", seen, addr.port());
}

enum Msg {
    Done(String, usize, u32),
}

fn resume_message() {
    use std::future::{Future, poll_fn};
    use std::task::{Context, Poll, Waker};

    let label = String::from("row");
    let mut ready = false;
    let mut task = Box::pin(async move {
        Msg::Done(
            label.clone(),
            label.len(),
            poll_fn(|_| {
                if ready {
                    Poll::Ready(7)
                } else {
                    ready = true;
                    Poll::Pending
                }
            })
            .await,
        )
    });
    let mut cx = Context::from_waker(Waker::noop());
    assert!(task.as_mut().poll(&mut cx).is_pending());
    match task.as_mut().poll(&mut cx) {
        Poll::Ready(Msg::Done(name, len, answer)) => {
            assert!(name == "row");
            assert_eq!(len, 3);
            assert_eq!(answer, 7);
        }
        Poll::Pending => panic!("not resumed"),
    }
}

enum Job {
    Idle,
    Edit { scope: String, id: u64, edit: String },
    Send { scope: String, input: String },
}

fn answer_edit(jobs: &mut Vec<Job>, result: Result<String, String>) -> String {
    let Some(Job::Edit { scope, id, .. }) = jobs.pop() else {
        panic!("expected an edit");
    };
    assert_eq!(id, 1);
    assert!(result.is_ok());
    scope
}

const fn capacity() -> usize {
    struct Limit {
        count: usize,
    }
    let rows = Limit { count: 3 };
    rows.count
}

const ROWS: usize = capacity();

trait Source {
    type Row;
}

trait Policy: Source<Row: Clone + Send + Sized + 'static> {}

impl<S: Source<Row: Clone + Send + Sized + 'static>> Policy for S {}

struct Table;

impl Source for Table {
    type Row = String;
}

fn duplicate<S: Policy>(row: S::Row) -> S::Row {
    row.clone()
}
