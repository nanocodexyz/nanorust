// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w13_stdlib_sync_fmt"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w13_stdlib_sync_fmt" | FileCheck "%s"
// CHECK: Helper { thread: JoinHandle { .. } }
// CHECK: join_handle_ok
// CHECK: nth_ok
// CHECK: cow_ok

use std::borrow::Cow;
use std::fmt;
use std::os::unix::thread::JoinHandleExt;
use std::thread::JoinHandle;

#[derive(Debug)]
struct Helper {
    thread: JoinHandle<()>,
}

#[derive(Clone, Debug)]
struct Number(i64);

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "N{}", self.0)
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Ptr {
    a: String,
    n: u32,
}

fn show(c: Cow<'_, Number>) -> String {
    format!("{}", c)
}

fn test_join_handle() {
    let h = Helper { thread: std::thread::spawn(|| {}) };
    let id = h.thread.as_pthread_t();
    assert!(id != 0);
    println!("{:?}", h);
    h.thread.join().unwrap();
    println!("join_handle_ok");
}

fn test_nth() {
    let v: Vec<&str> = "a:b:c".splitn(2, ":").collect();
    assert!(v == vec!["a", "b:c"]);
    let mut it = "a::b::c".splitn(2, "::");
    assert!(it.next() == Some("a"));
    assert!(it.next() == Some("b::c"));
    assert!(it.next().is_none());
    assert!("release: 1.2.3".splitn(2, ":").nth(1).map(|s| s.trim().to_string()).as_deref() == Some("1.2.3"));
    let one: Vec<&str> = "x--y--z".splitn(1, "--").collect();
    assert!(one == vec!["x--y--z"]);
    let zero: Vec<&str> = "x--y".splitn(0, "--").collect();
    assert!(zero.is_empty());
    let many: Vec<&str> = "x--y--z".splitn(10, "--").collect();
    assert!(many == vec!["x", "y", "z"]);
    let s = String::from("k=v=w");
    let eq = String::from("=");
    let kv: Vec<&str> = s.splitn(2, &eq).collect();
    assert!(kv == vec!["k", "v=w"]);
    let arr = [10u32, 20, 30, 40];
    assert!(arr.iter().nth(2) == Some(&30));
    assert!(arr.iter().nth(4).is_none());
    let mut ai = arr.iter();
    assert!(ai.nth(1) == Some(&20));
    assert!(ai.nth(1) == Some(&40));
    assert!(ai.nth(0).is_none());
    assert!("héllo".chars().nth(1) == Some('é'));
    assert!((5..50).nth(3) == Some(8));
    assert!(arr.iter().filter(|x| **x > 15).nth(1) == Some(&30));
    assert!(arr.iter().map(|x| x * 2).nth(3) == Some(80));
    assert!("a-b-c".split('-').nth(2) == Some("c"));
    println!("nth_ok");
}

fn test_cow() {
    let n = Number(7);
    assert!(show(Cow::Borrowed(&n)) == "N7");
    assert!(show(Cow::Owned(Number(9))) == "N9");
    let p = Ptr { a: String::from("x"), n: 3 };
    let q = (&p).to_owned();
    assert!(q == p);
    let ps = vec![p.clone(), p.clone()];
    let qs: Vec<Ptr> = ps.iter().map(|x| x.to_owned()).collect();
    assert!(qs.len() == 2 && qs[0] == p);
    let s = String::from("hello");
    let c: Cow<'_, str> = (&s).into();
    assert!(&*c == "hello");
    assert!(matches!(c, Cow::Borrowed(_)));
    let bytes: Cow<'_, [u8]> = Cow::Borrowed(&[1u8, 2, 3]);
    let v: Vec<u8> = bytes.into();
    assert!(v == vec![1, 2, 3]);
    let ob: Cow<'_, [u8]> = Cow::Owned(vec![4u8, 5]);
    let v2: Vec<u8> = ob.into();
    assert!(v2 == vec![4, 5]);
    println!("cow_ok");
}

fn main() {
    test_join_handle();
    test_nth();
    test_cow();
}
