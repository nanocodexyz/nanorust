// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c57_s1_niche_stdlib"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'set -eu; cd "$2"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_STORE="$2/store" "$1" build -j 1' _ "%nanorust" "%t.dir"
// RUN: "%t.dir/target/debug/c57_s1_niche_stdlib" | %FileCheck "%s"
// CHECK: c57-s1-niche-stdlib-ok

use std::cell::{Cell, RefCell, UnsafeCell};
use std::fmt;
use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::mem::size_of;
use std::num::{NonZeroI32, NonZeroU32, NonZeroU8};
use std::ops::Not;
use std::os::fd::OwnedFd;
use std::process::{Child, Command, Stdio};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicUsize, Ordering};

struct NestedBool {
    a: u64,
    b: bool,
}

struct NestedNz {
    x: u32,
    y: NonZeroU32,
}

struct ThreeFields {
    a: u64,
    b: u64,
    c: bool,
}

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct DropNiche {
    tag: bool,
    id: u64,
}

impl Drop for DropNiche {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct SliceReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Read for SliceReader<'a> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let rem = &self.data[self.pos..];
        let n = core::cmp::min(rem.len(), buf.len());
        buf[..n].copy_from_slice(&rem[..n]);
        self.pos += n;
        Ok(n)
    }
}

struct BufSink {
    out: Vec<u8>,
}

impl Write for BufSink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.out.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Default, PartialEq, Eq, Debug)]
struct Plan {
    steps: u32,
}

impl fmt::Display for Plan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "plan:{}", self.steps)
    }
}

fn is_even(v: i32) -> bool {
    v % 2 == 0
}

fn test_niches() {
    assert_eq!(size_of::<Option<&u32>>(), 8);
    assert_eq!(size_of::<Option<&str>>(), 16);
    assert_eq!(size_of::<Option<NonNull<u32>>>(), 8);
    assert_eq!(size_of::<Option<NonZeroU8>>(), 1);
    assert_eq!(size_of::<Option<NonZeroU32>>(), 4);
    assert_eq!(size_of::<Option<NonZeroI32>>(), 4);
    assert_eq!(size_of::<Option<bool>>(), 1);
    assert_eq!(size_of::<Option<char>>(), 4);
    assert_eq!(size_of::<Option<Box<u64>>>(), 8);
    assert_eq!(size_of::<Option<OwnedFd>>(), 4);
    assert_eq!(size_of::<Option<Option<OwnedFd>>>(), 8);
    assert_eq!(size_of::<Option<Option<bool>>>(), 1);
    assert_eq!(size_of::<Option<UnsafeCell<bool>>>(), 2);
    assert_eq!(size_of::<Child>(), 28);
    assert_eq!(size_of::<Option<NestedBool>>(), 16);
    assert_eq!(size_of::<Option<NestedNz>>(), 8);
    assert_eq!(size_of::<Option<ThreeFields>>(), 24);
    assert_eq!(size_of::<Result<NonZeroU32, ()>>(), 4);
    assert_eq!(size_of::<Result<(), NonZeroU32>>(), 4);
    assert_eq!(size_of::<Result<bool, ()>>(), 1);

    let nb_some = Some(NestedBool { a: 42, b: true });
    let nb_none: Option<NestedBool> = None;
    match nb_some {
        Some(v) => {
            assert_eq!(v.a, 42);
            assert!(v.b);
        }
        None => panic!("expected Some"),
    }
    assert!(nb_none.is_none());

    let tf_some = Some(ThreeFields { a: 7, b: 9, c: false });
    let tf_none: Option<ThreeFields> = None;
    match tf_some {
        Some(v) => {
            assert_eq!(v.a, 7);
            assert_eq!(v.b, 9);
            assert!(!v.c);
        }
        None => panic!("expected Some"),
    }
    assert!(tf_none.is_none());

    let nz = NonZeroU32::new(123).unwrap();
    let r_ok: Result<NonZeroU32, ()> = Ok(nz);
    let r_err: Result<NonZeroU32, ()> = Err(());
    assert_eq!(r_ok.unwrap().get(), 123);
    assert!(r_err.is_err());

    DROPS.store(0, Ordering::SeqCst);
    {
        let a: Option<DropNiche> = Some(DropNiche { tag: true, id: 1 });
        let b: Option<DropNiche> = None;
        assert!(a.is_some());
        assert!(b.is_none());
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 1);

    let mut child = Command::new("/bin/cat")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    stdin.write_all(b"pipe-ok").unwrap();
    drop(stdin);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert_eq!(output.stdout.as_slice(), b"pipe-ok");
}

fn test_stdlib_methods() {
    assert!(Some(4).is_some_and(|x| x > 2));
    assert!(!Some(1).is_some_and(|x| x > 2));
    assert!(!None::<i32>.is_some_and(|x| x > 2));
    assert!(Some(6).is_some_and(is_even));

    let mut opt = Some(10i32);
    assert_eq!(opt.take_if(|x| { *x += 1; *x > 20 }), None);
    assert_eq!(opt, Some(11));
    assert_eq!(opt.take_if(|x| *x == 11), Some(11));
    assert_eq!(opt, None);
    assert_eq!(opt.take_if(|_| true), None);

    let mut r1 = SliceReader { data: b"abcdef", pos: 0 };
    let mut exact = [0u8; 4];
    r1.read_exact(&mut exact).unwrap();
    assert_eq!(&exact, b"abcd");
    let mut rest = Vec::new();
    let n = r1.read_to_end(&mut rest).unwrap();
    assert_eq!(n, 2);
    assert_eq!(&rest, b"ef");

    let mut r2 = SliceReader { data: b"hello world", pos: 0 };
    let dyn_r: &mut dyn Read = &mut r2;
    let mut s = String::new();
    dyn_r.read_to_string(&mut s).unwrap();
    assert_eq!(s, "hello world");

    let mut sink = BufSink { out: Vec::new() };
    {
        let dyn_w: &mut dyn Write = &mut sink;
        dyn_w.write_all(b"num=").unwrap();
        write!(dyn_w, "{}", 99u32).unwrap();
    }
    assert_eq!(sink.out.as_slice(), b"num=99");

    let c_int = Cell::new(77u32);
    assert_eq!(c_int.take(), 77);
    assert_eq!(c_int.get(), 0);

    let c_vec = Cell::new(vec![1i32, 2, 3]);
    assert_eq!(c_vec.take(), vec![1, 2, 3]);
    assert!(c_vec.take().is_empty());

    let c_plan = Cell::new(Plan { steps: 5 });
    assert_eq!(c_plan.take(), Plan { steps: 5 });
    assert_eq!(c_plan.take(), Plan { steps: 0 });

    let rc_plan = RefCell::new(Plan { steps: 9 });
    assert_eq!(rc_plan.take(), Plan { steps: 9 });
    assert_eq!(rc_plan.take(), Plan { steps: 0 });

    let boxed = Box::new(Plan { steps: 42 });
    assert_eq!(format!("{boxed}"), "plan:42");

    assert_eq!(core::cmp::min(10i32, 20), 10);
    assert_eq!(core::cmp::max(10i32, 20), 20);
    assert_eq!(core::cmp::min(100u128, 50u128), 50u128);
    assert_eq!(core::cmp::max(100u128, 50u128), 100u128);
    assert_eq!(core::cmp::min(String::from("aa"), String::from("bb")), "aa");
    assert_eq!(core::cmp::max(String::from("aa"), String::from("bb")), "bb");

    let b = true;
    assert!(!<&bool as Not>::not(&b));
    let u = 0u8;
    assert_eq!(<&u8 as Not>::not(&u), 0xffu8);

    let dq_ok: Option<VecDeque<u8>> = "1,2,3".split(',').map(|p| p.parse::<u8>().ok()).collect();
    let dq = dq_ok.unwrap();
    assert_eq!(dq.len(), 3);
    let dq_none: Option<VecDeque<u8>> = "1,x,3".split(',').map(|p| p.parse::<u8>().ok()).collect();
    assert!(dq_none.is_none());
}

fn main() {
    test_niches();
    test_stdlib_methods();
    println!("c57-s1-niche-stdlib-ok");
}
