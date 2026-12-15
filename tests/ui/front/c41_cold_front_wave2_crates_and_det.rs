// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c41"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c41_cf_w2_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc41_cf_w2_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc41_cf_w2_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc41_cf_w2_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4"; cmp "$r1" "$r2"; cmp "$r1" "$r4"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c41_cf_w2_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c41_cf_w2_bin" | FileCheck "%s"
// CHECK: c41-cold-front-wave2-ok

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::HashMap;
use std::ffi::OsString;
use std::io::{BufWriter, Write};
use std::os::unix::ffi::OsStringExt;
use std::panic::Location;
use std::sync::{Arc, Condvar, Mutex, Once};
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

#[repr(usize)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LevelFilter {
    Off = 0,
    Error = 1,
    Warn = 2,
    Info = 3,
}

static mut COUNTER: usize = 0;
static INIT_ONCE: Once = Once::new();

pub trait KVs<'a> {
    fn into_kvs(self) -> Option<&'a [(&'a str, &'a str)]>;
}

impl<'a> KVs<'a> for () {
    fn into_kvs(self) -> Option<&'a [(&'a str, &'a str)]> {
        None
    }
}

impl<'a> KVs<'a> for &'a [(&'a str, &'a str)] {
    fn into_kvs(self) -> Option<&'a [(&'a str, &'a str)]> {
        Some(self)
    }
}

pub fn accept_kvs<'a, K: KVs<'a>>(kvs: K) -> usize {
    match kvs.into_kvs() {
        Some(s) => s.len(),
        None => 0,
    }
}

#[repr(transparent)]
pub struct BStr {
    bytes: [u8],
}

impl BStr {
    pub fn new(b: &[u8]) -> &BStr {
        unsafe { &*(b as *const [u8] as *const BStr) }
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub fn unsize_const<const N: usize>(a: &[u8; N]) -> &[u8] {
    a
}

pub fn nested_a(x: i32) -> i32 {
    fn helper(v: i32) -> i32 {
        v + 1
    }
    helper(x)
}

pub fn nested_b(x: i32, y: i32) -> i32 {
    fn helper(a: i32, b: i32) -> i32 {
        a * b
    }
    helper(x, y)
}

fn make_os_iter(iter: impl Iterator<Item = OsString>) -> std::vec::IntoIter<OsString> {
    iter.collect::<Vec<_>>().into_iter()
}

pub fn collect_into_os<I>(args: I) -> Vec<OsString>
where
    I: IntoIterator,
    I::Item: Into<OsString>,
{
    let mut it = make_os_iter(args.into_iter().map(Into::into));
    let _slice_len = it.as_slice().len();
    let cloned = it.clone();
    let mut out = Vec::new();
    while let Some(v) = it.next() {
        out.push(v);
    }
    assert_eq!(out.len(), cloned.as_slice().len());
    out
}

pub fn test_dyn_iter_and_str(input: &str) -> Vec<String> {
    let lines: Vec<(usize, &str)> = input.split_terminator('\n').enumerate().collect();
    let mut i = 0usize;
    let boxed: Box<dyn Iterator<Item = &str>> = Box::new(core::iter::from_fn(move || {
        if i < lines.len() {
            let s = lines[i].1;
            i += 1;
            Some(s)
        } else {
            None
        }
    }));
    let parts: Vec<&str> = boxed
        .flat_map(|line| {
            let mut idx = 0usize;
            let bytes = line.as_bytes();
            core::iter::from_fn(move || {
                if idx < bytes.len() {
                    let start = idx;
                    idx = bytes.len();
                    Some(&line[start..])
                } else {
                    None
                }
            })
        })
        .collect();
    let mut out = Vec::new();
    for p in parts {
        let hits: Vec<(usize, &str)> = p.match_indices(',').collect();
        let mut c: Cow<'_, str> = Cow::Borrowed(p);
        if !hits.is_empty() {
            c.to_mut().push('!');
        }
        out.push(c.into_owned());
    }
    out
}

pub fn verify_all() {
    let lv: LevelFilter = unsafe { core::mem::transmute(2usize) };
    assert_eq!(lv as usize, 2usize);

    unsafe {
        COUNTER += 7;
        assert_eq!(COUNTER, 7);
    }


    let _loc = Location::caller();

    let raw = [b'a', b'b', b'c'];
    let bs = BStr::new(unsize_const(&raw));
    assert!(bs.as_bytes() == &b"abc"[..]);

    assert_eq!(nested_a(4), 5);
    assert_eq!(nested_b(3, 4), 12);

    let mut os_it = make_os_iter(vec![OsString::from("alpha"), OsString::from("beta")].into_iter());
    let cloned_it = os_it.clone();
    assert_eq!(os_it.as_slice().len(), cloned_it.as_slice().len());
    let mut os_vals = Vec::new();
    while let Some(v) = os_it.next() {
        os_vals.push(v);
    }
    let _env_it = make_os_iter(std::env::args_os());
    assert_eq!(os_vals.len(), 2);
    assert!(os_vals[0].as_os_str().to_str().unwrap().as_bytes() == &b"alpha"[..]);
    let s0 = os_vals[0].clone().into_string().unwrap();
    assert!(s0.as_bytes() == &b"alpha"[..]);
    let raw_vec = os_vals[1].clone().into_vec();
    assert!(raw_vec.as_slice() == &b"beta"[..]);
    let bad = String::from_utf8(vec![b'a', 0xff]).unwrap_err();
    assert!(bad.as_bytes() == &[b'a', 0xff][..]);
    let ue = core::str::from_utf8(&[b'x', 0xff]).unwrap_err();
    assert_eq!(ue.valid_up_to(), 1);
    assert_eq!(ue.error_len().unwrap(), 1usize);

    let mut owned = String::from("hi");
    unsafe {
        owned.as_mut_vec().push(b'!');
    }
    assert!(owned.as_bytes() == &b"hi!"[..]);

    let dyn_out = test_dyn_iter_and_str("a,b\nc\n");
    assert_eq!(dyn_out.len(), 2);
    assert!(dyn_out[0].as_bytes() == &b"a,b!"[..]);
    assert!(dyn_out[1].as_bytes() == &b"c"[..]);

    let mut map: HashMap<ThreadId, usize> = HashMap::new();
    let tid = thread::current().id();
    map.insert(tid, 42);
    assert_eq!(map.remove(&tid).unwrap(), 42usize);
    assert!(!thread::panicking());

    assert!(!INIT_ONCE.is_completed());
    INIT_ONCE.call_once(|| {});
    assert!(INIT_ONCE.is_completed());

    let arc = Arc::new(99u64);
    let ptr = Arc::into_raw(arc);
    let arc2 = unsafe { Arc::from_raw(ptr) };
    assert_eq!(*arc2, 99u64);

    let t0 = Instant::now();
    let t1 = Instant::now();
    assert!(t0 <= t1);
    let cv = Condvar::new();
    let mx = Mutex::new(false);
    let g = mx.lock().unwrap();
    let (_g2, _wtr) = cv.wait_timeout(g, Duration::from_millis(1)).unwrap();

    let mut buf: Vec<u8> = Vec::new();
    assert_eq!(buf.write(b"ok").unwrap(), 2);
    buf.flush().unwrap();
    assert_eq!(buf.len(), 2);
    let _ = BufWriter::new(std::io::stdout());
    let _cell = Cell::new(1u8);
    let _err = std::io::stderr();

    println!("c41-cold-front-wave2-ok");
}

