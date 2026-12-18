// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c54_front_lower_externs_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c54_front_lower_externs_bin" | FileCheck "%s"
// CHECK: c54-lower-externs-ok

use std::borrow::Cow;
use std::fmt::{self, Write as _};
use std::future::{Future, poll_fn, ready};
use std::mem::ManuallyDrop;
use std::ops::{Deref, DerefMut, Index, IndexMut};
use std::pin::Pin;
use std::sync::atomic::{AtomicU32, Ordering};
use std::task::{Context, Poll, Waker};

struct Fixed4([u8; 4]);

impl Deref for Fixed4 {
    type Target = [u8; 4];
    fn deref(&self) -> &[u8; 4] {
        &self.0
    }
}

impl DerefMut for Fixed4 {
    fn deref_mut(&mut self) -> &mut [u8; 4] {
        &mut self.0
    }
}

impl Index<usize> for Fixed4 {
    type Output = u8;
    fn index(&self, idx: usize) -> &u8 {
        &self.0[idx]
    }
}

impl IndexMut<usize> for Fixed4 {
    fn index_mut(&mut self, idx: usize) -> &mut u8 {
        &mut self.0[idx]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    tag: u32,
}

static DROPS: AtomicU32 = AtomicU32::new(0);

struct DropHit(u32);

impl Drop for DropHit {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

struct MiniBuf {
    bytes: Vec<u8>,
}

impl fmt::Write for MiniBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.bytes.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

fn write_chars_dyn(w: &mut dyn fmt::Write) -> fmt::Result {
    w.write_char('A')?;
    w.write_char('\u{00E9}')?;
    w.write_char('\u{20AC}')?;
    w.write_char('\u{1F600}')
}

fn poll_dyn(mut f: Pin<Box<dyn Future<Output = u32>>>) -> u32 {
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    match f.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => 0,
    }
}

fn fmt_dyn_debug(d: &dyn fmt::Debug) -> String {
    format!("{:?}", d)
}

fn main() {
    let owned: [String; 2] = ["alpha", "beta"].map(str::to_owned);
    assert_eq!(owned[0], "alpha");
    assert_eq!(owned[1], "beta");

    let mut f4 = Fixed4([10, 20, 30, 40]);
    f4[1] = 25;
    let slice: &[u8] = &f4[..];
    assert_eq!(slice.len(), 4);
    assert_eq!(&slice[1..], &[25, 30, 40]);
    assert_eq!(&slice[..2], &[10, 25]);
    assert_eq!(slice[3], 40);

    let e = Entry { tag: 77 };
    let c_b: Cow<'_, Entry> = Cow::Borrowed(&e);
    let c_o: Cow<'_, Entry> = Cow::Owned(Entry { tag: 88 });
    assert_eq!(c_b.tag, 77);
    assert_eq!(c_o.tag, 88);

    let mut items = ManuallyDrop::new([DropHit(1), DropHit(2), DropHit(4)]);
    unsafe {
        std::ptr::drop_in_place(&mut (*items)[..]);
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 7);

    let mut md = ManuallyDrop::new(String::from("taken"));
    let taken = unsafe { ManuallyDrop::take(&mut md) };
    assert_eq!(taken, "taken");

    let mut buf = MiniBuf { bytes: Vec::new() };
    write_chars_dyn(&mut buf).unwrap();
    assert_eq!(std::str::from_utf8(&buf.bytes).unwrap(), "A\u{00E9}\u{20AC}\u{1F600}");

    let raw_ptr: *const u8 = owned[0].as_ptr();
    let ptr_s = format!("{:p}", raw_ptr);
    assert!(ptr_s.starts_with("0x"));

    let err = "not-an-ip".parse::<std::net::IpAddr>().unwrap_err();
    let err_dbg = fmt_dyn_debug(&err);
    assert!(!err_dbg.is_empty());
    let r_dyn: &dyn fmt::Debug = &e;
    let rr_dbg = format!("{:?}", r_dyn);
    assert!(rr_dbg.contains("77"));

    assert_eq!(poll_dyn(Box::pin(ready(42u32))), 42);
    assert_eq!(poll_dyn(Box::pin(poll_fn(|_| Poll::Ready(99u32)))), 99);

    println!("c54-lower-externs-ok");
}
