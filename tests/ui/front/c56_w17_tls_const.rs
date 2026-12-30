// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w17_tls_const_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w17_tls_const_bin" | FileCheck "%s"
// CHECK: bytes ok
// CHECK: provider 210 2 A2
// CHECK: waker 16 32 0
// CHECK: c56-w17-tls-const-ok

use std::fmt;
use std::io::{self, Read};
use std::ptr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{RawWaker, RawWakerVTable};

struct Offsets<R: Read> {
    iter: io::Bytes<R>,
    count: usize,
}

impl<R: Read> Offsets<R> {
    fn new(reader: R) -> Self {
        Offsets {
            iter: reader.bytes(),
            count: 0,
        }
    }

    fn total(&mut self) -> io::Result<u32> {
        let mut sum = 0u32;
        while let Some(next) = self.iter.next() {
            let byte = next?;
            sum += u32::from(byte);
            self.count += 1;
        }
        Ok(sum)
    }
}

fn drain<I>(iter: I) -> io::Result<usize>
where
    I: Iterator<Item = io::Result<u8>>,
{
    let mut n = 0;
    for byte in iter {
        byte?;
        n += 1;
    }
    Ok(n)
}

fn typed_bytes<R: Read>(reader: R) -> io::Result<usize> {
    drain(reader.bytes())
}

#[derive(Clone, Copy)]
struct AlgId(&'static [u8]);

mod alg_id {
    use super::AlgId;
    pub const KEY: AlgId = AlgId(&[1, 2, 3]);
    pub const SIG: AlgId = AlgId(&[4, 5]);
}

trait Verify: Send + Sync + fmt::Debug {
    fn key(&self) -> AlgId;
    fn sig(&self) -> AlgId;
    fn verify(&self, input: &[u8]) -> Result<(), ()>;
}

struct Supported {
    all: &'static [&'static dyn Verify],
    mapping: &'static [(u16, &'static [&'static dyn Verify])],
}

type Check = fn(&[u8]) -> Result<(), ()>;

struct Algorithm {
    name: &'static str,
    key: AlgId,
    signature: AlgId,
    check: Check,
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

impl Verify for Algorithm {
    fn key(&self) -> AlgId {
        self.key
    }

    fn sig(&self) -> AlgId {
        self.signature
    }

    fn verify(&self, input: &[u8]) -> Result<(), ()> {
        (self.check)(input)
    }
}

static A1: &dyn Verify = &Algorithm {
    name: "A1",
    key: alg_id::KEY,
    signature: alg_id::SIG,
    check: |input| if input.is_empty() { Err(()) } else { Ok(()) },
};

static A2: &dyn Verify = &Algorithm {
    name: "A2",
    key: alg_id::KEY,
    signature: alg_id::SIG,
    check: |input| if input.len() > 1 { Ok(()) } else { Err(()) },
};

static ALGORITHMS: Supported = Supported {
    all: &[A1, A2],
    mapping: &[(1, &[A1, A2]), (2, &[A2])],
};

static CLONES: AtomicUsize = AtomicUsize::new(0);
static WAKES: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);

const NOOP_WAKER_VTABLE: RawWakerVTable = RawWakerVTable::new(
    |_| {
        CLONES.fetch_add(1, Ordering::SeqCst);
        NOOP_RAW_WAKER
    },
    |_| {
        WAKES.fetch_add(1, Ordering::SeqCst);
    },
    |_| {},
    |_| {
        DROPS.fetch_add(1, Ordering::SeqCst);
    },
);
const NOOP_RAW_WAKER: RawWaker = RawWaker::new(ptr::null(), &NOOP_WAKER_VTABLE);

fn main() {
    let _ = Offsets::<&[u8]>::new;
    let _ = typed_bytes::<&[u8]>;
    println!("bytes ok");

    let mut n = 0;
    for a in ALGORITHMS.all {
        n += a.key().0.len() + a.sig().0.len();
        if a.verify(&[1, 2]).is_ok() {
            n += 100;
        }
    }
    println!(
        "provider {} {} {:?}",
        n,
        ALGORITHMS.mapping.len(),
        ALGORITHMS.mapping[0].1[1]
    );

    let raw = NOOP_RAW_WAKER;
    let vtable = &NOOP_WAKER_VTABLE;
    println!(
        "waker {} {} {}",
        std::mem::size_of_val(&raw),
        std::mem::size_of_val(vtable),
        CLONES.load(Ordering::SeqCst) + WAKES.load(Ordering::SeqCst) + DROPS.load(Ordering::SeqCst)
    );
    println!("c56-w17-tls-const-ok");
}
