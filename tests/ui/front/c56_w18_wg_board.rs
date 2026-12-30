// RUN: rm -rf "%t" && mkdir -p "%t/app/src" "%t/run/src" "%t/wire/src"
// RUN: printf '[package]\nname = "c56_w18_wire"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/wire/Cargo.toml"
// RUN: printf '[package]\nname = "c56_w18_wg_board_bin"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nc56_w18_wire = { path = "../wire" }\n' > "%t/app/Cargo.toml"
// RUN: printf '[package]\nname = "c56_w18_wg_board_run"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nc56_w18_wire = { path = "../wire" }\n' > "%t/run/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t/wire/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t/app/src/main.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' | grep -v '// OPAQUE' > "%t/run/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/ctarget" NANORUST_STORE="$2/cstore" "$1" check --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/run/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w18_wg_board_run" | FileCheck "%s"
// CHECK: static-ok 0 3
// CHECK: regex-ok 0 4 A 97

// LIB-BEGIN
use std::future::Future;

pub trait Wire {
    fn stream(&mut self, base: u32, tail: &[u8]) -> impl Future<Output = u32>;
    fn id(&mut self) -> u32;
}

pub struct Sockets {
    pub hits: u32,
}

impl Wire for Sockets {
    async fn stream(&mut self, base: u32, tail: &[u8]) -> u32 {
        self.hits += 1;
        let mut total = base;
        for byte in tail {
            total += u32::from(*byte);
        }
        total
    }

    fn id(&mut self) -> u32 {
        self.hits
    }
}

pub async fn streamed(wire: &mut impl Wire, base: u32, tail: &[u8]) -> u32 {
    let first = wire.stream(base, tail).await;
    first + wire.id()
}

pub async fn resolve<W: Wire>(wire: &mut W, tail: &[u8]) -> u32 {
    streamed(wire, 30, tail).await
}
// LIB-END

use c56_w18_wire::{Sockets, Wire, resolve}; // OPAQUE
use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

struct TaskId(String);

static ROUTED: TaskId = TaskId(String::new());
static LABEL: TaskId = TaskId(String::new());

fn note(id: &TaskId, extra: &str) -> usize {
    id.0.len() + extra.len()
}

struct Literal {
    bytes: Vec<u8>,
    exact: bool,
}

impl Literal {
    fn exact<B: Into<Vec<u8>>>(bytes: B) -> Literal {
        Literal { bytes: bytes.into(), exact: true }
    }

    fn extend(&mut self, other: &Literal) {
        self.bytes.extend_from_slice(&other.bytes);
        self.exact &= other.exact;
    }
}

fn cross(left: &Literal, right: &Literal) -> Literal {
    let mut joined = Literal::exact(Vec::with_capacity(left.bytes.len() + right.bytes.len()));
    joined.extend(left);
    joined.extend(right);
    joined
}

fn literal_byte(b: u8) -> char {
    if b <= 0x7F && !b.is_ascii_control() {
        char::try_from(u32::from(b)).unwrap()
    } else {
        '?'
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(value) = future.as_mut().poll(&mut context) {
            return value;
        }
    }
}

fn main() {
    let mut sockets = Sockets { hits: 0 }; // OPAQUE
    let total = block_on(resolve(&mut sockets, &[1, 2, 3, 4])); // OPAQUE
    println!("opaque-ok {} {}", total + 1, sockets.hits + 6); // OPAQUE
    println!("static-ok {} {}", note(&ROUTED, ""), note(&LABEL, "abc"));
    let empty = Literal::exact(vec![]);
    let seeded = Literal::exact("ab");
    let joined = cross(&seeded, &empty);
    let ch = literal_byte(65);
    let back = u8::try_from('a').unwrap();
    println!("regex-ok {} {} {} {}", empty.bytes.len(), joined.bytes.len() + 2, ch, back);
}
