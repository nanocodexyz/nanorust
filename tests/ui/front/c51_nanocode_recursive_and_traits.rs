// RUN: rm -rf "%t" && mkdir -p "%t/ws/seed/src" "%t/ws/app/src" "%t/home" "%t/target"
// RUN: printf '[workspace]\nmembers = ["seed", "app"]\nresolver = "2"\n\n[profile.dev.package.seed]\nopt-level = 2\n' > "%t/ws/Cargo.toml"
// RUN: printf '[package]\nname = "seed"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/ws/seed/Cargo.toml"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nseed = { path = "../seed" }\n' > "%t/ws/app/Cargo.toml"
// RUN: printf 'pub fn seeded() -> u64 { 1 }\n' > "%t/ws/seed/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/ws/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); log="$2/build.log"; env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 CARGO_TARGET_DIR="$2/target" "$1" build --manifest-path "$2/ws/Cargo.toml" --cold-front --trace-rustc --no-store -j 1 >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; grep -q "crate=seed.*reason=ineligible: opt-level=2" "$log"; ! grep -q "crate=app" "$log"; "$2/target/debug/app"' _ "%nanorust" "%t" | FileCheck "%s"
// CHECK: 18 11 7 240 42 1 1 3

use std::net::{Ipv4Addr, Ipv6Addr};
use std::ops::{Not, Shl, Shr};

mod hidden {
    pub trait AltFrom {
        fn from(v: u32) -> Self;
    }
    impl AltFrom for u64 {
        fn from(v: u32) -> Self {
            (v as u64).wrapping_add(999)
        }
    }
}

enum Tree {
    Leaf(u64),
    Node(Box<Tree>, Box<Tree>),
}

fn sum_tree(t: &Tree) -> u64 {
    match t {
        Tree::Leaf(v) => *v,
        Tree::Node(l, r) => sum_tree(l) + sum_tree(r),
    }
}

trait StreamBase {
    type Error;
}

trait StreamSub: StreamBase {
    fn pull(&mut self) -> Result<Option<u64>, Self::Error>;
}

struct PairStream {
    vals: [u64; 2],
    pos: usize,
}

impl StreamBase for PairStream {
    type Error = u32;
}

impl StreamSub for PairStream {
    fn pull(&mut self) -> Result<Option<u64>, u32> {
        if self.pos < self.vals.len() {
            let v = self.vals[self.pos];
            self.pos += 1;
            Ok(Some(v))
        } else {
            Ok(None)
        }
    }
}

fn drain_sub<S: StreamSub>(s: &mut S) -> Result<u64, S::Error> {
    let mut acc = 0u64;
    while let Some(v) = s.pull()? {
        acc += v;
    }
    Ok(acc)
}

#[derive(Clone, Copy)]
struct Bits(u8);

impl Not for Bits {
    type Output = Self;
    fn not(self) -> Self {
        Self(!self.0)
    }
}

impl Shl<u32> for Bits {
    type Output = Self;
    fn shl(self, rhs: u32) -> Self {
        Self(self.0 << rhs)
    }
}

impl Shr<u32> for Bits {
    type Output = Self;
    fn shr(self, rhs: u32) -> Self {
        Self(self.0 >> rhs)
    }
}

fn main() {
    let _ = seed::seeded();
    let tree = Tree::Node(
        Box::new(Tree::Leaf(5)),
        Box::new(Tree::Node(Box::new(Tree::Leaf(6)), Box::new(Tree::Leaf(7)))),
    );
    let tsum = sum_tree(&tree);

    let mut st = PairStream {
        vals: [4, 7],
        pos: 0,
    };
    let ssum = drain_sub(&mut st).unwrap();

    let from_u32 = u64::from(7u32);
    let bits_v = (!((Bits(0x0f) << 4) >> 4)).0;
    let try_v = u128::try_from(42u64).unwrap();

    let to_be: fn(u32) -> [u8; 4] = u32::to_be_bytes;
    let be = to_be(0x01020304);
    let be_ok = usize::from(be == [1, 2, 3, 4]);

    let v4 = Ipv4Addr::from([127, 0, 0, 1]);
    let v4b = Ipv4Addr::from(0x7f000001u32);
    let v6 = Ipv6Addr::from([0u16, 0, 0, 0, 0, 0, 0, 1]);
    let v6b = Ipv6Addr::from(1u128);
    let ip_ok = usize::from(v4 == v4b && v6 == v6b);

    let mut ch_sum = 0u8;
    for b in [1u8].into_iter().chain([2u8]) {
        ch_sum += b;
    }

    println!(
        "{} {} {} {} {} {} {} {}",
        tsum, ssum, from_u32, bits_v, try_v, be_ok, ip_ok, ch_sum
    );
}
