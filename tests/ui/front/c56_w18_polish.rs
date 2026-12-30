// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w18_polish_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w18_polish_bin" | FileCheck "%s"
// CHECK: c56-w18-polish-ok

use std::cell::RefCell;
use std::ops::Neg;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Num(i32);

impl Neg for &Num {
    type Output = Num;
    fn neg(self) -> Num {
        Num(-self.0)
    }
}

fn neg_via_ref<T>(x: &T) -> T
where
    for<'a> &'a T: Neg<Output = T>,
{
    -x
}

fn main() {
    let ch = char::try_from(b'Z').unwrap();
    assert_eq!(ch, 'Z');
    let rc = RefCell::new(Some(10u32));
    let old = rc.replace(Some(42u32));
    assert_eq!(old, Some(10u32));
    assert_eq!(*rc.borrow(), Some(42u32));
    let n = neg_via_ref(&Num(7));
    assert_eq!(n, Num(-7));
    println!("c56-w18-polish-ok");
}
