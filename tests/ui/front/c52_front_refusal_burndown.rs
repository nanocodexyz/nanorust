// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c52_front_refusal_burndown_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c52_front_refusal_burndown_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c52_front_refusal_burndown_bin" | FileCheck "%s"
// CHECK: c52-refusal-burndown-ok

use core::cell::RefCell;
use core::ops::{Neg, Not, Sub};
use core::sync::atomic::{AtomicPtr, Ordering};

#[repr(C)]
union Word {
    u: u32,
    bytes: [u8; 4],
}

const PAD_SIZE: usize = if true { 128 / core::mem::size_of::<i32>() - 4 } else { 1 };
const BIT_CHECK: u32 = 16u32.trailing_zeros() + 8u32.ilog2() + 10u32.saturating_sub(3) + 7u32.div_ceil(3);
const FLOAT_EXP_SUM: i32 = f64::MAX_EXP + f64::MIN_EXP;

struct Builder {
    code: u32,
    flag: bool,
}

impl Builder {
    const fn new(code: u32) -> Self {
        Self { code, flag: false }
    }
    const fn enable(mut self) -> Self {
        self.flag = true;
        self
    }
}

static BUILT: Builder = Builder::new(42).enable();

struct AtomicBox<T> {
    ptr: AtomicPtr<T>,
}

impl<T> AtomicBox<T> {
    const fn empty() -> Self {
        Self { ptr: AtomicPtr::new(core::ptr::null_mut()) }
    }
}

static EMPTY_NODE: AtomicBox<u32> = AtomicBox::empty();

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
struct Signed(i32);

impl Neg for Signed {
    type Output = Self;
    fn neg(self) -> Self {
        Self(-self.0)
    }
}

impl Not for Signed {
    type Output = Self;
    fn not(self) -> Self {
        Self(!self.0)
    }
}

struct Complex<T>(T, T);

impl Sub<Complex<Self>> for f64 {
    type Output = Complex<f64>;
    fn sub(self, rhs: Complex<Self>) -> Complex<f64> {
        Complex(self - rhs.0, -rhs.1)
    }
}

trait Base {
    fn base_val(&self) -> u32;
}

trait SubTrait: Base {
    fn sub_val(&self) -> u32;
}

struct ImplObj(u32);

impl Base for ImplObj {
    fn base_val(&self) -> u32 {
        self.0 + 1
    }
}

impl SubTrait for ImplObj {
    fn sub_val(&self) -> u32 {
        self.0 * 2
    }
}

fn call_base(b: &dyn Base) -> u32 {
    b.base_val()
}

fn call_sub_as_base(s: &dyn SubTrait) -> u32 {
    let b: &dyn Base = s;
    call_base(b) + s.base_val() + s.sub_val()
}

trait MinInt: Copy {
    const BITS: u32;
    type OtherSign: MinInt;
    fn to_other(self) -> Self::OtherSign;
    fn to_u32(self) -> u32;
}

impl MinInt for u16 {
    const BITS: u32 = 16;
    type OtherSign = i16;
    fn to_other(self) -> i16 {
        self as i16
    }
    fn to_u32(self) -> u32 {
        self as u32
    }
}

impl MinInt for i16 {
    const BITS: u32 = 16;
    type OtherSign = u16;
    fn to_other(self) -> u16 {
        self as u16
    }
    fn to_u32(self) -> u32 {
        self as u32
    }
}

fn check_assoc_bound<T: MinInt>(x: T) -> u32 {
    x.to_other().to_u32() + <T as MinInt>::BITS
}

fn main() {
    let w = Word { u: 0x01020304 };
    unsafe {
        assert_eq!(w.u, 0x01020304);
        assert_eq!(w.bytes.len(), 4);
    }

    let pad: [i32; PAD_SIZE] = [0; PAD_SIZE];
    assert_eq!(pad.len(), 28);
    assert_eq!(BIT_CHECK, 4 + 3 + 7 + 3);
    assert_eq!(FLOAT_EXP_SUM, 3);
    assert_eq!(BUILT.code, 42);
    assert!(BUILT.flag);
    assert!(EMPTY_NODE.ptr.load(Ordering::Relaxed).is_null());

    assert_eq!(<i8>::MIN, -128i8);
    assert_eq!(<u16>::MAX, 65535u16);
    assert_eq!(-Signed(15), Signed(-15));
    assert_eq!(!Signed(0), Signed(-1));

    let diff = 10.0f64 - Complex(3.0, 2.0);
    assert_eq!(diff.0, 7.0);
    assert_eq!(diff.1, -2.0);

    let obj = ImplObj(5);
    let dyn_sub: &dyn SubTrait = &obj;
    assert_eq!(call_sub_as_base(dyn_sub), 6 + 6 + 10);
    let boxed: Box<dyn SubTrait> = Box::new(ImplObj(7));
    let boxed_base: Box<dyn Base> = boxed;
    assert_eq!(boxed_base.base_val(), 8);

    static ACC: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
    let f: Box<dyn FnMut(u32)> = Box::new(|v: u32| {
        ACC.fetch_add(v, Ordering::Relaxed);
    });
    let cell: RefCell<Box<dyn FnMut(u32)>> = RefCell::new(f);
    (cell.borrow_mut())(19);
    drop(cell);
    assert_eq!(ACC.load(Ordering::Relaxed), 19);

    assert_eq!(check_assoc_bound(9u16), 25);

    println!("c52-refusal-burndown-ok");
}
