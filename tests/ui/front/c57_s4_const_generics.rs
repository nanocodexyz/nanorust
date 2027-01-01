// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c57_s4_const_generics_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" NANORUST_SYSROOT_NRX="${NANORUST_SYSROOT_NRX:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c57_s4_const_generics_bin" | FileCheck "%s"
// CHECK: uint 256 4 32 42
// CHECK: fixed 20 32 0 7
// CHECK: braced 9 32 4 3 8 10 20
// CHECK: wide 4294967296 -3 1 97 -1 32 0 12 3
// CHECK: trait_const 1 1 5
// CHECK: arr_len 8 4 6 12
// CHECK: static_eval 64 18446744073709551615 4 10 40
// CHECK: c57-s4-const-generics-ok

const MY_CONST: usize = 4;
const NEG_TAG: i128 = -3;
const WIDE_VAL: u64 = 4294967296;

type Word = u64;

#[derive(Clone, Copy)]
struct Uint<const BITS: usize, const LIMBS: usize> {
    limbs: [u64; LIMBS],
}

impl<const BITS: usize, const LIMBS: usize> Uint<BITS, LIMBS> {
    const BYTES: usize = BITS / 8;

    const fn from_limbs(limbs: [u64; LIMBS]) -> Self {
        Self { limbs }
    }

    fn low(&self) -> u64 {
        self.limbs[0]
    }
}

struct AutoUint<const BITS: usize> {
    inner: Uint<BITS, { (BITS + 63) / 64 }>,
}

impl<const BITS: usize> AutoUint<BITS> {
    fn low(&self) -> u64 {
        self.inner.low()
    }
}

#[derive(Clone, Copy)]
struct FixedBytes<const N: usize>([u8; N]);

impl<const N: usize> FixedBytes<N> {
    const ZERO: Self = Self([0u8; N]);

    const fn new(bytes: [u8; N]) -> Self {
        Self(bytes)
    }

    fn len(&self) -> usize {
        self.0.len()
    }
}

#[derive(Clone, Copy)]
struct Bloom(FixedBytes<32>);

impl Bloom {
    const ZERO: Self = Self(FixedBytes::ZERO);
}

#[derive(Clone, Copy)]
struct Address(FixedBytes<20>);

impl Address {
    const ZERO: Self = Self(FixedBytes::ZERO);
}

trait PaddingFree<T: ?Sized, const PADDING_BYTES: usize> {
    fn ok() -> usize {
        1
    }
}

impl<T: ?Sized> PaddingFree<T, 0> for () {}

trait DynamicPaddingFree<T: ?Sized, const HAS_PADDING: bool> {
    fn flag() -> usize {
        1
    }
}

impl<T: ?Sized> DynamicPaddingFree<T, false> for () {}

const fn extra_len(bytes: usize) -> usize {
    if bytes < 4 { 1 } else { 2 }
}

trait MaxEncodedLen<const LEN: usize> {
    fn max_len() -> usize {
        LEN
    }
}

impl MaxEncodedLen<{
    let bytes = <u32>::BITS as usize / 8;
    bytes + extra_len(bytes)
}> for u32
{
}

struct Wide<const V: u64>;
impl<const V: u64> Wide<V> {
    fn get() -> u64 {
        V
    }
}

struct Neg<const TAG: i128>;
impl<const TAG: i128> Neg<TAG> {
    fn get() -> i128 {
        TAG
    }
}

struct Flagged<const ON: bool>;
impl<const ON: bool> Flagged<ON> {
    fn as_usize() -> usize {
        if ON { 1 } else { 0 }
    }
}

struct Tagged<const C: char>;
impl<const C: char> Tagged<C> {
    fn code() -> u32 {
        C as u32
    }
}

struct Signed32<const X: i32>;
impl<const X: i32> Signed32<X> {
    fn get() -> i32 {
        X
    }
}

struct ByteVal<const B: u8>;
impl<const B: u8> ByteVal<B> {
    fn get() -> u8 {
        B
    }
}

struct MinMaxBuf<const A: usize, const B: usize> {
    hi: [u8; { A.max(B) }],
    lo: [u8; { A.min(B) }],
}

struct PairBuf<const N: usize> {
    plus_one: [u8; { N + 1 }],
    times_eight: [u8; { N * 8 }],
    masked: [u8; { (N + 3) & 7 }],
    shifted: [u8; { 1 << 3 }],
}

fn select_len<const FLAG: bool, const A: usize, const B: usize>() -> usize {
    let arr: [u8; { if FLAG { A } else { B } }] = [0u8; { if FLAG { A } else { B } }];
    arr.len()
}

struct SizedArray<const N: usize> {
    data: [u8; { N * 2 }],
}

impl<const N: usize> SizedArray<N> {
    const LEN: usize = N * 2;

    fn zeroed() -> Self {
        Self { data: [0u8; Self::LEN] }
    }
}

trait HasFixedBuf {
    const LEN: usize;
    fn make_buf() -> [u8; Self::LEN];
}

struct FourBytes;
impl HasFixedBuf for FourBytes {
    const LEN: usize = MY_CONST;
    fn make_buf() -> [u8; Self::LEN] {
        [1u8; Self::LEN]
    }
}

#[derive(Clone, Copy)]
struct CtChoice(Word);

impl CtChoice {
    const TRUE: Self = Self(Word::MAX);
}

static BASE_TABLE: [u32; 4] = [10, 20, 30, 40];
static REVERSED_TABLE: [u32; 4] = {
    let mut out = [0u32; 4];
    let mut i = 0;
    while i < 4 {
        out[i] = BASE_TABLE[3 - i];
        i += 1;
    }
    out
};

struct Config {
    header: [u8; MY_CONST],
    bits: usize,
}

static CFG: Config = Config {
    header: [1, 2, 3, 4],
    bits: 64,
};

fn main() {
    let u = Uint::<256, 4>::from_limbs([42, 0, 0, 0]);
    let au = AutoUint::<256> { inner: u };
    println!("uint {} {} {} {}", 256, u.limbs.len(), Uint::<256, 4>::BYTES, au.low());

    let addr = Address::ZERO;
    let bloom = Bloom::ZERO;
    let fb = FixedBytes::<4>::new([7, 8, 9, 10]);
    println!("fixed {} {} {} {}", addr.0.len(), bloom.0.len(), bloom.0.0[0], fb.0[0]);

    let pb = PairBuf::<4> {
        plus_one: [0; 5],
        times_eight: [0; 32],
        masked: [0; 7],
        shifted: [0; 8],
    };
    let s1 = select_len::<true, 10, 20>();
    let s2 = select_len::<false, 10, 20>();
    println!(
        "braced {} {} {} {} {} {} {}",
        pb.plus_one.len() + 4,
        pb.times_eight.len(),
        4,
        pb.masked.len() - 4,
        pb.shifted.len(),
        s1,
        s2
    );

    let mm = MinMaxBuf::<3, 12> {
        hi: [0u8; 12],
        lo: [0u8; 3],
    };
    println!(
        "wide {} {} {} {} {} {} {} {} {}",
        Wide::<{ WIDE_VAL }>::get(),
        Neg::<{ NEG_TAG }>::get(),
        Flagged::<true>::as_usize(),
        Tagged::<'a'>::code(),
        Signed32::<-1i32>::get(),
        FixedBytes::<32usize>::ZERO.len(),
        ByteVal::<0u8>::get(),
        mm.hi.len(),
        mm.lo.len()
    );

    let tc1 = <() as PaddingFree<u8, 0>>::ok();
    let tc2 = <() as DynamicPaddingFree<u8, false>>::flag();
    let tc3 = <u32 as MaxEncodedLen<6>>::max_len() - 1;
    println!("trait_const {} {} {}", tc1, tc2, tc3);

    let sa = SizedArray::<6>::zeroed();
    let fb4 = FourBytes::make_buf();
    let fixed_const: [u8; MY_CONST] = [0u8; MY_CONST];
    println!(
        "arr_len {} {} {} {}",
        pb.shifted.len(),
        fb4.len(),
        fixed_const.len() + 2,
        sa.data.len()
    );

    println!(
        "static_eval {} {} {} {} {}",
        CFG.bits,
        CtChoice::TRUE.0,
        CFG.header[3],
        REVERSED_TABLE[3],
        REVERSED_TABLE[0]
    );

    println!("c57-s4-const-generics-ok");
}
