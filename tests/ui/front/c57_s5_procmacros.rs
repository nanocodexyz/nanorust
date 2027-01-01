// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c57_s5_procmacros_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c57_s5_procmacros_bin" | FileCheck "%s"
// CHECK: c57-s5-procmacros-ok

use core::error::Error as StdError;
use core::marker::PhantomData;
use core::ops::{Add, AddAssign, BitAnd, BitOr, BitXor, Mul, MulAssign, Neg, Not, Sub};
use core::ptr::NonNull;
use core::str::FromStr;

pub mod bytemuck {
    pub unsafe trait Zeroable: Sized {
        fn zeroed() -> Self {
            unsafe { core::mem::zeroed() }
        }
    }
    pub unsafe trait Pod: Zeroable + Copy + 'static {}
    pub unsafe trait NoUninit: Sized + Copy + 'static {}
    pub unsafe trait AnyBitPattern: Zeroable + Sized + Copy + 'static {}
    pub unsafe trait TransparentWrapper<Inner: ?Sized> {
        fn wrap(s: Inner) -> Self
        where
            Self: Sized,
            Inner: Sized,
        {
            let out = unsafe { core::ptr::read(&s as *const Inner as *const Self) };
            core::mem::forget(s);
            out
        }
    }
    unsafe impl Zeroable for u32 {}
    unsafe impl Pod for u32 {}
    unsafe impl NoUninit for u32 {}
    unsafe impl AnyBitPattern for u32 {}
}

pub mod zerocopy {
    pub mod invariant {
        pub trait Alignment {}
        pub struct Aligned;
        impl Alignment for Aligned {}
    }
    pub struct Maybe<'a, T: ?Sized, A>(core::marker::PhantomData<(&'a T, A)>);
    pub struct DstLayout {
        pub size: usize,
        pub align: usize,
    }
    impl DstLayout {
        pub const fn for_type<T>() -> Self {
            Self {
                size: core::mem::size_of::<T>(),
                align: core::mem::align_of::<T>(),
            }
        }
    }
    pub unsafe trait Immutable {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
    }
    pub unsafe trait Unaligned {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
    }
    pub unsafe trait IntoBytes {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
    }
    pub unsafe trait TryFromBytes {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
        fn is_safe<A: invariant::Alignment>(candidate: Maybe<'_, Self, A>) -> bool;
    }
    pub unsafe trait FromZeros: TryFromBytes {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
    }
    pub unsafe trait FromBytes: FromZeros {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
    }
    pub unsafe trait KnownLayout {
        fn only_derive_is_allowed_to_implement_this_trait()
        where
            Self: Sized;
        type PointerMetadata;
        type MaybeUninit: ?Sized;
        const LAYOUT: DstLayout;
        fn raw_from_ptr_len(bytes: core::ptr::NonNull<u8>, meta: Self::PointerMetadata) -> core::ptr::NonNull<Self>;
        fn pointer_to_metadata(ptr: *mut Self) -> Self::PointerMetadata;
    }
}

pub mod zeroize {
    pub trait Zeroize {
        fn zeroize(&mut self);
    }
    pub trait ZeroizeOnDrop {}
    impl Zeroize for u64 {
        fn zeroize(&mut self) {
            *self = 0;
        }
    }
    impl Zeroize for u32 {
        fn zeroize(&mut self) {
            *self = 0;
        }
    }
    impl Zeroize for [u8; 4] {
        fn zeroize(&mut self) {
            *self = [0; 4];
        }
    }
}

pub mod strum {
    #[derive(Debug, PartialEq, Eq)]
    pub enum ParseError {
        VariantNotFound,
    }
    pub trait EnumCount {
        const COUNT: usize;
    }
    pub trait VariantNames {
        const VARIANTS: &'static [&'static str];
    }
    pub trait VariantArray: Sized + 'static {
        const VARIANTS: &'static [Self];
    }
    pub trait EnumProperty {
        fn get_str(&self, prop: &str) -> Option<&'static str>;
        fn get_int(&self, prop: &str) -> Option<i64>;
        fn get_bool(&self, prop: &str) -> Option<bool>;
    }
}

pub mod alloy_rlp {
    #[derive(Debug, PartialEq, Eq)]
    pub enum Error {
        InputTooShort,
        UnexpectedString,
        ListLengthMismatch { expected: usize, got: usize },
        Custom(&'static str),
    }
    pub type Result<T> = core::result::Result<T, Error>;
    pub trait BufMut {
        fn put_u8(&mut self, n: u8);
        fn put_slice(&mut self, src: &[u8]);
    }
    impl BufMut for Vec<u8> {
        fn put_u8(&mut self, n: u8) {
            self.push(n);
        }
        fn put_slice(&mut self, src: &[u8]) {
            self.extend_from_slice(src);
        }
    }
    pub struct Header {
        pub list: bool,
        pub payload_length: usize,
    }
    pub const fn length_of_length(payload_length: usize) -> usize {
        if payload_length < 56 { 1 } else { 2 }
    }
    impl Header {
        pub fn length(&self) -> usize {
            length_of_length(self.payload_length)
        }
        pub fn encode(&self, out: &mut dyn BufMut) {
            let base: u8 = if self.list { 0xc0 } else { 0x80 };
            out.put_u8(base + self.payload_length as u8);
        }
        pub fn decode(buf: &mut &[u8]) -> Result<Self> {
            if buf.is_empty() {
                return Err(Error::InputTooShort);
            }
            let b = buf[0];
            *buf = &buf[1..];
            if b >= 0xc0 {
                Ok(Header { list: true, payload_length: (b - 0xc0) as usize })
            } else {
                Ok(Header { list: false, payload_length: (b.saturating_sub(0x80)) as usize })
            }
        }
    }
    pub trait Encodable {
        fn encode(&self, out: &mut dyn BufMut);
        fn length(&self) -> usize;
    }
    pub trait Decodable: Sized {
        fn decode(buf: &mut &[u8]) -> Result<Self>;
    }
    pub unsafe trait MaxEncodedLen<const LEN: usize>: Encodable {}
    pub unsafe trait MaxEncodedLenAssoc: Encodable {
        const LEN: usize;
    }
    impl Encodable for u8 {
        fn encode(&self, out: &mut dyn BufMut) {
            out.put_u8(*self);
        }
        fn length(&self) -> usize {
            1
        }
    }
    impl Decodable for u8 {
        fn decode(buf: &mut &[u8]) -> Result<Self> {
            if buf.is_empty() {
                return Err(Error::InputTooShort);
            }
            let v = buf[0];
            *buf = &buf[1..];
            Ok(v)
        }
    }
    unsafe impl MaxEncodedLenAssoc for u8 {
        const LEN: usize = 1;
    }
    unsafe impl MaxEncodedLen<1> for u8 {}
}

pub mod bytes {
    pub trait BufMut {
        fn put_u8(&mut self, n: u8);
        fn put_slice(&mut self, src: &[u8]);
    }
    impl BufMut for Vec<u8> {
        fn put_u8(&mut self, n: u8) {
            self.push(n);
        }
        fn put_slice(&mut self, src: &[u8]) {
            self.extend_from_slice(src);
        }
    }
}

pub mod reth_codecs {
    pub trait Compact: Sized {
        fn to_compact<B>(&self, buf: &mut B) -> usize
        where
            B: crate::bytes::BufMut + AsMut<[u8]>;
        fn from_compact(buf: &[u8], len: usize) -> (Self, &[u8]);
    }
    impl Compact for u8 {
        fn to_compact<B>(&self, buf: &mut B) -> usize
        where
            B: crate::bytes::BufMut + AsMut<[u8]>,
        {
            buf.put_u8(*self);
            1
        }
        fn from_compact(buf: &[u8], _len: usize) -> (Self, &[u8]) {
            (buf[0], &buf[1..])
        }
    }
}

pub mod prost {
    #[derive(Debug, PartialEq, Eq)]
    pub struct UnknownEnumValue(pub i32);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixedBytes<const N: usize>(pub [u8; N]);
impl<const N: usize> FixedBytes<N> {
    pub const ZERO: Self = Self([0u8; N]);
    pub const fn new(b: [u8; N]) -> Self {
        Self(b)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address(pub [u8; 20]);
impl Address {
    pub const ZERO: Self = Self([0u8; 20]);
    pub const fn new(b: [u8; 20]) -> Self {
        Self(b)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct B256(pub [u8; 32]);
impl B256 {
    pub const ZERO: Self = Self([0u8; 32]);
    pub const fn new(b: [u8; 32]) -> Self {
        Self(b)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bytes(pub Vec<u8>);
impl Bytes {
    pub fn new() -> Self {
        Self(Vec::new())
    }
    pub fn from_static(s: &'static [u8]) -> Self {
        Self(s.to_vec())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uint<const BITS: usize, const LIMBS: usize>(pub [u64; LIMBS]);
impl<const BITS: usize, const LIMBS: usize> Uint<BITS, LIMBS> {
    pub const fn from_limbs(limbs: [u64; LIMBS]) -> Self {
        Self(limbs)
    }
}
impl Add for Uint<256, 4> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
        ])
    }
}
pub type U256 = Uint<256, 4>;

pub mod my_ruint {
    pub use super::Uint;
}

#[derive(Debug, thiserror::Error)]
#[error("low error {code}")]
struct LowErr {
    code: u32,
}

#[derive(Debug, thiserror::Error)]
enum HighErr {
    #[error("wrapped: {0}")]
    Low(#[from] LowErr),
    #[error(transparent)]
    Pass(LowErr),
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    derive_more::Constructor,
    derive_more::Add,
    derive_more::Sub,
    derive_more::Mul,
    derive_more::BitAnd,
    derive_more::BitOr,
    derive_more::BitXor,
    derive_more::AddAssign,
    derive_more::MulAssign,
    derive_more::Neg,
    derive_more::Not,
    derive_more::FromStr,
    derive_more::LowerHex,
    derive_more::UpperHex,
)]
struct Scalar(i32);

#[derive(Debug, PartialEq, Eq, derive_more::IntoIterator)]
struct Bag(Vec<u32>);

#[derive(Debug, PartialEq, Eq, derive_more::IsVariant, derive_more::Unwrap, derive_more::TryUnwrap)]
enum Value {
    Empty,
    Num(i32),
    Pair { a: u8, b: u8 },
}

#[repr(u16)]
#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    strum::EnumCount,
    strum::VariantNames,
    strum::VariantArray,
    strum::FromRepr,
    strum::EnumProperty,
    strum::EnumIs,
)]
#[strum(serialize_all = "snake_case")]
enum Hardfork {
    #[strum(props(chain = "alpha", priority = "10", active = "true"))]
    Genesis = 1,
    #[strum(props(chain = "beta", priority = "20", active = "false"))]
    Frontier = 5,
    Homestead,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, bytemuck::Pod, bytemuck::Zeroable, bytemuck::NoUninit, bytemuck::AnyBitPattern)]
struct PodPair {
    a: u32,
    b: u32,
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, bytemuck::TransparentWrapper)]
struct WrappedU32(u32);

#[repr(C)]
#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    zerocopy::FromBytes,
    zerocopy::IntoBytes,
    zerocopy::KnownLayout,
    zerocopy::Immutable,
    zerocopy::Unaligned,
)]
struct WireHdr {
    tag: u8,
    len: u8,
}

#[derive(Debug, zeroize::Zeroize, zeroize::ZeroizeOnDrop)]
struct SecretKey {
    material: [u8; 4],
    #[zeroize(skip)]
    public_id: u32,
}

#[derive(Debug, PartialEq, Eq, alloy_rlp::RlpEncodable, alloy_rlp::RlpDecodable, alloy_rlp::RlpMaxEncodedLen)]
struct SmallRlp {
    a: u8,
    b: u8,
}

#[derive(Debug, PartialEq, Eq, reth_codecs::Compact)]
struct CompactPair {
    x: u8,
    y: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, prost::Enumeration)]
#[repr(i32)]
enum ProtoStatus {
    Unknown = 0,
    Ready = 2,
}

#[cfg_attr(unix, derive(Debug, PartialEq, Eq, derive_more::Constructor))]
struct CfgPoint {
    x: i32,
    y: i32,
}

paste::paste! {
    fn [<make_ "value" _ 42>]() -> u32 {
        42
    }
    struct [<my_widget:camel>] {
        [<field _ AlphaBeta:snake>]: u32,
        [<tag _ hi:upper>]: &'static str,
        [<low _ HELLO:lower>]: u32,
    }
}

sol! {
    error StaticCallNotAllowed();
    error InsufficientBalance(address account, uint256 needed);
    event Transfer(address indexed from, address indexed to, uint256 value);
    struct Permit {
        address owner;
        address spender;
        uint256 value;
    }
    enum Phase {
        Init,
        Running,
        Done
    }
    interface IERC20 {
        function transfer(address to, uint256 amount) external returns (bool ok);
        error Unauthorized();
    }
}

#[tracing::instrument(skip_all)]
fn instrumented_add(a: u32, b: u32) -> u32 {
    a + b
}

#[async_trait::async_trait]
trait SyncPing {
    fn ping(&self) -> u32;
}

#[pin_project::pin_project]
#[serde_with::serde_as]
struct PinnedBox {
    val: u32,
}

impl SyncPing for PinnedBox {
    fn ping(&self) -> u32 {
        self.val
    }
}

fn assert_pod<T: bytemuck::Pod + bytemuck::NoUninit + bytemuck::AnyBitPattern>(_: T) {}
fn assert_zc<T: zerocopy::FromBytes + zerocopy::IntoBytes + zerocopy::KnownLayout + zerocopy::Immutable + zerocopy::Unaligned>() {}
fn assert_zeroize_on_drop<T: zeroize::ZeroizeOnDrop>() {}
fn assert_rlp_max<T: alloy_rlp::MaxEncodedLenAssoc + alloy_rlp::MaxEncodedLen<3>>() {}

fn main() {
    let he: HighErr = LowErr { code: 7 }.into();
    assert_eq!(format!("{he}"), "wrapped: low error 7");
    assert!(he.source().is_some());
    let pass = HighErr::Pass(LowErr { code: 9 });
    assert_eq!(format!("{pass}"), "low error 9");

    let mut s = Scalar::new(10);
    assert_eq!(s + Scalar::new(5), Scalar::new(15));
    assert_eq!(s - Scalar::new(3), Scalar::new(7));
    assert_eq!(s * 4, Scalar::new(40));
    assert_eq!((Scalar::new(0x0f) & Scalar::new(0x33)), Scalar::new(0x03));
    assert_eq!((Scalar::new(0x0f) | Scalar::new(0x30)), Scalar::new(0x3f));
    assert_eq!((Scalar::new(0x0f) ^ Scalar::new(0x03)), Scalar::new(0x0c));
    s += Scalar::new(6);
    s *= 2;
    assert_eq!(s, Scalar::new(32));
    assert_eq!(-Scalar::new(5), Scalar::new(-5));
    assert_eq!(!Scalar::new(0), Scalar::new(-1));
    assert_eq!(Scalar::from_str("255").unwrap(), Scalar::new(255));
    assert_eq!(format!("{:x}/{:X}", Scalar::new(255), Scalar::new(255)), "ff/FF");

    let sum: u32 = Bag(vec![1, 2, 3]).into_iter().sum();
    assert_eq!(sum, 6);

    let v1 = Value::Num(11);
    assert!(v1.is_num());
    assert!(!v1.is_empty());
    assert_eq!(v1.unwrap_num(), 11);
    let v2 = Value::Pair { a: 3, b: 4 };
    assert_eq!(v2.try_unwrap_pair(), Ok((3, 4)));
    assert!(Value::Empty.try_unwrap_num().is_err());

    assert_eq!(<Hardfork as strum::EnumCount>::COUNT, 3);
    assert_eq!(<Hardfork as strum::VariantNames>::VARIANTS, &["genesis", "frontier", "homestead"]);
    assert_eq!(<Hardfork as strum::VariantArray>::VARIANTS.len(), 3);
    assert_eq!(Hardfork::from_repr(1), Some(Hardfork::Genesis));
    assert_eq!(Hardfork::from_repr(5), Some(Hardfork::Frontier));
    assert_eq!(Hardfork::from_repr(6), Some(Hardfork::Homestead));
    assert_eq!(Hardfork::from_repr(99), None);
    assert_eq!(strum::EnumProperty::get_str(&Hardfork::Genesis, "chain"), Some("alpha"));
    assert_eq!(strum::EnumProperty::get_int(&Hardfork::Frontier, "priority"), Some(20));
    assert_eq!(strum::EnumProperty::get_bool(&Hardfork::Genesis, "active"), Some(true));
    assert!(Hardfork::Homestead.is_homestead());

    let pp: PodPair = bytemuck::Zeroable::zeroed();
    assert_eq!(pp, PodPair { a: 0, b: 0 });
    assert_pod(pp);
    let wu: WrappedU32 = <WrappedU32 as bytemuck::TransparentWrapper<u32>>::wrap(77);
    assert_eq!(wu.0, 77);

    assert_zc::<WireHdr>();
    <WireHdr as zerocopy::KnownLayout>::pointer_to_metadata(core::ptr::null_mut());

    assert_zeroize_on_drop::<SecretKey>();
    let mut sk = SecretKey { material: [1, 2, 3, 4], public_id: 99 };
    zeroize::Zeroize::zeroize(&mut sk);
    assert_eq!(sk.material, [0, 0, 0, 0]);
    assert_eq!(sk.public_id, 99);

    assert_rlp_max::<SmallRlp>();
    assert_eq!(<SmallRlp as alloy_rlp::MaxEncodedLenAssoc>::LEN, 3);

    let cp = CompactPair { x: 12, y: 34 };
    let mut cbuf = Vec::new();
    let written = reth_codecs::Compact::to_compact(&cp, &mut cbuf);
    assert_eq!(written, 2);
    let (cp2, rem) = <CompactPair as reth_codecs::Compact>::from_compact(&cbuf, cbuf.len());
    assert_eq!(cp2, cp);
    assert!(rem.is_empty());

    assert!(ProtoStatus::is_valid(2));
    assert!(!ProtoStatus::is_valid(1));
    assert_eq!(ProtoStatus::Ready.as_str_name(), "READY");
    assert_eq!(ProtoStatus::from_str_name("READY"), Some(ProtoStatus::Ready));
    assert_eq!(i32::from(ProtoStatus::Ready), 2);
    assert_eq!(ProtoStatus::try_from(2), Ok(ProtoStatus::Ready));

    let pt = CfgPoint::new(3, 4);
    assert_eq!(pt, CfgPoint { x: 3, y: 4 });

    assert_eq!(make_value_42(), 42);
    let w = MyWidget {
        field_alpha_beta: 1,
        tag_HI: "ok",
        low_hello: 2,
    };
    assert_eq!(w.field_alpha_beta + w.low_hello, 3);
    assert_eq!(w.tag_HI, "ok");

    let raw_hex = hex!("0xdead_beef");
    assert_eq!(raw_hex, [0xde, 0xad, 0xbe, 0xef]);
    let addr = address!("f39Fd6e51aad88F6F4ce6aB8827279cffFb92266");
    assert_eq!(addr.0[0], 0xf3);
    assert_eq!(addr.0[19], 0x66);
    assert_eq!(address!(), Address::ZERO);
    let h = b256!("0x1000000000000000000000000000000000000000000000000000000000000001");
    assert_eq!(h.0[0], 0x10);
    assert_eq!(h.0[31], 0x01);
    let fb = fixed_bytes!("010203040506");
    assert_eq!(fb.0, [1, 2, 3, 4, 5, 6]);
    let bs = bytes!("0xCAFEBABE");
    assert_eq!(bs.0, vec![0xca, 0xfe, 0xba, 0xbe]);
    let u_a = uint!(10_U256 + 32_U256);
    assert_eq!(u_a.0, [42, 0, 0, 0]);
    let u_big = uint!(0x0000000000000001_0000000000000002_U256);
    assert_eq!(u_big.0, [2, 1, 0, 0]);
    let u_path = uint_with_path!([my_ruint] 123_U256);
    assert_eq!(u_path.0, [123, 0, 0, 0]);

    assert_eq!(StaticCallNotAllowed::SIGNATURE, "StaticCallNotAllowed()");
    assert_eq!(IERC20::transferCall::SIGNATURE, "transfer(address,uint256)");
    assert_eq!(IERC20::transferCall::SELECTOR, [0xa9, 0x05, 0x9c, 0xbb]);
    assert_eq!(Transfer::SIGNATURE, "Transfer(address,address,uint256)");
    assert_eq!(Transfer::SIGNATURE_HASH[0], 0xdd);
    assert_eq!(Transfer::SIGNATURE_HASH[1], 0xf2);
    assert_eq!(Transfer::SIGNATURE_HASH[2], 0x52);
    assert_eq!(Transfer::SIGNATURE_HASH[3], 0xad);
    assert_eq!(Transfer::SIGNATURE_HASH[31], 0xef);
    let permit = Permit {
        owner: addr,
        spender: Address::ZERO,
        value: uint!(100_U256),
    };
    assert_eq!(permit.value.0[0], 100);
    assert_eq!(Phase::Done as u8, 2);

    assert_eq!(instrumented_add(20, 22), 42);
    let pb = PinnedBox { val: 88 };
    assert_eq!(pb.ping(), 88);

    let _ = PhantomData::<NonNull<u8>>;
    println!("c57-s5-procmacros-ok");
}
