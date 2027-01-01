// RUN: rm -rf "%t" && mkdir -p "%t/src" "%t/model/src"
// RUN: printf '[package]\nname="model"\nversion="0.1.0"\nedition="2024"\n' > "%t/model/Cargo.toml"
// RUN: printf '[package]\nname="app"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nmodel={path="model"}\n' > "%t/Cargo.toml"
// RUN: sed -n '/^pub mod detail/,/^\/\/ app-lib/p' "%s" > "%t/model/src/lib.rs"
// RUN: sed -n '/^\/\/ app-lib/,/^\/\/ app-bin/p' "%s" > "%t/src/lib.rs"
// RUN: sed -n '/^\/\/ app-bin/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --lib --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin app --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%t/out/debug/app" | %FileCheck "%s"
// CHECK: 22:7:3:23:6:3
// CHECK-NEXT: 4:10:2055

pub mod detail {
    pub trait Codec { type Size: Size; }
    pub trait Size { type Repr<T>; }
    pub struct Bytes<N: Size>(pub N::Repr<u8>);
    impl<N: Size> Bytes<N> {
        pub fn split<T: Size>(&self) -> usize { core::mem::size_of::<T::Repr<u8>>() }
    }
    pub type Encoded<T> = Bytes<<T as Codec>::Size>;
    pub struct Four;
    impl Size for Four { type Repr<T> = [T; 4]; }
    pub trait Join<R> { type Output: Size; }
    pub struct Empty<P>(pub P);
    pub struct Tag;
    impl<P, N: Size> Join<N> for Empty<P> { type Output = N; }
    impl<P> Join<Tag> for Empty<P> { type Output = Four; }
    pub type Joined<A, B> = <A as Join<B>>::Output;
}
#[macro_export]
macro_rules! impl_check {
    ($name:ident, $ty:ty) => {
        pub fn $name(data: &$crate::detail::Encoded<$ty>) -> usize {
            use $crate::detail::Codec;
            data.split::<<$ty as Codec>::Size>()
        }
    };
}

pub struct Counter<const LIMIT: usize>(usize);

impl<const LIMIT: usize> core::fmt::Write for Counter<LIMIT> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.0 += text.len();
        if self.0 > LIMIT { Err(core::fmt::Error) } else { Ok(()) }
    }
}

pub fn count<const LIMIT: usize>(n: u32) -> usize {
    use core::fmt::Write;
    let mut counter = Counter::<LIMIT>(0);
    write!(counter, "id={}", n).unwrap();
    counter.0
}

pub struct SizeOf<const B: usize>;
impl<const B: usize> SizeOf<B> { pub const WIDTH: usize = B; }
pub type Big = SizeOf<24>;

// app-lib
use model::detail::{Bytes, Empty, Joined, Tag};
pub struct Core<T, const P: u8>(pub T);
impl<T, const P: u8> model::detail::Codec for Core<T, P> { type Size = model::detail::Four; }
const PAD: u8 = 6;
model::impl_check!(decode, Core<u32, PAD>);
pub fn encode(data: Bytes<Joined<Empty<u16>, Tag>>) -> Bytes<Joined<Empty<u16>, Tag>> { data }

pub const SPAN: usize = <model::Big>::WIDTH / 8;
pub fn span() -> usize { SPAN }

pub fn width(n: u32) -> usize { model::count::<16>(n) }

pub fn prefix(data: &[u8; 4]) -> u16 {
    unsafe { core::mem::transmute_copy(data) }
}

#[derive(IntoIterator)]
pub struct Packet(pub Block<3>);

#[derive(IntoIterator)]
pub struct Block<const N: usize>(#[into_iterator(owned, ref, ref_mut)] pub [u8; N]);

pub fn paired(mut left: Block<3>, right: &Block<3>) -> u8 {
    core::iter::zip(&mut left, right).for_each(|(a, b)| *a += *b);
    left.0[2]
}

pub struct Table<const N: usize>(pub [u8; N]);

const fn fill<const N: usize>() -> Table<N> {
    Table([7u8; N])
}

impl<const N: usize> Table<N> {
    const DEFAULT: Self = fill();
}

pub fn at() -> u8 { Table::<4>::DEFAULT.0[2] }

pub trait Radix {
    const BASE: u64;
    const MAX: u64 = top(Self::BASE);
    const WIDTH: usize = Self::MAX.ilog(Self::BASE) as _;
}

const fn top(n: u64) -> u64 {
    match n {
        10 => 1000,
        _ => 1,
    }
}

pub struct Decimal;
impl Radix for Decimal { const BASE: u64 = 10; }
pub fn digits() -> usize { Decimal::WIDTH }

pub struct View {
    ptr: *const u8,
}
unsafe impl Sync for View {}

const fn view(bytes: &'static [u8]) -> View {
    View { ptr: bytes.as_ptr() }
}

static VIEW: View = view(&[17, 23]);

pub fn second() -> u8 {
    unsafe { *VIEW.ptr.add(1) }
}

// app-bin
use app::{Block, at, decode, digits, encode, paired, prefix, second, span, width};
use model::detail::{Bytes, Four};
fn main() {
    let n = paired(Block([3, 4, 5]), &Block([10, 13, 17]));
    println!("{}:{}:{}:{}:{}:{}", n, at(), digits(), second(), width(123), span());
    let input = Bytes::<Four>([7u8, 8, 9, 10]);
    let bytes = encode(input);
    println!("{}:{}:{}", decode(&bytes), bytes.0[3], u16::from_le(prefix(&bytes.0)));
}
