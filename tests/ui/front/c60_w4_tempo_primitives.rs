// RUN: rm -rf "%t" && mkdir -p "%t/src/gen" "%t/src/nested" "%t/dep/src"
// RUN: printf '[package]\nname="defaults"\nversion="0.1.0"\nedition="2021"\n' > "%t/dep/Cargo.toml"
// RUN: printf '[package]\nname="comparison"\nversion="0.1.0"\nedition="2021"\n[dependencies]\ndefaults={path="dep"}\n' > "%t/Cargo.toml"
// RUN: printf 'pub trait Compare<Rhs = Self> { fn compare(&self, other: &Rhs) -> bool; }\n' > "%t/dep/src/lib.rs"
// RUN: printf '#[macro_use] mod options;\npub mod nested;\n' > "%t/src/lib.rs"
// RUN: printf '#[macro_use] #[path = "gen/width.rs"] mod selected;\n' > "%t/src/options.rs"
// RUN: printf '#[cfg(all())] #[macro_use] mod active { macro_rules! select { ({$($t:tt)*}) => { $($t)* }; } }\n#[cfg(any())] #[macro_use] mod inactive { macro_rules! select { ({$($t:tt)*}) => {}; } }\n' > "%t/src/gen/width.rs"
// RUN: printf 'pub struct Counter(pub u64);\n' > "%t/src/nested/count.rs"
// RUN: sed '/^fn main/,$d' "%s" | grep -v '^//' > "%t/src/nested/mod.rs"
// RUN: sed -n '/^fn main/,$p' "%s" > "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/Cargo.toml" --lib --target-dir "%t/out" -j 2
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/Cargo.toml" --bin comparison --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/comparison"
// RUN: sed -i 's/left.compare(right)/left.compare(\&false)/' "%t/src/nested/mod.rs"
// RUN: not env PATH=/usr/bin:/bin "%nanorust" build --manifest-path "%t/Cargo.toml" --lib --target-dir "%t/bad" -j 2 2>&1 | %FileCheck "%s"
// CHECK: crate::nested::external: Type("mismatched types: expected &P0, found &bool

use core::cmp::Ordering;
use defaults::Compare;

select!({
    mod count;
    type Word = u64;
});

pub fn count(word: Word) -> count::Counter {
    count::Counter(word)
}

pub fn same<T: PartialOrd + ?Sized>(left: &T, right: &T) -> Option<Ordering> {
    left.partial_cmp(right)
}

pub fn different<T: PartialOrd<U>, U>(left: &T, right: &U) -> Option<Ordering> {
    left.partial_cmp(right)
}

pub fn external<T: Compare>(left: &T, right: &T) -> bool {
    left.compare(right)
}

const WIDTH: usize = 3;
pub struct Buffer<const N: usize = WIDTH>([u8; N]);

impl Buffer {
    pub const SIZE: usize = WIDTH;
}

pub fn buffer(data: [u8; Buffer::SIZE]) -> Buffer {
    Buffer(data)
}

fn main() {
    let mut words = [5u16, 10, 20, 40];
    let (lo, hi) = unsafe { words.split_at_unchecked(1) };
    assert_eq!(lo.len(), 1);
    assert_eq!(hi.len(), 3);
    assert_eq!(hi[0], 10);
    let (a, b) = unsafe { words.split_at_mut_unchecked(2) };
    a[1] += b[0];
    b[1] = a[0];
    assert_eq!(words[1], 30);
    assert_eq!(words[3], 5);
    let tail = words.as_mut_ptr().wrapping_offset(3);
    unsafe { *tail.wrapping_offset(-1) = 11; }
    assert_eq!(words[2], 11);
    let min = core::num::NonZeroI8::new(i8::MIN).unwrap();
    assert_eq!(min.wrapping_neg().get(), i8::MIN);
    let n = core::num::NonZeroI64::new(7).unwrap();
    assert_eq!(n.wrapping_neg().get(), -7);
    let bytes = [1u8, 2, 3];
    assert_eq!(unsafe { bytes.split_at_unchecked(3) }.1.len(), 0);
    let zst = [(); 3];
    assert_eq!(unsafe { zst.split_at_unchecked(1) }.1.len(), 2);
}
