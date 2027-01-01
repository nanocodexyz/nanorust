// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty" "%t.dir/support/src" "%t.dir/facade/src"
// RUN: printf '[package]\nname="mixed_imports"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nsupport={path="support"}\nfacade={path="facade"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="support"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/support/Cargo.toml"
// RUN: printf '[package]\nname="facade"\nversion="0.1.0"\nedition="2024"\n[dependencies]\ncommon={package="support",path="../support"}\n' > "%t.dir/facade/Cargo.toml"
// RUN: echo 'pub use common;' > "%t.dir/facade/src/lib.rs"
// RUN: sed -n '/^pub trait Width/,/^impl Size for u32/p' "%s" > "%t.dir/support/src/lib.rs"
// RUN: grep -v '^//' "%s" | sed '/^pub trait Width/,/^impl Size for u32/d' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --lib -j 2
// RUN: mv "%t.dir/src/lib.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2
// RUN: "%t.dir/target/debug/mixed_imports"

mod traits {
    pub trait Read<'a> {
        fn read(&'a self) -> u32;
    }
    pub trait Count {
        fn count(&self) -> u32;
    }
}

mod values {
    pub const SIZE: u32 = 40;
    pub fn offset() -> u32 {
        2
    }
}

pub use values::offset as Count;
pub use traits::{Count, Read};
pub use values::SIZE as Read;
pub use support::Count;

mod data {
    use crate::{Count, Read};

    pub struct Item;

    impl<'a> Read<'a> for Item {
        fn read(&'a self) -> u32 {
            Read
        }
    }

    mod nested {
        use super::*;

        impl Count for Item {
            fn count(&self) -> u32 {
                self.read() + Count()
            }
        }
    }
}

pub trait Width {
    const BYTES: u32;
}

pub trait Size: Width {}

pub trait Format {
    type Output: Size;
}

impl Width for u32 {
    const BYTES: u32 = 4;
}

#[macro_export]
macro_rules! Count {
    () => {
        42u32
    };
}

impl Size for u32 {}

use facade::common::{Format, Width};

impl Format for data::Item {
    type Output = u32;
}

fn bytes<T: Format>() -> u32 {
    <T as Format>::Output::BYTES
}

struct Code(u64);

impl Code {
    fn number(self) -> u64 {
        self.0
    }
}

struct Input<T>(T);

trait ReadAs<T> {
    fn get_as() -> T;
}

impl ReadAs<Code> for Input<u32> {
    fn get_as() -> Code {
        Code(42)
    }
}

impl ReadAs<u16> for Input<u64> {
    fn get_as() -> u16 {
        0
    }
}

fn read_number<T>() -> u64
where
    Input<T>: ReadAs<Code>,
{
    let output = Input::<T>::get_as();
    output.number()
}

impl From<Code> for u64 {
    fn from(code: Code) -> Self {
        code.0
    }
}

fn small(code: Code) -> bool {
    match code.into() {
        0 | 1 => true,
        _ => false,
    }
}

use core::time::Duration;

fn scale(d: Duration, factor: u32) -> (Option<Duration>, Option<Duration>) {
    (d.checked_mul(factor), d.checked_div(factor))
}

fn main() {
    use std::io::BufRead;
    let mut input: &[u8] = b"abc";
    assert!(BufRead::fill_buf(&mut input).unwrap().len() == 3);
    BufRead::consume(&mut input, 0);
    assert!(input[0] == b'a');
    BufRead::consume(&mut input, 2);
    assert!(BufRead::fill_buf(&mut input).unwrap()[0] == b'c');
    BufRead::consume(&mut input, 1);
    assert!(BufRead::fill_buf(&mut input).unwrap().is_empty());
    assert!(read_number::<u32>() == 42);
    let (product, quotient) = scale(Duration::new(1, 700_000_001), 3);
    let product = product.unwrap();
    let quotient = quotient.unwrap();
    assert!(product.as_secs() == 5 && product.subsec_nanos() == 100_000_003);
    assert!(quotient.as_secs() == 0 && quotient.subsec_nanos() == 566_666_667);
    let (zero, invalid) = scale(Duration::new(2, 10), 0);
    assert!(zero.unwrap().is_zero() && invalid.is_none());
    assert!(Duration::new(u64::MAX, 0).checked_mul(2).is_none());
    assert!(Duration::new(u64::MAX / 3, 500_000_000).checked_mul(3).is_none());
    assert!(small(Code(1)));
    assert!(!small(Code(4_294_967_297)));
    assert!(bytes::<data::Item>() == 4);
    assert!(data::Item.count() == Count!());
}
