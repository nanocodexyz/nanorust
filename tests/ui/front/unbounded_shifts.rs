// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home"
// RUN: printf '[package]\nname = "unbounded_shifts"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; cd "$(dirname "$(dirname "$(dirname "$1")")")"; env NANORUST_HOME="$2/home" NANORUST_SYSROOT="$(rustc --print sysroot)" NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/unbounded_shifts" | FileCheck "%s"
// CHECK: unbounded-shifts-ok

#[inline(never)]
fn opaque<T>(value: T) -> T {
    value
}

macro_rules! check_unsigned {
    ($ty:ty, $bits:expr) => {{
        let value: $ty = (0xdead_beef_cafe_babe_u64 as $ty) | 1;
        for shift in [0u32, $bits - 1, $bits, $bits + 1] {
            let value = opaque(value);
            let shift = opaque(shift);
            let right = if shift < $bits { value >> shift } else { 0 };
            let left = if shift < $bits { value.wrapping_shl(shift) } else { 0 };
            assert_eq!(value.unbounded_shr(shift), right, concat!(stringify!($ty), " shr"));
            assert_eq!(value.unbounded_shl(shift), left, concat!(stringify!($ty), " shl"));
        }
    }};
}

macro_rules! check_signed {
    ($ty:ty, $bits:expr) => {{
        for value in [-9 as $ty, <$ty>::MIN, <$ty>::MAX] {
            for shift in [0u32, $bits - 1, $bits, $bits + 1] {
                let value = opaque(value);
                let shift = opaque(shift);
                let right = if shift < $bits { value >> shift } else { value >> ($bits - 1) };
                let left = if shift < $bits { value.wrapping_shl(shift) } else { 0 };
                assert_eq!(value.unbounded_shr(shift), right, concat!(stringify!($ty), " shr"));
                assert_eq!(value.unbounded_shl(shift), left, concat!(stringify!($ty), " shl"));
            }
        }
    }};
}

fn main() {
    check_unsigned!(u8, 8);
    check_unsigned!(u16, 16);
    check_unsigned!(u32, 32);
    check_unsigned!(u64, 64);
    check_unsigned!(u128, 128);

    check_signed!(i8, 8);
    check_signed!(i16, 16);
    check_signed!(i32, 32);
    check_signed!(i64, 64);
    check_signed!(i128, 128);

    println!("unbounded-shifts-ok");
}
