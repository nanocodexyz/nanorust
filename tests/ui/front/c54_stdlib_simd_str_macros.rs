// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home"
// RUN: printf '[package]\nname = "c54_simd_str"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: printf 'macro_rules! root_macros { () => { macro_rules! tri_ok { ($e:expr) => { match $e { Ok(v) => v, Err(err) => return Err(err) } }; } pub mod child; }; }\n' > "%t/crate/src/root_macros.rs"
// RUN: printf 'pub fn add_checked(a: Result<u32, u32>, b: Result<u32, u32>) -> Result<u32, u32> { let x = tri_ok!(a); let y = tri_ok!(b); Ok(x + y) }\n' > "%t/crate/src/child.rs"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/c54_simd_str" | FileCheck "%s"
// CHECK: c54-stdlib-simd-str-macros-ok

#[macro_use]
mod root_macros;

root_macros!();

macro_rules! declare_bound_trait {
    (Bound: Sized $(+ $($supertrait:ident)::+)*) => {
        pub trait Bound: Sized $(+ $($supertrait)::+)* {
            fn tag() -> u32;
        }
    };
}

use core::fmt::Debug as FmtDebug;
declare_bound_trait!(Bound: Sized + FmtDebug);

#[derive(Debug)]
struct Marker;
impl Bound for Marker {
    fn tag() -> u32 {
        77
    }
}

#[cfg(target_arch = "x86_64")]
fn test_simd_intrinsics() {
    use core::arch::x86_64::{
        _mm_slli_si128, _mm_srli_si128, _mm_storeu_si128, _mm512_castsi512_si128,
        _mm512_extracti32x4_epi32, _mm512_setr_epi32,
    };
    unsafe {
        let wide = _mm512_setr_epi32(
            1, 2, 3, 4, 10, 20, 30, 40, 100, 200, 300, 400, 1000, 2000, 3000, 4000,
        );
        let mut out = [0i32; 4];
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm512_castsi512_si128(wide));
        assert!(out[0] == 1 && out[1] == 2 && out[2] == 3 && out[3] == 4);

        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<0>(wide));
        assert!(out[0] == 1 && out[1] == 2 && out[2] == 3 && out[3] == 4);
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<1>(wide));
        assert!(out[0] == 10 && out[1] == 20 && out[2] == 30 && out[3] == 40);
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<2>(wide));
        assert!(out[0] == 100 && out[1] == 200 && out[2] == 300 && out[3] == 400);
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm512_extracti32x4_epi32::<3>(wide));
        assert!(out[0] == 1000 && out[1] == 2000 && out[2] == 3000 && out[3] == 4000);

        let lane0 = _mm512_castsi512_si128(wide);
        let shifted_r4 = _mm_srli_si128::<4>(lane0);
        _mm_storeu_si128(out.as_mut_ptr().cast(), shifted_r4);
        assert!(out[0] == 2 && out[1] == 3 && out[2] == 4 && out[3] == 0);

        let shifted_r8 = _mm_srli_si128::<8>(lane0);
        _mm_storeu_si128(out.as_mut_ptr().cast(), shifted_r8);
        assert!(out[0] == 3 && out[1] == 4 && out[2] == 0 && out[3] == 0);

        let shifted_r16 = _mm_srli_si128::<16>(lane0);
        _mm_storeu_si128(out.as_mut_ptr().cast(), shifted_r16);
        assert!(out[0] == 0 && out[1] == 0 && out[2] == 0 && out[3] == 0);

        let shifted_l4 = _mm_slli_si128::<4>(lane0);
        _mm_storeu_si128(out.as_mut_ptr().cast(), shifted_l4);
        assert!(out[0] == 0 && out[1] == 1 && out[2] == 2 && out[3] == 3);
    }
}

fn test_str_replace_and_ascii() {
    let target = "x86_64-unknown-linux.gnu";
    let mut upper = target.replace(|c: char| c == '-' || c == '.', "_");
    assert_eq!(upper, "x86_64_unknown_linux_gnu");
    upper.make_ascii_uppercase();
    assert_eq!(upper, "X86_64_UNKNOWN_LINUX_GNU");
    upper.make_ascii_lowercase();
    assert_eq!(upper, "x86_64_unknown_linux_gnu");

    let rep2 = "a-b.c-d".replacen(|c: char| c == '-' || c == '.', "_", 2);
    assert_eq!(rep2, "a_b_c-d");

    let utf8_rep = "hé-llo.wörld".replace(|c: char| c == '-' || c == '.', "/");
    assert_eq!(utf8_rep, "hé/llo/wörld");

    let slice_pat: &[char] = &['-', '.'];
    assert_eq!("a-b.c".replace(slice_pat, ":"), "a:b:c");

    let mut bytes = *b"AbCd12";
    bytes.make_ascii_uppercase();
    assert_eq!(bytes.as_slice(), b"ABCD12".as_slice());
    bytes[0].make_ascii_lowercase();
    assert_eq!(bytes.as_slice(), b"aBCD12".as_slice());
}

fn test_var_error_eq() {
    use std::env::VarError;
    use std::ffi::OsString;
    let np1 = VarError::NotPresent;
    let np2 = VarError::NotPresent;
    let nu1 = VarError::NotUnicode(OsString::from("bad"));
    let nu2 = VarError::NotUnicode(OsString::from("bad"));
    let nu3 = VarError::NotUnicode(OsString::from("other"));
    assert!(np1 == np2);
    assert!(nu1 == nu2);
    assert!(nu1 != nu3);
    assert!(np1 != nu1);
    assert!(core::cmp::PartialEq::eq(&np1, &np2));
    let missing = std::env::var("C54_DEFINITELY_UNSET_ENV_VAR_XYZ");
    assert!(missing.as_deref() != Ok("windows"));
    assert!(missing.as_deref() == Err(&VarError::NotPresent));
}

fn main() {
    #[cfg(target_arch = "x86_64")]
    test_simd_intrinsics();
    test_str_replace_and_ascii();
    test_var_error_eq();
    assert!(child::add_checked(Ok(20), Ok(22)) == Ok(42));
    assert!(child::add_checked(Err(9), Ok(1)) == Err(9));
    assert_eq!(Marker::tag(), 77);
    println!("c54-stdlib-simd-str-macros-ok");
}
