// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c52_front_derive_strum_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c52_front_derive_strum_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c52_front_derive_strum_bin" | FileCheck "%s"
// CHECK: c52-derive-strum-ok

pub mod strum {
    #[derive(Debug, PartialEq, Eq)]
    pub enum ParseError {
        VariantNotFound,
    }

    pub trait IntoEnumIterator: Sized {
        type Iterator: Iterator<Item = Self>
            + Clone
            + DoubleEndedIterator
            + ExactSizeIterator
            + core::iter::FusedIterator;
        fn iter() -> Self::Iterator;
    }
}

use core::str::FromStr;
use strum::IntoEnumIterator;

#[derive(Debug, Clone, PartialEq, Eq, strum::Display, strum::EnumString, strum::AsRefStr, strum::IntoStaticStr, strum::EnumIter)]
#[strum(serialize_all = "kebab-case")]
enum Color {
    BrightRed,
    #[strum(serialize = "g", to_string = "forest-green")]
    ForestGreen,
    #[strum(ascii_case_insensitive)]
    DeepBlue,
    #[strum(disabled)]
    Hidden,
}

#[derive(Debug, PartialEq, Eq, strum::EnumString)]
enum Fallback {
    Known,
    #[strum(default)]
    Other(String),
}

fn main() {
    assert_eq!(format!("{}", Color::BrightRed), "bright-red");
    assert_eq!(format!("{}", Color::ForestGreen), "forest-green");
    assert_eq!(Color::BrightRed.as_ref(), "bright-red");
    let s1: &'static str = Color::ForestGreen.into();
    assert_eq!(s1, "forest-green");
    let c_ref = &Color::DeepBlue;
    let s2: &'static str = c_ref.into();
    assert_eq!(s2, "deep-blue");

    assert_eq!(Color::from_str("bright-red"), Ok(Color::BrightRed));
    assert_eq!(Color::from_str("g"), Ok(Color::ForestGreen));
    assert_eq!(Color::from_str("forest-green"), Ok(Color::ForestGreen));
    assert_eq!(Color::from_str("DEEP-BLUE"), Ok(Color::DeepBlue));
    assert_eq!(Color::from_str("hidden"), Err(strum::ParseError::VariantNotFound));

    let mut it = Color::iter();
    assert_eq!(it.len(), 3);
    assert_eq!(it.next(), Some(Color::BrightRed));
    assert_eq!(it.next_back(), Some(Color::DeepBlue));
    assert_eq!(it.len(), 1);
    assert_eq!(it.next(), Some(Color::ForestGreen));
    assert_eq!(it.next(), None);

    assert_eq!(Fallback::from_str("Known"), Ok(Fallback::Known));
    assert_eq!(Fallback::from_str("custom"), Ok(Fallback::Other(String::from("custom"))));

    println!("c52-derive-strum-ok");
}
