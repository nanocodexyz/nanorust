// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="local_const_pattern"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sh -c '"$(dirname "$1")/nanorust-front" ir "$2"' _ "%nanorust" "%t.dir/good.rs" | %FileCheck "%s" --check-prefix=IR
// IR-LABEL: "crate::classify"
// IR: switch {{.*}}65: block{{[0-9]+}}, 82: [[PAIR:block[0-9]+]], 83: [[PAIR]]
// IR-LABEL: "crate::borrowed"
// IR: [[VALUE:v[0-9]+]] = iconst.i8 69
// IR: icmp eq {{.*}}, [[VALUE]]
// RUN: sed 's/match \*input/match input/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=BORROW
// BORROW: ::borrowed: Type("mismatched types: expected &u8, found u8"
// RUN: sed 's/code: u8/code: u16/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=TYPE
// TYPE: mismatched types: expected u16, found u8
// RUN: sed 's/const START: u8 = BASE | 1;/static START: u8 = 65;/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=STATIC
// STATIC: ::classify: Unsupported("constant pattern"

mod flags {
    pub const HIGH: u8 = 64;
    pub const EXTRA: u8 = 16;
}

pub fn classify(code: u8) -> u8 {
    use flags::{EXTRA, HIGH as BASE};

    const START: u8 = BASE | 1;
    #[allow(dead_code)]
    const END: u8 = BASE | EXTRA | 2;
    const BOTH: u8 = END | 1;
    match code {
        START => 1,
        END | BOTH => 2,
        6 => 3,
        _ => 0,
    }
}

pub fn borrowed(input: &u8) -> bool {
    use flags::HIGH;
    const SPECIAL: u8 = HIGH | 5;
    match *input {
        SPECIAL => true,
        _ => false,
    }
}

pub fn label(input: &str) -> bool {
    const NAME: &str = "ready";
    match input {
        NAME => true,
        _ => false,
    }
}
