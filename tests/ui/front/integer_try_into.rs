// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="integer_try_into"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/integer_try_into"

fn byte(n: u32) -> Option<u8> {
    n.try_into().ok()
}

fn word(n: u32) -> Option<u16> {
    0u16.checked_add(n.try_into().ok()?)
}

fn same(n: u32) -> Option<u32> {
    0u32.checked_add(n.try_into().ok()?)
}

fn main() {
    assert!(byte(0) == Some(0));
    assert!(byte(255) == Some(255));
    assert!(byte(256).is_none());
    assert!(word(65535) == Some(65535));
    assert!(word(65536).is_none());
    assert!(same(u32::MAX) == Some(u32::MAX));
    let negative: Result<u8, _> = (-1i32).try_into();
    let signed: Result<i8, _> = 128u32.try_into();
    let wider: Result<i64, _> = (-7i16).try_into();
    assert!(negative.is_err());
    assert!(signed.is_err());
    assert!(wider.unwrap() == -7);
    assert!(u16::try_from(65536u32).is_err());
}
