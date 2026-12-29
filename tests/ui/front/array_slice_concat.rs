// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="array_slice_concat"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/prefix(bytes: .\[u8\])/prefix(bytes: \&[u16])/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: echo 'pub fn fixed(s: &[u8]) { let _: [&[u8; 1]; 2] = [b"a", s]; }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: echo 'pub fn lengths() { let _ = [b"a", b"bb"]; }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub fn prefix(bytes: &[u8]) -> Vec<u8> {
    [b"+", bytes].concat()
}

pub fn suffix(bytes: &[u8]) -> Vec<u8> {
    [bytes, b"-"].concat()
}

pub fn borrowed(bytes: &[u8]) -> usize {
    length(&[b"a", b"b", bytes].concat())
}

fn length(bytes: &[u8]) -> usize {
    bytes.len()
}

pub fn words(input: &[u16]) -> Vec<u16> {
    let head = [5u16, 8u16];
    let parts = [&head, input, &head];
    parts.concat()
}
