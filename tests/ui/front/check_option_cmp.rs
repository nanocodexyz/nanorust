// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="check_option_cmp"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/check_option_cmp"
// RUN: sed 's/Some(5u64)/Some(5u32)/;s/Some(4) !=/Some(4u64) !=/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected u64, found u32

fn position(input: &[u32], i: usize) -> Option<usize> {
    let next = |k: usize| input.get(i + k).copied();
    [0x304, 0x301, 0x30c, 0x300].iter().position(|m| Some(*m) == next(1))
}

fn main() {
    let input = [0u32, 0x30c];
    assert!(position(&input, 0) == Some(2));
    assert!(position(&input, 1).is_none());
    assert!(Some(4) != Some(5u64));
}
