// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="check_zip_item"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/check_zip_item"
// RUN: sed 's/Item = u8/Item = u16/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=CALL
// CALL: mismatched types: expected u16, found u8
// RUN: sed 's/8u8, 21/8u16, 21/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected u8, found u16

fn fill(dst: &mut [u8], data: impl Iterator<Item = u8>) -> usize {
    let mut written = 0;
    for (d, b) in dst.iter_mut().zip(data) {
        *d = b;
        written += 1;
    }
    written
}

fn main() {
    let mut dst = [0u8; 3];
    let input = [8u8, 21];
    assert!(fill(&mut dst, input.iter().copied()) == 2);
    assert!(dst[0] == 8 && dst[1] == 21 && dst[2] == 0);
}
