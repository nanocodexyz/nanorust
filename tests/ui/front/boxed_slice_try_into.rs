// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="boxed_slice_try_into"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/boxed_slice_try_into"
// RUN: sed 's/vec!\[7;/vec![7u8;/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected u16, found u8

fn table() -> Box<[u16; 9]> {
    vec![7; 9].into_boxed_slice().try_into().expect("table size")
}

fn main() {
    let values = table();
    assert!(values[0] == 7u16);
    assert!(values[8] == 7u16);
    let signed: Box<[i8; 3]> = vec![2; 3].into_boxed_slice().try_into().unwrap();
    assert!(signed[2] == 2i8);
}
