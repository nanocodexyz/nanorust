// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_repeat_table"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_repeat_table"
// RUN: sed 's/table\[0\] += 1/table[LEN] += 1/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: static initializer

const LEN: usize = 8192;

static TABLE: [u8; LEN] = {
    let mut table = [7u8; LEN];
    let last = table[LEN - 1];
    table[0] += 1;
    let mut i = 1;
    while i < LEN {
        table[i] = (i % 251) as u8;
        i += 1;
    }
    table[LEN - 1] = last;
    table
};

fn main() {
    assert!(TABLE[0] == 8);
    assert!(TABLE[4096] == 80);
    assert!(TABLE[8190] == 158);
    assert!(TABLE[8191] == 7);
}
