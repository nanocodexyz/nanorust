// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="check_param_ref"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/check_param_ref"
// RUN: sed 's/: \&mut (Vec/: \& (Vec/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cannot borrow through a shared reference as mutable

fn append((keys, values): &mut (Vec<u32>, Vec<u32>), key: u32) {
    keys.push(key);
    values.push(key + 1);
}

fn read((keys, values): &(Vec<u32>, Vec<u32>)) -> u32 {
    keys[0] + values[0]
}

fn main() {
    let mut pair = (Vec::new(), Vec::new());
    append(&mut pair, 20);
    assert!(read(&pair) == 41);
    assert!(pair.0.len() == 1 && pair.1[0] == 21);
}
