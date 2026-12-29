// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_once"\nversion="0.1.0"\nedition="2024"\nbuild=false\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust check --standalone -j 1
// RUN: sed 's/chain(TAIL)/chain([1u32])/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust check --standalone -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::iter::once as first;

struct Entry(u32);

const TAIL: [&str; 2] = ["b", "c"];

fn main() {
    let mut total = 0u32;
    for name in std::iter::once("a").chain(TAIL) {
        let _: &str = name;
        total += 1;
    }
    let mut values = first(Entry(4));
    assert!(values.len() == 1);
    total += values.next_back().unwrap().0;
    assert!(values.next().is_none());
    for value in values.chain([Entry(8), Entry(16)]) {
        total += value.0;
    }
    for value in first(32u32).chain([]) {
        total += value;
    }
    for value in first(64u32) {
        total += value;
    }
    assert!(total == 127);
}
