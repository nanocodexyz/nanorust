// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hashmap_probe_wrap"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashmap_probe_wrap"

use std::collections::HashMap;

fn main() {
    let mut map = HashMap::<u32, u64>::new();
    for key in [1u32, 16, 19, 18, 3, 8, 15, 12, 17, 10, 13, 11, 14, 0, 5, 6, 2, 4, 7, 9] {
        map.insert(key, 100 + key as u64);
    }
    for i in 0..20u32 {
        assert!(map.get(&i) == Some(&(100 + i as u64)));
    }
}
