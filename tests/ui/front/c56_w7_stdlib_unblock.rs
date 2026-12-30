// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w7_stdlib_unblock"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w7_stdlib_unblock"

use std::collections::BTreeMap;

fn main() {
    let mut map = BTreeMap::new();
    for i in 0..20 {
        map.insert(i, i * 10);
    }
    let right = map.split_off(&10);
    assert!(map.len() == 10);
    assert!(right.len() == 10);
    for i in 0..10 {
        assert!(*map.get(&i).unwrap() == i * 10);
    }
    for i in 10..20 {
        assert!(*right.get(&i).unwrap() == i * 10);
    }
    let mut m2: BTreeMap<String, u32> = BTreeMap::new();
    m2.insert("a".to_string(), 1);
    m2.insert("b".to_string(), 2);
    m2.insert("c".to_string(), 3);
    m2.insert("d".to_string(), 4);
    let r2 = m2.split_off(&"c".to_string());
    assert!(m2.len() == 2 && r2.len() == 2);
    assert!(*m2.get("a").unwrap() == 1);
    assert!(*r2.get("c").unwrap() == 3);
    assert!(*r2.get("d").unwrap() == 4);
    let mut empty: BTreeMap<i32, i32> = BTreeMap::new();
    let empty_right = empty.split_off(&0);
    assert!(empty.is_empty() && empty_right.is_empty());
    let mut all_left = BTreeMap::new();
    all_left.insert(1, 1);
    all_left.insert(2, 2);
    let big_right = all_left.split_off(&100);
    assert!(all_left.len() == 2 && big_right.is_empty());
    let mut all_right = BTreeMap::new();
    all_right.insert(10, 10);
    all_right.insert(20, 20);
    let taken = all_right.split_off(&0);
    assert!(all_right.is_empty() && taken.len() == 2);
    println!("SPLIT_OFF_OK");
}
