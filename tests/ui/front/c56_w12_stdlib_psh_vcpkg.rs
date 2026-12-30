// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c56_w12_stdlib_psh_vcpkg"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1

use std::collections::{BTreeMap, HashMap};

pub fn btree_box_slice_get() -> Option<i32> {
    let mut m: BTreeMap<Box<[u8]>, i32> = BTreeMap::new();
    m.insert(Box::from(&b"hello"[..]), 42);
    m.get(&b"hello"[..]).copied()
}

pub fn escape_ascii_byte(b: u8) -> usize {
    b.escape_ascii().count()
}

pub fn hashmap_from_array() -> HashMap<&'static str, i32> {
    HashMap::from([("a", 1), ("b", 2), ("c", 3)])
}

pub fn once_cell_set() -> bool {
    let cell = std::cell::OnceCell::new();
    cell.set(42).is_ok()
}

pub fn box_str_to_string(b: Box<str>) -> String {
    String::from(b)
}
