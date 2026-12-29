// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hashmap_borrowed_str"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashmap_borrowed_str"

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

#[derive(Default)]
struct Collide(u64);

impl Hasher for Collide {
    fn write(&mut self, bytes: &[u8]) {
        self.0 = self.0.wrapping_add(bytes.len() as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

fn main() {
    let mut map: HashMap<Arc<str>, Vec<u8>, BuildHasherDefault<Collide>> = HashMap::default();
    let a: Arc<str> = Arc::from("a\0é");
    let b: Arc<str> = Arc::from("b\0é");
    map.entry(a.clone()).or_default().push(1);
    map.entry(b.clone()).or_default().push(2);
    map.entry(Arc::from("a\0é")).or_default().push(3);
    assert!(map.contains_key("b\0é"));
    assert!(!map.contains_key("c\0é"));
    assert!(map.get("a\0é").unwrap().len() == 2);
    map.get_mut("b\0é").unwrap().push(4);
    assert!(map.get(&b).unwrap()[1] == 4);
    assert!(map.remove(&a).unwrap()[1] == 3);
    assert!(!map.contains_key("a\0é"));
    assert!(map.remove("b\0é").unwrap()[0] == 2);
    assert!(map.is_empty());
}
