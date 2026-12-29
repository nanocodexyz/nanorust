// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="smart_pointer_eq_hash"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/smart_pointer_eq_hash"

use std::collections::HashMap;
use std::hash::{BuildHasher, BuildHasherDefault, Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

#[derive(Default)]
struct Trace(u64);

impl Hasher for Trace {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0 * 256 + u64::from(byte);
        }
    }

    fn write_u8(&mut self, byte: u8) {
        assert!(byte == 255);
        self.0 = self.0 * 256 + 42;
    }
}

#[derive(PartialEq, Eq)]
struct File {
    bytes: Rc<Vec<u8>>,
}

fn main() {
    let a: Arc<str> = Arc::from("a\0é");
    let b: Arc<str> = Arc::from("a\0é");
    let c: Arc<str> = Arc::from("b\0é");
    let empty: Arc<str> = Arc::from("");
    assert!(a == b && a != c && a != empty);
    assert!(PartialEq::eq(&a, &b));
    let mut trace = Trace::default();
    a.hash(&mut trace);
    assert!(trace.finish() == 0x6100c3a92a);
    let mut other = Trace::default();
    Hash::hash(&b, &mut other);
    assert!(other.finish() == trace.finish());
    let build = BuildHasherDefault::<Trace>::default();
    assert!(build.hash_one(&a) == build.hash_one("a\0é"));
    assert!(build.hash_one(&empty) == 42);
    let mut map = HashMap::<Arc<str>, u32, BuildHasherDefault<Trace>>::default();
    assert!(map.insert(a, 1).is_none());
    assert!(map.insert(b, 2) == Some(1));
    assert!(map.insert(c, 3).is_none());
    assert!(map.len() == 2);

    let left = File { bytes: Rc::new(vec![0, 7, 255]) };
    let right = File { bytes: Rc::new(vec![0, 7, 255]) };
    let diff = File { bytes: Rc::new(vec![0, 8, 255]) };
    let short = Rc::new(vec![0u8, 7]);
    assert!(left == right && left != diff);
    assert!(left.bytes != short && left.bytes == right.bytes);
    assert!(PartialEq::eq(&left.bytes, &right.bytes));
    assert!(Rc::new(Vec::<u8>::new()) == Rc::new(Vec::<u8>::new()));
}
