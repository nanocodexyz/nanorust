// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hashmap_extend_owned"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hashmap_extend_owned"

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

struct CountDrop<'a>(&'a Cell<u32>);

impl Drop for CountDrop<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn main() {
    let mut dst = HashMap::<u32, u128>::new();
    dst.insert(1, 9);
    let mut src = HashMap::<u32, u128>::new();
    for i in 0..20u32 {
        src.insert(i, 100 + i as u128);
    }
    dst.extend(src);
    assert!(dst.len() == 20);
    for i in 0..20u32 {
        assert!(dst.get(&i) == Some(&(100 + i as u128)));
    }
    let drops = Cell::new(0);
    {
        let mut a = HashMap::new();
        let mut b = HashMap::new();
        a.insert(1u32, CountDrop(&drops));
        b.insert(1u32, CountDrop(&drops));
        b.insert(2u32, CountDrop(&drops));
        a.extend(b);
        assert!(drops.get() == 1);
        assert!(a.len() == 2);
    }
    assert!(drops.get() == 3);

    let mut keys = HashSet::<u32>::new();
    keys.extend([1u32, 2, 1].iter());
    assert!(keys.len() == 2);
}
