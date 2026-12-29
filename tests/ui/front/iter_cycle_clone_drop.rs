// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_cycle_clone_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_cycle_clone_drop"

use std::cell::Cell;

struct Probe<'a> {
    pos: u8,
    clones: &'a Cell<u32>,
    dropped: &'a Cell<u32>,
}

impl Clone for Probe<'_> {
    fn clone(&self) -> Self {
        self.clones.set(self.clones.get() + 1);
        Probe {
            pos: self.pos,
            clones: self.clones,
            dropped: self.dropped,
        }
    }
}

impl Drop for Probe<'_> {
    fn drop(&mut self) {
        self.dropped.set(self.dropped.get() + 1);
    }
}

impl Iterator for Probe<'_> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.pos >= 2 {
            return None;
        }
        self.pos += 1;
        Some(self.pos)
    }
}

fn main() {
    let count = Cell::new(0);
    let drops = Cell::new(0);
    {
        let mut it = Probe {
            pos: 0,
            clones: &count,
            dropped: &drops,
        }
        .cycle();
        assert_eq!(count.get(), 1);
        assert_eq!(it.next().unwrap(), 1);
        assert_eq!(it.next().unwrap(), 2);
        assert_eq!(count.get(), 1);
        assert_eq!(it.next().unwrap(), 1);
        assert_eq!(count.get(), 2);
        assert_eq!(drops.get(), 1);
    }
    assert_eq!(drops.get(), 3);
}
