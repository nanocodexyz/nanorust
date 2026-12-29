// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_eq_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_eq_drop"

use std::cell::Cell;

struct Probe<'a>(u32, &'a Cell<u32>);

impl PartialEq for Probe<'_> {
    fn eq(&self, rhs: &Self) -> bool {
        self.0 % 10 == rhs.0 % 10
    }
}

impl Drop for Probe<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() + 1);
    }
}

fn main() {
    let count = Cell::new(0);
    let list = vec![Probe(1, &count), Probe(2, &count), Probe(3, &count)];
    assert!(list.into_iter().ne([Probe(11, &count), Probe(7, &count), Probe(9, &count)]));
    assert_eq!(count.get(), 6);
    assert!([Probe(1, &count)].into_iter().eq(Some(Probe(11, &count))));
    assert_eq!(count.get(), 8);
    assert!([Probe(2, &count)].into_iter().ne(None::<Probe>));
    assert_eq!(count.get(), 9);
}
