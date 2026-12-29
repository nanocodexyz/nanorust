// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_collect_result_unwind"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/iter_collect_result_unwind"

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

struct Guard<'a>(u32, &'a Cell<u32>, u32);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
        if self.0 == self.2 {
            panic!("guard");
        }
    }
}

struct Source<'a> {
    owner: Guard<'a>,
    count: u32,
}

impl<'a> Iterator for Source<'a> {
    type Item = Result<Guard<'a>, Guard<'a>>;

    fn next(&mut self) -> Option<Self::Item> {
        self.count += 1;
        if self.count == 1 {
            Some(Ok(Guard(1, self.owner.1, self.owner.2)))
        } else if self.owner.2 == 0 {
            panic!("next");
        } else {
            Some(Err(Guard(8, self.owner.1, self.owner.2)))
        }
    }
}

fn check(fail: u32) {
    let trace = Cell::new(0);
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let input = Source { owner: Guard(9, &trace, fail), count: 0 };
        let _result = input.collect::<Result<Vec<_>, _>>();
    }));
    assert!(caught.is_err());
    assert_eq!(trace.get(), if fail == 9 { 918 } else { 91 });
}

fn main() {
    check(0);
    check(1);
    check(9);
}
