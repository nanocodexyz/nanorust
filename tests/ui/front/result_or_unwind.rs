// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="result_or_unwind"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/result_or_unwind"

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

struct Guard<'a>(u32, &'a Cell<u32>);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
        if self.0 == 2 {
            panic!("discarded value");
        }
    }
}

fn check(success: bool) {
    let trace = Cell::new(0);
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let first = if success { Ok(Guard(1, &trace)) } else { Err(Guard(2, &trace)) };
        let other: Result<Guard, Guard> = if success { Err(Guard(2, &trace)) } else { Ok(Guard(1, &trace)) };
        let _selected = first.or(other);
    }));
    assert!(caught.is_err());
    assert_eq!(trace.get(), 2);
}

fn main() {
    check(true);
    check(false);
}
