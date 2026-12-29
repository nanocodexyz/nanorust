// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/clock_lib/src"
// RUN: printf '[package]\nname="async_opaque_drop"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nclock_lib={path="clock_lib"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="clock_lib"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/clock_lib/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/clock_lib/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: nm -g "%t.dir"/target/native/debug/cache/async_opaque_drop-*.o "%t.dir"/target/native/debug/cache/clock_lib-*.o | %FileCheck "%s" --check-prefix=SYMBOL
// SYMBOL: U [[DROP:clock_lib::timer::__async_block_[0-9]+_poll_drop]]
// SYMBOL: T [[DROP]]
// RUN: sed -i 's/clock_lib::timer(n)/clock_lib::timer(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::future::Future;

struct Guard(u64);

impl Drop for Guard {
    fn drop(&mut self) {
        self.0 = 0;
    }
}

pub fn timer(n: u64) -> impl Future<Output = u64> {
    let guard = Guard(n);
    async move {
        std::future::ready(()).await;
        let result = guard.0;
        drop(guard);
        result
    }
}

// client
pub async fn direct(n: u64) -> u64 {
    clock_lib::timer(n).await
}

pub fn cancel(n: u64) {
    drop(clock_lib::timer(n));
}
