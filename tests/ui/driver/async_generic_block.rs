// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/defer_lib/src"
// RUN: printf '[package]\nname="async_generic_block"\nversion="0.1.0"\nedition="2021"\n[dependencies]\ndefer_lib={path="defer_lib"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="defer_lib"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/defer_lib/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/defer_lib/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_MAX_THREADS=1 %nanorust build -j 1 --target-dir "%t.dir/one"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home4" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_MAX_THREADS=4 %nanorust build -j 4 --target-dir "%t.dir/four"
// RUN: cmp "%t.dir/one/native/debug/cache/"async_generic_block-*.o "%t.dir/four/native/debug/cache/"async_generic_block-*.o
// RUN: sed -i 's/defer::<u32>(n)/defer::<u32>(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub fn defer<T>(value: T) {
    let _pending = async move { value };
}

// client
pub fn submit(n: u32) {
    defer_lib::defer::<u32>(n);
    defer_lib::defer::<bool>(true);
    defer_lib::defer::<u8>(7);
    defer_lib::defer::<u64>(9);
}
