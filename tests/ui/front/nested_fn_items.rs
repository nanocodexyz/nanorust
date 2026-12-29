// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="nested_fn_items"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/nested_fn_items"
// RUN: sed 's/^    check_overflow(seconds, nanos)$/    check_overflow(seconds, nanos \/ PER_SECOND)/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::decode: Unsupported("unresolved name"

fn decode(seconds: u64, nanos: u32) -> Option<u64> {
    fn check_overflow(seconds: u64, nanos: u32) -> Option<u64> {
        static PER_SECOND: u32 = 1_000_000_000;
        seconds.checked_add((nanos / PER_SECOND) as u64)
    }
    check_overflow(seconds, nanos)
}

fn main() {
    assert_eq!(decode(7, 2_500_000_000), Some(9));
    assert_eq!(decode(u64::MAX, 1_000_000_000), None);
}
