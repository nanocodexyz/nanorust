// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_item_inference"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_item_inference"
// RUN: sed 's/once((0, n))/once((0u32, n))/' "%t.dir/good.rs" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected (usize, usize), found (u32, usize)

fn sum(blocks: impl Iterator<Item = (usize, usize)>) -> usize {
    let mut total = 0usize;
    for (start, end) in blocks {
        let mut at = start;
        while at < end {
            total += at;
            at += 1;
        }
    }
    total
}

fn through(n: usize) -> usize {
    sum(std::iter::once((0, n)))
}

fn wide<I: Iterator<Item = u64>>(values: I) -> u64 {
    let mut total = 0u64;
    for value in values {
        total += value;
    }
    total
}

fn main() {
    assert_eq!(through(5), 10);
    assert_eq!(sum(std::iter::once((2, 5))), 9);
    assert_eq!(wide(std::iter::once(4294967297)), 4294967297u64);
}
