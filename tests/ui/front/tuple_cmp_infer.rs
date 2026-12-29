// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tuple_cmp_infer"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tuple_cmp_infer"

fn below(ver: (u64, u64, u64), major: u64, minor: Option<u64>) -> bool {
    let hi = match minor {
        None => (major + 1, 0, 0),
        Some(m) => (major, m + 1, 0),
    };
    ver < hi
}

fn main() {
    assert!(below((2, 4, u64::MAX), 2, Some(4)));
    assert!(!below((2, 5, 0), 2, Some(4)));
    assert!(below((2, 0, 0), 2, None));
    assert!(!below((3, 0, 1), 2, None));
    let low = (0, -1);
    let point = (0u16, -1i64);
    assert!(low <= point && low == point);
    let high = (0, 1);
    assert!(high > point && high != point);
}
