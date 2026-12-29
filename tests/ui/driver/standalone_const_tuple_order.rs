// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tuple-order"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust build --standalone -j 1
// RUN: "%t.dir/target/debug/tuple-order"

const LIMIT: (u32, u32) = (25, 9);

fn earlier(version: Option<(u32, u32)>) -> bool {
    match version {
        Some(v) if v < LIMIT => true,
        _ => false,
    }
}

fn main() {
    assert!(earlier(Some((24, 99))));
    assert!(earlier(Some((25, 8))));
    assert!(!earlier(Some((25, 9))));
    assert!(!earlier(Some((26, 0))));
    assert!(!earlier(None));
    assert!(LIMIT <= (25, 9));
    assert!(LIMIT >= (25, 9));
    assert!(LIMIT == (25, 9));
    assert!(LIMIT != (25, 8));
    assert!((1u8, (-1i32, false), 0u64) > (1, (-2, true), 99));
    assert!((0, f64::NAN) < (1, 0.0));
    assert!(!((f64::NAN, 1) < (0.0, 2)));
    assert!(!((f64::NAN, 1) >= (0.0, 0)));
}
