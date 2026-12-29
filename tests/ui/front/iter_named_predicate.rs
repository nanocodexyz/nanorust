// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_named_predicate"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_named_predicate"

fn select(items: &[u32], threshold: u32) -> Vec<u32> {
    let keep = |v: &&u32| **v > threshold;
    items.iter().filter(keep).map(|v| *v + 1).collect::<Vec<_>>()
}

fn main() {
    let result = select(&[1, 5, 2, 4], 2);
    assert!(result.len() == 2 && result[0] == 6 && result[1] == 5);
    assert!(select(&[0, 1], 3).is_empty());
}
