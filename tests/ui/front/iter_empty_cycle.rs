// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_empty_cycle"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_empty_cycle"

fn count_pairs(mut pairs: impl Iterator<Item = (u32, u32)>) -> u32 {
    let mut total = 0;
    while let Some((a, b)) = pairs.next() {
        total += a + b;
    }
    total
}

fn fill(unit: &[u8], n: usize) -> Vec<u8> {
    unit.iter().copied().cycle().take(n).collect()
}

fn main() {
    assert_eq!(count_pairs(core::iter::empty()), 0);
    let mut empty = std::iter::empty::<String>();
    assert_eq!(empty.len(), 0);
    let (lo, hi) = empty.size_hint();
    assert_eq!(lo, 0);
    assert_eq!(hi.unwrap(), 0);
    assert!(empty.next().is_none());
    assert!(empty.next_back().is_none());
    let mut cycled = empty.cycle();
    assert!(cycled.next().is_none());
    assert!(cycled.next().is_none());
    assert!(fill(&[], 3).is_empty());
    assert!(fill(&[1, 2], 0).is_empty());
    let repeated = fill(&[9, 3, 5], 8);
    assert_eq!(repeated.len(), 8);
    let expected = [9u8, 3, 5, 9, 3, 5, 9, 3];
    for i in 0..8 {
        assert_eq!(repeated[i], expected[i]);
    }
    let mut part = 1i32..4;
    assert_eq!(part.next(), Some(1));
    let mut cycle = part.cycle();
    assert_eq!(cycle.next(), Some(2));
    assert_eq!(cycle.next(), Some(3));
    assert_eq!(cycle.next(), Some(2));
    let mut owned = vec![String::from("a"), String::from("bc")].into_iter().cycle();
    let mut first = owned.next().unwrap();
    first.push('z');
    assert_eq!(owned.next().unwrap(), "bc");
    assert_eq!(owned.next().unwrap(), "a");
    assert_eq!(owned.next().unwrap(), "bc");
    assert_eq!(owned.next().unwrap(), "a");
    assert_eq!(first, "az");
}
