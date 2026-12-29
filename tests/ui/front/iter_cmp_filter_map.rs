// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_cmp_filter_map"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_cmp_filter_map"

use std::cmp::Ordering;

fn compare<K: Ord>(x: &[i32], y: &[i32], key: impl Fn(&i32) -> Option<K>) -> Ordering {
    x.iter().filter_map(&key).cmp(y.iter().filter_map(&key))
}

fn main() {
    let skip = 0;
    let key = |n: &i32| (*n != skip).then_some(*n);
    assert_eq!(compare(&[0, 3, 0], &[3], key), Ordering::Equal);
    assert_eq!(compare(&[3, -1], &[3, 2], key), Ordering::Less);
    assert_eq!(compare(&[1, 0, 2], &[1], key), Ordering::Greater);
    assert_eq!(compare(&[0], &[1], key), Ordering::Less);
    let bias = 4;
    assert_eq!(
        compare(&[1, 2], &[1, 3], |n| Some((bias, -*n))),
        Ordering::Greater
    );
}
