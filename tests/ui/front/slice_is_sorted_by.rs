// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="slice_is_sorted_by"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/slice_is_sorted_by"

fn sorted(rows: &[(String, [u8; 32])]) -> bool {
    rows.is_sorted_by(|left, right| left.0 < right.0)
}

fn descending(left: &u32, right: &u32) -> bool {
    left > right
}

fn main() {
    let a = (String::from("a"), [1u8; 32]);
    let b = (String::from("b"), [2u8; 32]);
    assert!(sorted(&[]));
    assert!(sorted(&[a, b]));
    assert!(!sorted(&[(String::from("a"), [1u8; 32]), (String::from("a"), [2u8; 32])]));
    let mut calls = 0;
    assert!([1u32].is_sorted_by(|_, _| { calls += 1; false }));
    assert!(calls == 0);
    assert!(![1u32, 2, 2, 9].is_sorted_by(|a, b| {
        calls += 1;
        a < b
    }));
    assert!(calls == 2);
    assert!([3u32, 2, 1].is_sorted_by(descending));
    let compare: fn(&u32, &u32) -> bool = descending;
    assert!(![3u32, 1, 2].is_sorted_by(compare));
    assert!([(); 4].is_sorted_by(|_, _| { calls += 1; true }));
    assert!(calls == 5);
}
