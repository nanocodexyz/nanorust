// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="collect_option_item"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/collect_option_item"
// RUN: sed '/Some(1u8)/s/Option<Vec<_>>/Option<Vec<u32>>/' "%t.dir/good.rs" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=ELEMENT
// ELEMENT: mismatched types: expected {{.*}}u32{{.*}}, found {{.*}}u8

fn first_len<'a, I: Iterator<Item = Option<&'a str>>>(items: I) -> usize {
    let words = items.collect::<Option<Vec<_>>>().unwrap();
    words[0].len()
}

fn main() {
    let some = [Some(1u8), None].into_iter().collect::<Option<Vec<_>>>();
    assert!(some.is_none());
    assert_eq!(first_len([Some("rust"), Some("language")].into_iter()), 4);
}
