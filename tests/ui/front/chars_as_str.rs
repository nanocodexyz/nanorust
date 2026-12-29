// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="chars_as_str"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/chars_as_str"

fn remaining(text: &str) -> &str {
    let mut chars = text.chars();
    assert!(chars.as_str() == text);
    assert!(chars.next() == Some('é'));
    let suffix = chars.as_str();
    assert!(chars.next_back() == Some('🦀'));
    assert!(suffix == "中🦀");
    let middle = chars.as_str();
    assert!(chars.next() == Some('中'));
    assert!(chars.as_str().is_empty());
    middle
}

fn main() {
    assert!("".chars().as_str() == "");
    assert!(remaining("é中🦀") == "中");
}
