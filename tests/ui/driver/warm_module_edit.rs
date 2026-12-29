// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="warm_module"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: echo 'pub fn value() -> u32 { 10 }' > "%t.dir/src/first.rs"
// RUN: echo 'pub fn value() -> u32 { 20 }' > "%t.dir/src/last.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/warm_module" | %FileCheck "%s" --check-prefix=INITIAL
// RUN: cp -p "%t.dir/src/last.rs" "%t.dir/saved"
// RUN: sed 's/20/21/' "%t.dir/saved" > "%t.dir/src/last.rs" && touch -r "%t.dir/saved" "%t.dir/src/last.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/warm_module" | %FileCheck "%s" --check-prefix=PRESERVED
// RUN: echo 'pub fn value() -> u32 { 100 }' > "%t.dir/src/first.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/warm_module" | %FileCheck "%s" --check-prefix=RESIZED
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=WARM
// INITIAL: value 30
// PRESERVED: value 31
// RESIZED: value 121
// WARM: 1 cached, 0 compiled, 0 linked

mod first;
mod last;

fn main() {
    println!("value {}", first::value() + last::value());
}
