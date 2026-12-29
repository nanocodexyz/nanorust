// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="warm_edit"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cp -p "%t.dir/src/main.rs" "%t.dir/original"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir reused
// RUN: "%t.dir/reused/debug/warm_edit" | %FileCheck "%s" --check-prefix=INITIAL
// RUN: sed 's/33u32/44u32/' "%t.dir/original" > "%t.dir/src/main.rs"
// RUN: touch -r "%t.dir/original" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir reused
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/fresh" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir clean
// RUN: "%t.dir/clean/debug/warm_edit" > "%t.dir/expected"
// RUN: %FileCheck "%s" --check-prefix=EDITED < "%t.dir/expected"
// RUN: "%t.dir/reused/debug/warm_edit" > "%t.dir/actual"
// RUN: cmp "%t.dir/expected" "%t.dir/actual"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir reused 2>&1 | %FileCheck "%s" --check-prefix=WARM
// INITIAL: value 33
// EDITED: value 44
// WARM: 1 cached, 0 compiled, 0 linked

fn main() {
    println!("value {}", 33u32);
}
