// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c57_s6_patch"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2 --target-dir out
// RUN: "%t.dir/out/debug/c57_s6_patch" | %FileCheck "%s" --check-prefix=INITIAL
// RUN: sed -i 's/x + 10/x + 20/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=PATCH1
// RUN: "%t.dir/out/debug/c57_s6_patch" | %FileCheck "%s" --check-prefix=EDITED1
// RUN: sed -i 's/compute(32)/compute(100)/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust run -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=EDITED2
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=WARM
// RUN: printf '\nfn extra() -> u32 { 7 }\n' >> "%t.dir/src/main.rs"
// RUN: sed -i 's/compute(100)/compute(100) + extra()/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust run -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=STRUCT
// RUN: sed -i 's/7/8/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust run -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=PATCH2
// RUN: printf '\n// comment only\n' >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 2 --target-dir out 2>&1 | %FileCheck "%s" --check-prefix=COMMENT
// RUN: "%t.dir/out/debug/c57_s6_patch" | %FileCheck "%s" --check-prefix=AFTERCOMMENT
// INITIAL: ans 42
// PATCH1: patched 1 fn(s) in-place
// EDITED1: ans 52
// EDITED2: patched 1 fn(s) in-place
// EDITED2: ans 120
// WARM: 1 cached, 0 compiled, 0 linked
// STRUCT: ans 127
// PATCH2: patched 1 fn(s) in-place
// PATCH2: ans 128
// COMMENT: patched 0 fn(s) in-place
// AFTERCOMMENT: ans 128

fn compute(x: u32) -> u32 {
    x + 10
}

fn main() {
    println!("ans {}", compute(32));
}
