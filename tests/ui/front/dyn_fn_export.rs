// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/callback/src"
// RUN: printf '[package]\nname="dyn_fn_export"\nversion="0.1.0"\nedition="2024"\n[dependencies]\ncallback={path="callback"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="callback"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/callback/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/callback/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/dyn_fn_export"
// RUN: sed 's/ -> usize + Sync/ -> u32 + Sync/;s/n + plus/(n + plus) as u32/' "%t.dir/src/main.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::forward: Type("mismatched types: expected core::option::Option<&Dyn>, found core::option::Option<&Dyn>"

pub fn apply(cap: Option<&(dyn Fn(usize) -> usize + Sync)>, value: usize) -> usize {
    match cap {
        Some(f) => f(value),
        None => value,
    }
}

// client
fn forward(cap: Option<&(dyn Fn(usize) -> usize + Sync)>) -> usize {
    callback::apply(cap, 7)
}

fn main() {
    let plus = 35usize;
    assert!(forward(Some(&|n| n + plus)) == 42);
    assert!(forward(None) == 7);
}
