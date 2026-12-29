// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_filter_loop"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/accept(n)/accept(false)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

async fn accept(n: &u8) -> bool {
    std::future::pending::<()>().await;
    *n > 1
}

pub async fn count(items: &[u8]) -> usize {
    let mut total = 0;
    for n in items.iter().filter(|n| **n != 0) {
        if accept(n).await {
            total += 1;
        }
    }
    total
}

pub async fn pieces(items: &[u8]) -> bool {
    for part in items.split(|&x| x == 0).filter(|p| !p.is_empty()) {
        if accept(&part[0]).await {
            return true;
        }
    }
    false
}
