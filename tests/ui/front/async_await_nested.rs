// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_await_nested"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/inspect(\&word())/inspect(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

fn word() -> String {
    String::from("a")
}

async fn inspect(value: &str) -> bool {
    std::future::pending::<()>().await;
    value.is_empty()
}

async fn words(values: &[&String]) -> usize {
    std::future::pending::<()>().await;
    values.len()
}

pub async fn nested() -> usize {
    words(&[&word(), &word()]).await
}

pub async fn formatted() -> bool {
    inspect(&format!("value {}", word())).await
}

pub async fn boxed() -> bool {
    Box::pin(inspect(&word())).await
}

pub async fn short() -> bool {
    !word().is_empty() && inspect("b").await
}

pub async fn later() -> usize {
    let owned: String;
    std::future::pending::<()>().await;
    owned = word();
    std::future::pending::<()>().await;
    owned.len()
}

pub async fn guarded(n: usize) -> usize {
    match Some(n) {
        Some(_) if inspect("b").await => 1,
        Some(x) => x,
        None => 0,
    }
}

pub fn cancel() {
    drop(nested());
    drop(formatted());
    drop(boxed());
    drop(short());
    drop(later());
    drop(guarded(2));
}
