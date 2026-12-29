// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_await_owners"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/look(String::from("a").as_bytes())/look(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

async fn look(bytes: &[u8]) -> usize {
    std::future::pending::<()>().await;
    bytes.len()
}

pub async fn borrowed() -> usize {
    look(String::from("a").as_bytes()).await
}

pub async fn formatted(n: u32) -> usize {
    look(format!("value {n}").as_bytes()).await
}

pub async fn pair() -> (usize, usize) {
    (look(b"a").await, look(b"b").await)
}

pub async fn partial(a: String, b: String) -> usize {
    let pair = (a, b);
    drop(pair.0);
    look(b"c").await;
    pair.1.len()
}

pub fn cancel(a: String, b: String) {
    drop(borrowed());
    drop(formatted(7));
    drop(partial(a, b));
}
