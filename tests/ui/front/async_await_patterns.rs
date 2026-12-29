// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_await_patterns"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Ok(42)/Ok(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

fn result() -> Result<usize, String> {
    Ok(42)
}

fn owned() -> Option<String> {
    Some(String::from("first"))
}

pub async fn let_else() -> usize {
    let Ok(value) = result() else { return 0 };
    std::future::pending::<()>().await;
    value
}

pub async fn by_ref() -> usize {
    let Some(ref text) = owned() else { return 0 };
    std::future::pending::<()>().await;
    text.len()
}

pub async fn conditional() -> usize {
    if let Ok(value) = result() {
        std::future::pending::<()>().await;
        value
    } else {
        0
    }
}

pub async fn matched() -> usize {
    match owned() {
        Some(ref text) => {
            std::future::pending::<()>().await;
            text.len()
        }
        None => 0,
    }
}

pub fn cancel() {
    drop(let_else());
    drop(by_ref());
    drop(conditional());
    drop(matched());
}
