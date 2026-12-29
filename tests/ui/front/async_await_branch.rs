// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_await_branch"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/inspect("x")/inspect(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

async fn inspect(value: &str) -> bool {
    std::future::pending::<()>().await;
    value.is_empty()
}

pub async fn branch(flag: bool) -> bool {
    inspect(&match flag {
        true => String::from("a"),
        false => String::from("b"),
    })
    .await
}

pub async fn borrowed() -> usize {
    if let Some(ref text) = Some(String::from("a")) {
        std::future::pending::<()>().await;
        text.len()
    } else {
        0
    }
}

pub async fn guarded(value: Option<String>) -> usize {
    match value {
        Some(text) if inspect("x").await => text.len(),
        _ => 0,
    }
}

pub fn cancel() {
    drop(branch(true));
    drop(borrowed());
    drop(guarded(None));
}
