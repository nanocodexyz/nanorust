// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="collect_result_string"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/Ok(format!("{n}"))/Ok::<_, bool>(format!("{n}"))/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub fn join(values: &[u8]) -> std::io::Result<String> {
    values.iter().map(|n| Ok(format!("{n}"))).collect::<std::io::Result<String>>()
}

pub fn lines(values: &[&str]) -> std::io::Result<String> {
    let text = values
        .iter()
        .map(|s| Ok(format!("{}\n", checked(s)?)))
        .collect::<std::io::Result<String>>()?;
    Ok(text)
}

fn checked(s: &str) -> std::io::Result<&str> {
    Ok(s)
}
