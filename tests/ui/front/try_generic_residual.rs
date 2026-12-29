// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="try_generic_residual"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/let value = first/let value: bool = first/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub enum Failure<E> {
    Read(u8),
    Other(E),
}

pub fn combine<E>(first: Result<u32, u8>, second: Result<(), E>) -> Result<u32, Failure<E>> {
    let result = (|| {
        let value = first.map_err(Failure::Read)?;
        second.map_err(Failure::Other)?;
        Ok(value)
    })();
    result
}

pub fn concrete(first: Result<u32, u8>, second: Result<(), bool>) -> Result<u32, Failure<bool>> {
    combine(first, second)
}
