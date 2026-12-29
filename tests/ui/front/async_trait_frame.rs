// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_trait_frame"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1

use std::future::Future;

pub trait Input {
    fn read(&mut self, data: &[u8]) -> impl Future<Output = Result<u32, u8>>;
}

pub struct File;

impl Input for File {
    async fn read(&mut self, data: &[u8]) -> Result<u32, u8> {
        Ok(data.len() as u32)
    }
}

async fn step(input: &mut impl Input) -> Result<u32, u8> {
    input.read(&[1, 2]).await
}

async fn wrapper(input: &mut impl Input) -> Result<u32, u8> {
    step(input).await
}

pub async fn resolve(input: &mut File) -> Result<u32, u8> {
    wrapper(input).await
}

pub async fn lookup() -> Result<u32, u8> {
    resolve(&mut File).await
}
