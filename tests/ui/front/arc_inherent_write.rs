// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_inherent_write"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/write(id, data)/write(false, data)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::io::{Result, Write};
use std::sync::Arc;

pub struct Channel(pub usize);

impl Channel {
    pub fn write(&self, id: u32, data: Vec<u8>) -> Result<usize> {
        Ok(self.0 + id as usize + data.len())
    }
}

pub fn shared(channel: &Arc<Channel>, id: u32, data: Vec<u8>) -> Result<usize> {
    channel.write(id, data)
}

pub fn unique(channel: &mut Arc<Channel>, id: u32, data: Vec<u8>) -> Result<usize> {
    channel.write(id, data)
}
