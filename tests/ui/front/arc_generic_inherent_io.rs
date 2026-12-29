// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_generic_inherent_io"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/channel.write(1, data)/channel.write(false, data)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::send: Type("mismatched types: expected u32, found bool"

use std::io::{Read, Result, Write};
use std::sync::Arc;

pub struct Channel<T>(pub T);

impl<T> Channel<T> {
    pub fn write(&self, id: u32, data: &[u8]) -> Result<usize> {
        Ok(id as usize + data.len())
    }

    pub fn read(&self, id: u32, out: &mut [u8]) -> Result<usize> {
        Ok(id as usize + out.len())
    }
}

pub fn send<T>(channel: &Arc<Channel<T>>, data: &[u8]) -> Result<usize> {
    channel.write(1, data)
}

pub fn receive<T>(channel: &mut Arc<Channel<T>>, out: &mut [u8]) -> Result<usize> {
    channel.read(2, out)
}

pub fn exercise(channel: &mut Arc<Channel<u32>>, out: &mut [u8]) -> (Result<usize>, Result<usize>) {
    (send(channel, out), receive(channel, out))
}
