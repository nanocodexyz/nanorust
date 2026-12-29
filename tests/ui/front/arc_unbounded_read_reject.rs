// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_unbounded_read_reject"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed -i 's/Read/Write/g; s/\.read(/.write(/; s/receive/send/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=WRITE
// CHECK: crate::receive: Unsupported("method not found"
// WRITE: crate::send: Unsupported("method not found"

use std::io::{Read, Result};
use std::sync::Arc;

pub fn receive<T>(channel: &mut Arc<T>, out: &mut [u8]) -> Result<usize> {
    channel.read(out)
}
