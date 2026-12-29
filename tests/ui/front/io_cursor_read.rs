// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="io_cursor_read"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/out: \&mut \[u8\]/out: \&mut [u16]/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::io::{Cursor, Read, Result};

pub struct Bytes(pub Vec<u8>);

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

pub fn make(bytes: Bytes) -> Cursor<Bytes> {
    Cursor::new(bytes)
}

pub fn receive(cursor: &mut Cursor<Bytes>, out: &mut [u8]) -> Result<usize> {
    cursor.read(out)
}

pub fn twice(bytes: &[u8], out: &mut [u8]) -> Result<usize> {
    let mut cursor = Cursor::new(bytes);
    let first = cursor.read(out)?;
    Ok(first + cursor.read(out)?)
}
