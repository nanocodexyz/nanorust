// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="debug_box_dst"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i '/^impl fmt::Debug for Text /,/^}/d' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: <crate::Text as core::fmt::Debug>::fmt

use std::fmt;

#[repr(transparent)]
pub struct Text(str);

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Text")
    }
}

#[derive(Debug)]
pub struct Entry(pub Box<Text>);

#[derive(Debug)]
pub enum Message {
    Data { input: Box<Text> },
    Empty,
}

#[derive(Debug)]
pub struct Batch {
    pub entries: Vec<Box<Text>>,
    pub last: Option<Box<Text>>,
}
