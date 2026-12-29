// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dispatch_deref"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/pub fn view(owner: \&Box<Text>) -> \&Text/pub fn view(owner: \&Box<Text>) -> \&u32/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

use std::sync::OnceLock;

#[repr(transparent)]
pub struct Text(str);

pub fn direct(owner: &Text) -> &Text {
    owner
}

pub fn sized(owner: &Box<u32>) -> &u32 {
    owner
}

pub fn view(owner: &Box<Text>) -> &Text {
    owner
}

pub fn cached(cell: &OnceLock<Box<Text>>, make: fn() -> Box<Text>) -> &Text {
    cell.get_or_init(|| make())
}
