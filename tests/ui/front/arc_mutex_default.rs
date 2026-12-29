// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_mutex_default"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/Arc::default()/Arc::<Mutex<usize>>::default()/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::sync::{Arc, Mutex};

#[derive(Default)]
pub struct Record {
    pub entries: Vec<(u32, Vec<u8>)>,
    pub count: usize,
}

pub fn shared() -> Arc<Mutex<Record>> {
    Arc::default()
}

pub struct Offset(pub u32);

impl Default for Offset {
    fn default() -> Self {
        Self(17)
    }
}

pub fn nested() -> Box<Mutex<Offset>> {
    Box::default()
}
