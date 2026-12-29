// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="reexport"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^\/\/ consumer/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: sed '1,/^\/\/ consumer/d' "%s" > "%t.dir/src/consumer.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/::bump;/::{bump as adjust};/;s/bump!(x)/adjust!(x)/' "%t.dir/src/consumer.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 4
// RUN: sed -i 's/::{bump as adjust};/::bump;/;s/adjust!(x)/bump!(x)/' "%t.dir/src/consumer.rs"
// RUN: sed -i 's/outer::output/outer::missing/' "%t.dir/src/consumer.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed -i '/^use /d' "%t.dir/src/consumer.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed -i '1i use crate::outer::output::bump;' "%t.dir/src/consumer.rs"
// RUN: sed -i 's/pub(crate) use {raw as bump/#[cfg(any())] pub(crate) use {raw as bump/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed -i 's/#\[cfg(any())\] pub(crate) use/use/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::consumer::value: Unsupported("macro statement"

mod decoy {
    macro_rules! raw { () => {}; }
    pub(crate) use raw as bump;
}

mod outer {
    pub(crate) mod output {
        macro_rules! raw { ($x:expr) => { $x += $crate::step(); }; }
        macro_rules! other { () => { 0u32 }; }
        pub(crate) use {raw as bump, other};
        macro_rules! raw { () => {}; }
    }
}

fn step() -> u32 { 1 }
pub mod consumer;

// consumer
use crate::outer::output::bump;
pub fn value() -> u32 {
    let mut x = 1u32;
    bump!(x);
    x
}
