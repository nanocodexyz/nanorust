// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src/parent"
// RUN: printf '[package]\nname="stmt_macro_scope"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^\/\/ consumer/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: printf 'use crate::tools::apply as adjust;\npub mod child;\n' > "%t.dir/src/parent.rs"
// RUN: sed '1,/^\/\/ consumer/d' "%s" > "%t.dir/src/parent/child.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/7u32/true/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 4 2>&1 | %FileCheck "%s" --check-prefix=TYPE
// TYPE: mismatched types
// RUN: sed -i 's/true/7u32/' "%t.dir/src/lib.rs"
// RUN: sed -i 's/adjust!(x)/missing!(x)/' "%t.dir/src/parent/child.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed -i 's/missing!(x)/force_eval!(x)/' "%t.dir/src/parent/child.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::parent::child::pick: Unsupported("macro statement"

mod tools {
    macro_rules! step {
        ($slot:expr) => { $slot += 7u32; };
    }
    pub(crate) use step as apply;
}
pub mod parent;

// consumer
use super::*;

pub fn pick(mut x: u32) -> u32 {
    #[cfg(any())]
    unknown!();
    adjust!(x);
    x
}
