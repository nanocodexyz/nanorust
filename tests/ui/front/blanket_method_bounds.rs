// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="blanket_method_bounds"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/blanket_method_bounds"
// RUN: sed 's/impl Source<u32, Item = u16>/impl Source<u8, Item = u16>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed 's/impl Source<u32, Item = u16>/impl Source<u32, Item = u8>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed '/^use extension/d' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::read: Unsupported("method not found"

pub trait Source<A> {
    type Item;
}

impl Source<u32> for u32 {
    type Item = u16;
}

mod extension {
    pub trait Extra {
        fn extract(self) -> u32;
    }

    impl<T: super::Source<u32, Item = u16>> Extra for T {
        fn extract(self) -> u32 {
            29
        }
    }
}

use extension::Extra as Imported;

fn read(item: impl Source<u32, Item = u16>) -> u32 {
    item.extract()
}

fn main() {
    assert_eq!(read(1u32), 29);
}
