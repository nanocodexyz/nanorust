// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="range_debug"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/range_debug" | %FileCheck "%s"
// CHECK: 0x1a..0xff
// CHECK-NEXT: 0x0..0x0
// CHECK-NEXT: 12..45
// CHECK-NEXT: 1A..FF
// RUN: sed -i 's/Debug::fmt/UpperHex::fmt/g; s/self, Debug/self, UpperHex/' "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use core::fmt::{self, Debug, Formatter};
use core::ops::Range;

struct Bounds(Range<*const u8>);

impl fmt::Debug for Bounds {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)
    }
}

fn main() {
    println!("{:?}", Bounds((26usize as *const u8)..(255usize as *const u8)));
    println!("{:?}", (0usize as *const u8)..(0usize as *const u8));
    println!("{:?}", 12u32..45u32);
    println!("{:X?}", 26u32..255u32);
}
