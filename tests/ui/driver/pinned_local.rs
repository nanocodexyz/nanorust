// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="pinned_local"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/notified.as_mut()/notified.as_ref()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: method not found

use core::pin::Pin;

pub struct Notified<'a>(&'a bool);

impl Notified<'_> {
    pub fn enable(self: Pin<&mut Self>) -> bool {
        *self.0
    }
}

pub fn register(value: &bool) -> bool {
    let notified = Notified(value);
    let mut notified = std::pin::pin!(notified);
    notified.as_mut().enable()
}
