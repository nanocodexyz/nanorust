// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="pinned_bound"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/trigger::<S, u8>(sink)/trigger::<S, u8>(sink).missing()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: method not found

use core::pin::Pin;

pub trait Sink<Item> {
    type Error;

    fn ready(self: Pin<&mut Self>) -> Result<(), Self::Error>;
}

pub fn trigger<S: Sink<Item> + Unpin + ?Sized, Item>(sink: &mut S) -> Result<(), S::Error> {
    Pin::new(sink).ready()
}

pub fn forward<S: Sink<u8> + Unpin>(sink: &mut S) -> Result<(), S::Error> {
    trigger::<S, u8>(sink)
}
