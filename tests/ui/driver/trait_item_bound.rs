// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="trait_item_bound"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/S: Ready<u8>/S: Ready<u8> + Ready<u16>/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: type annotations needed
// RUN: sed -i 's/Ready::ready/<S as Ready<u8>>::ready/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/as Ready<u8>/as Ready<u32>/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=BOUND
// BOUND: trait bound not satisfied

use core::pin::Pin;
use core::task::{Context, Poll};

pub trait Sink<Item> {
    type Error;

    fn flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>>;
}

pub struct Adapter<S, Item>(Pin<Box<S>>, Item);

impl<S: Sink<Item>, Item> Adapter<S, Item> {
    fn poll_then(
        &mut self,
        cx: &mut Context<'_>,
        then: impl FnOnce(Pin<&mut S>, &mut Context<'_>) -> Poll<Result<(), S::Error>>,
    ) -> Poll<Result<(), S::Error>> {
        then(self.0.as_mut(), cx)
    }

    pub fn forward(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), S::Error>> {
        self.poll_then(cx, Sink::flush)
    }
}

pub trait Ready<Item> {
    fn ready(self: Pin<&mut Self>);
}

fn invoke<S>(sink: Pin<&mut S>, f: impl FnOnce(Pin<&mut S>)) {
    f(sink)
}

pub fn trigger<S: Ready<u8>>(sink: Pin<&mut S>) {
    invoke(sink, Ready::ready)
}
