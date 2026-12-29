// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_match_suspend"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/return value/return false/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

struct Wait<'a>(&'a bool);

impl Wait<'_> {
    fn enable(self: Pin<&mut Self>) -> bool {
        *self.0
    }
}

impl Future for Wait<'_> {
    type Output = ();

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
        if *self.0 { Poll::Ready(()) } else { Poll::Pending }
    }
}

impl Drop for Wait<'_> {
    fn drop(&mut self) {}
}

pub async fn receive(shared: &Arc<bool>, slot: &mut Option<String>) -> String {
    loop {
        let owner = Arc::clone(shared);
        let wait = Wait(&owner);
        let mut wait = std::pin::pin!(wait);
        wait.as_mut().enable();
        match slot.take() {
            Some(value) => return value,
            None => wait.await,
        }
    }
}
