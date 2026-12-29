// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="future_bound"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/map_err(Arc::new)/missing()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: method not found

use std::future::Future;
use std::sync::Arc;

async fn detached<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> T {
    future.await
}

pub async fn read<V: Send + 'static, E: Send + 'static, F>(f: F) -> Result<V, Arc<E>>
where
    F: Future<Output = Result<V, E>> + Send + 'static,
{
    detached(f).await.map_err(Arc::new)
}
