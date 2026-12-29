// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="inferred_projections"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/: Arc<Choice<i16>>//' "%t.dir/src/lib.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::ambiguous: Unsupported("type annotations needed"

use std::ffi::OsStr;
use std::process::Command;
use std::sync::Arc;

trait Join<T>: Send + Sync {}
trait Cancel: Send + Sync {}

struct Held<T> {
    output: Option<T>,
}

impl<T: Send + Sync> Join<T> for Held<T> {}
impl<T: Send + Sync> Cancel for Held<T> {}

pub struct Handle<T> {
    task: Arc<dyn Join<T>>,
    cancel: Arc<dyn Cancel>,
}

impl<T> Handle<T> {
    fn new(task: Arc<dyn Join<T>>, cancel: Arc<dyn Cancel>) -> Self {
        Self { task, cancel }
    }
}

pub fn make<T: Send + Sync + 'static>() -> Handle<T> {
    let task = Arc::new(Held { output: None });
    Handle::new(task.clone(), task)
}

struct Choice<T> {
    output: Option<T>,
}

impl Join<u32> for Choice<i16> {}
impl Join<u32> for Choice<i32> {}

fn ambiguous() -> Arc<dyn Join<u32>> {
    let task: Arc<Choice<i16>> = Arc::new(Choice { output: None });
    task
}

fn consume<I, K, V>(_vars: I)
where
    I: IntoIterator<Item = (K, V)>,
{
}

pub fn forward<I, K, V>(cmd: &mut Command, local: I, external: I)
where
    I: IntoIterator<Item = (K, V)>,
    K: AsRef<OsStr>,
    V: AsRef<OsStr>,
{
    consume(local);
    cmd.envs(external);
}
