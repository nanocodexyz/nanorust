// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="owned_dyn"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/owned_dyn"

use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

trait Work {
    fn run(self: Box<Self>) -> usize;
    fn refuse(self: Box<Self>, code: usize) -> usize;
}

trait Task {
    fn run(self: Arc<Self>) -> usize;
}

trait Local {
    fn run(self: Rc<Self>) -> usize;
}

struct Count(usize);

impl Work for Count {
    fn run(self: Box<Self>) -> usize {
        self.0
    }

    fn refuse(self: Box<Self>, code: usize) -> usize {
        self.0 + code
    }
}

impl Task for Count {
    fn run(self: Arc<Self>) -> usize {
        self.0
    }
}

impl Local for Count {
    fn run(self: Rc<Self>) -> usize {
        self.0
    }
}

impl Drop for Count {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let job: Box<dyn Work> = Box::new(Count(7));
    assert_eq!(job.run(), 7);
    let next: Box<dyn Work> = Box::new(Count(11));
    assert_eq!(next.refuse(5), 16);
    assert_eq!(DROPS.load(Ordering::SeqCst), 2);
    let task: Arc<dyn Task> = Arc::new(Count(31));
    assert_eq!(task.clone().run(), 31);
    assert_eq!(DROPS.load(Ordering::SeqCst), 2);
    assert_eq!(Task::run(task), 31);
    assert_eq!(DROPS.load(Ordering::SeqCst), 3);
    let local: Rc<dyn Local> = Rc::new(Count(37));
    assert_eq!(local.run(), 37);
    assert_eq!(DROPS.load(Ordering::SeqCst), 4);
}
