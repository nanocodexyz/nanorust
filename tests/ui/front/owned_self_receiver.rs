// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="owned_self_receiver"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/owned_self_receiver"
// RUN: sed 's/assert!(consume() == 42);/let _first = consume(); let _second = consume();/' "%t.dir/src/main.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: use of moved value

use std::rc::Rc;
use std::sync::Arc;

struct Worker<T>(T);

impl<T: Copy> Worker<T> {
    fn run(self: Arc<Self>) -> T {
        assert!(Arc::strong_count(&self) == 2);
        self.0
    }

    fn local(self: Rc<Worker<T>>) -> T {
        self.0
    }

    fn take(self: Box<Self>) -> T {
        self.0
    }

    fn read(&self) -> T {
        self.0
    }
}

fn main() {
    let owner = Arc::new(Worker(42usize));
    let worker = owner.clone();
    let joined = std::thread::spawn(move || worker.run()).join().unwrap();
    assert!(joined == 42 && owner.read() == 42);
    assert!(Arc::strong_count(&owner) == 1);
    {
        let next = owner.clone();
        let consume = || next.run();
        assert!(consume() == 42);
    }
    assert!(Arc::strong_count(&owner) == 1);
    let local = Rc::new(Worker(55u32));
    let other = local.clone();
    let consume = move || other.local();
    assert!(consume() == 55);
    assert!(Rc::strong_count(&local) == 1);
    assert!(Box::new(Worker(77u64)).take() == 77);
}
