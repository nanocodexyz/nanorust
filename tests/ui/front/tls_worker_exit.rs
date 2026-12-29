// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="tls_worker_exit"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/tls_worker_exit" > "%t.dir/counts"
// RUN: %FileCheck "%s" --match-full-lines < "%t.dir/counts"
// CHECK: before 0 0
// CHECK-NEXT: joined 0 0 0
// CHECK-NEXT: before 0 0
// CHECK-NEXT: joined 2 1 0
// CHECK-NEXT: before 1 0
// CHECK-NEXT: joined 4 1 1
// CHECK-NEXT: before 1 1
// CHECK-NEXT: joined 6 2 2
// CHECK-NEXT: before 2 2
// CHECK-NEXT: joined 0 2 2

use std::cell::RefCell;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

static FIRST_DROPS: AtomicU32 = AtomicU32::new(0);
static SECOND_DROPS: AtomicU32 = AtomicU32::new(0);

struct Item(u32);

impl Drop for Item {
    fn drop(&mut self) {
        if self.0 == 1 {
            FIRST_DROPS.fetch_add(1, Ordering::SeqCst);
        } else {
            SECOND_DROPS.fetch_add(1, Ordering::SeqCst);
        }
    }
}

thread_local! {
    static FIRST: RefCell<Item> = RefCell::new(Item(1));
    static SECOND: RefCell<Item> = RefCell::new(Item(2));
}

fn worker(first: bool, second: bool) {
    let handle = thread::spawn(move || {
        let mut sum = 0u32;
        if first {
            sum += FIRST.with(|cell| cell.borrow().0);
            sum += FIRST.with(|cell| cell.borrow().0);
        }
        if second {
            sum += SECOND.with(|cell| cell.borrow().0);
            sum += SECOND.with(|cell| cell.borrow().0);
        }
        let a = FIRST_DROPS.load(Ordering::SeqCst);
        let b = SECOND_DROPS.load(Ordering::SeqCst);
        println!("before {} {}", a, b);
        sum
    });
    let sum = handle.join().unwrap();
    let a = FIRST_DROPS.load(Ordering::SeqCst);
    let b = SECOND_DROPS.load(Ordering::SeqCst);
    println!("joined {} {} {}", sum, a, b);
}

fn main() {
    worker(false, false);
    worker(true, false);
    worker(false, true);
    worker(true, true);
    worker(false, false);
}
