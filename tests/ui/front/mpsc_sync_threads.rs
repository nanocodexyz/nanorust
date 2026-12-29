// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="mpsc_sync_threads"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/mpsc_sync_threads" | %FileCheck "%s" --match-full-lines
// CHECK: bounded 41 42
// CHECK-NEXT: disconnected 52
// CHECK-NEXT: rendezvous 62 63
// CHECK-NEXT: canceled 71

use std::sync::mpsc::{SendError, TrySendError, channel, sync_channel};
use std::thread;
use std::time::Duration;

fn main() {
    let (tx, rx) = sync_channel::<u32>(1);
    tx.send(41).unwrap();
    let (started, ready) = channel();
    let (finished, done) = channel();
    let worker = thread::spawn(move || {
        started.send(()).unwrap();
        tx.send(42).unwrap();
        finished.send(()).unwrap();
    });
    ready.recv().unwrap();
    assert!(done.recv_timeout(Duration::from_millis(10)).is_err());
    let a = rx.recv_timeout(Duration::from_secs(3)).unwrap();
    done.recv().unwrap();
    let b = rx.recv().unwrap();
    worker.join().unwrap();
    println!("bounded {} {}", a, b);

    let (tx, rx) = sync_channel::<u32>(1);
    tx.send(51).unwrap();
    let worker = thread::spawn(move || {
        assert!(matches!(tx.send(52), Err(SendError(52))));
    });
    drop(rx);
    worker.join().unwrap();
    println!("disconnected 52");

    let (tx, rx) = sync_channel::<u32>(0);
    assert!(matches!(tx.try_send(61), Err(TrySendError::Full(61))));
    let worker = thread::spawn(move || {
        let a = rx.recv().unwrap();
        let b = rx.recv().unwrap();
        println!("rendezvous {} {}", a, b);
    });
    loop {
        match tx.try_send(62) {
            Ok(()) => break,
            Err(TrySendError::Full(62)) => thread::yield_now(),
            _ => panic!(),
        }
    }
    tx.send(63).unwrap();
    worker.join().unwrap();

    let (tx, rx) = sync_channel::<u32>(0);
    let (started, ready) = channel();
    let (finished, done) = channel();
    let worker = thread::spawn(move || {
        started.send(()).unwrap();
        assert!(matches!(tx.send(71), Err(SendError(71))));
        finished.send(()).unwrap();
    });
    ready.recv().unwrap();
    assert!(done.recv_timeout(Duration::from_millis(10)).is_err());
    drop(rx);
    done.recv().unwrap();
    worker.join().unwrap();
    println!("canceled 71");
}
