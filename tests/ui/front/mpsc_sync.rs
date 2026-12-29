// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="mpsc_sync"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/mpsc_sync" | %FileCheck "%s" --match-full-lines
// CHECK: bounded 11 12 13
// CHECK-NEXT: fifo 19
// CHECK-NEXT: dropped 31 32
// CHECK-NEXT: zero size 2
// CHECK-NEXT: unbounded 17

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{SyncSender, TryRecvError, TrySendError, channel, sync_channel};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Ticket;

impl Drop for Ticket {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct Job(u32);

#[derive(Clone)]
struct Lane {
    sender: SyncSender<Job>,
}

fn bounded(capacity: usize) {
    let (sender, receiver) = sync_channel(capacity);
    let lane = Lane { sender };
    let other = lane.clone();
    assert!(lane.sender.try_send(Job(11)).is_ok());
    let full = match other.sender.try_send(Job(12)) {
        Err(TrySendError::Full(job)) => job,
        _ => panic!(),
    };
    drop(lane);
    let first = receiver.recv().unwrap();
    assert!(matches!(receiver.try_recv(), Err(TryRecvError::Empty)));
    assert!(other.sender.try_send(Job(14)).is_ok());
    drop(receiver);
    let disconnected = match other.sender.try_send(Job(13)) {
        Err(TrySendError::Disconnected(job)) => job,
        _ => panic!(),
    };
    println!("bounded {} {} {}", first.0, full.0, disconnected.0);
}

fn main() {
    bounded(1);
    let (tx, rx) = sync_channel::<u32>(11);
    for i in 0..8 {
        tx.try_send(i).unwrap();
    }
    for i in 0..5 {
        assert_eq!(rx.try_recv().unwrap(), i);
    }
    for i in 8..16 {
        tx.try_send(i).unwrap();
    }
    let refused = match tx.try_send(19) {
        Err(TrySendError::Full(item)) => item,
        _ => panic!(),
    };
    drop(tx);
    for i in 5..16 {
        assert_eq!(rx.recv().unwrap(), i);
    }
    assert!(matches!(rx.try_recv(), Err(TryRecvError::Disconnected)));
    println!("fifo {}", refused);

    let (tx, rx) = sync_channel::<Box<u32>>(1);
    tx.try_send(Box::new(30)).unwrap();
    let full = match tx.try_send(Box::new(31)) {
        Err(TrySendError::Full(item)) => item,
        _ => panic!(),
    };
    drop(rx);
    let gone = match tx.send(Box::new(32)) {
        Err(error) => error.0,
        _ => panic!(),
    };
    println!("dropped {} {}", *full, *gone);

    let (tx, rx) = sync_channel::<()>(1);
    tx.try_send(()).unwrap();
    assert!(matches!(tx.try_send(()), Err(TrySendError::Full(()))));
    rx.recv().unwrap();
    tx.try_send(()).unwrap();
    let (tickets, pending) = sync_channel(2);
    assert!(tickets.try_send(Ticket).is_ok());
    assert!(tickets.try_send(Ticket).is_ok());
    drop(pending);
    println!("zero size {}", DROPS.load(Ordering::SeqCst));

    let (tx, rx) = channel::<u32>();
    let other = tx.clone();
    for i in 0..18 {
        other.send(i).unwrap();
    }
    drop(tx);
    drop(other);
    for i in 0..17 {
        assert_eq!(rx.recv().unwrap(), i);
    }
    println!("unbounded {}", rx.recv().unwrap());
    assert!(rx.recv().is_err());
}
