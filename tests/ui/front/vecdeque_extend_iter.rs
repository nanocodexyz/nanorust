// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="vecdeque_extend_iter"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/vecdeque_extend_iter"
// RUN: sed 's/queue: &mut /queue: \&/' "%t.dir/src/main.rs" > "%t.dir/bad.rs" && mv "%t.dir/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | grep -F "cannot borrow through a shared reference as mutable"

use std::cell::Cell;
use std::collections::VecDeque;

struct CountDrop<'a>(&'a Cell<u32>);

impl Drop for CountDrop<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn append(queue: &mut VecDeque<(u64, [u8; 32])>, seq: u64, keys: Vec<[u8; 32]>) {
    queue.extend(keys.into_iter().map(|key| (seq, key)));
}

fn main() {
    let mut queue = VecDeque::with_capacity(4);
    append(&mut queue, 7, vec![[1; 32], [2; 32], [3; 32], [4; 32]]);
    assert_eq!(queue.pop_front().unwrap().1[0], 1);
    assert_eq!(queue.pop_front().unwrap().1[0], 2);
    append(&mut queue, 8, Vec::new());
    assert_eq!(queue.len(), 2);
    append(&mut queue, 9, vec![[5; 32], [6; 32], [7; 32]]);
    assert_eq!(queue.len(), 5);
    for expected in 3..=7u8 {
        let (seq, key) = queue.pop_front().unwrap();
        assert_eq!(seq, if expected < 5 { 7 } else { 9 });
        assert_eq!(key[31], expected);
    }
    assert!(queue.pop_front().is_none());

    let calls = Cell::new(0u32);
    let mut numbers = VecDeque::new();
    numbers.push_front(10);
    numbers.push_back(11);
    numbers.extend(std::iter::from_fn(|| {
        let n = calls.get();
        calls.set(n + 1);
        if n == 3 || n >= 5 { None } else { Some(n) }
    }));
    assert_eq!(calls.get(), 4);
    assert_eq!(numbers.len(), 5);
    assert_eq!(numbers.pop_front(), Some(10));
    assert_eq!(numbers.pop_front(), Some(11));
    assert_eq!(numbers.pop_back(), Some(2));

    let drops = Cell::new(0);
    {
        let mut owned = VecDeque::new();
        owned.extend((0..6).map(|_| CountDrop(&drops)));
        assert_eq!(drops.get(), 0);
        drop(owned.pop_front());
        assert_eq!(drops.get(), 1);
    }
    assert_eq!(drops.get(), 6);

    let mut units = VecDeque::<()>::new();
    units.extend((0..3).map(|_| ()));
    assert_eq!(units.len(), 3);
}
