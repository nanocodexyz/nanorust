// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="deque_clone_owned"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/deque_clone_owned"

use std::collections::VecDeque;

struct Script {
    pieces: VecDeque<(u64, Vec<u8>)>,
}

fn push(pieces: &mut VecDeque<(u64, Vec<u8>)>, n: u64) {
    pieces.push_back((n, vec![n as u8]));
}

fn main() {
    let mut pieces = VecDeque::with_capacity(4);
    for n in 0..4 {
        push(&mut pieces, n);
    }
    pieces.pop_front();
    pieces.pop_front();
    push(&mut pieces, 4);
    push(&mut pieces, 5);
    let mut script = Script { pieces: pieces.clone() };
    script.pieces.front_mut().unwrap().1.push(9);
    assert!(pieces.front().unwrap().1.len() == 1);
    drop(pieces);
    for n in 2u64..6 {
        let (index, bytes) = script.pieces.pop_front().unwrap();
        assert!(index == n && bytes[0] == n as u8);
        if n == 2 {
            assert!(bytes.len() == 2 && bytes[1] == 9);
        }
    }
    assert!(script.pieces.is_empty());
    assert!(script.pieces.clone().is_empty());
    let mut ids = VecDeque::new();
    ids.push_back(13u32);
    assert!(ids.clone().pop_front() == Some(13));
}
