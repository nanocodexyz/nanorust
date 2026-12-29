// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w9_stdlib_gatekeepers"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w9_stdlib_gatekeepers"

use std::collections::BinaryHeap;
use std::ops::Bound;
use std::path::PathBuf;

fn test_set_extension() {
    let mut p = PathBuf::from("/tmp/file.txt");
    assert!(p.set_extension("rs"));
    assert!(p.to_str().unwrap() == "/tmp/file.rs");
    assert!(p.set_extension(""));
    assert!(p.to_str().unwrap() == "/tmp/file");
    assert!(p.set_extension("log"));
    assert!(p.to_str().unwrap() == "/tmp/file.log");
}

fn test_bound_clone() {
    let inc: Bound<String> = Bound::Included("lo".to_string());
    let exc: Bound<String> = Bound::Excluded("hi".to_string());
    let ub: Bound<String> = Bound::Unbounded;
    let inc2 = inc.clone();
    let exc2 = exc.clone();
    let ub2 = ub.clone();
    match inc2 {
        Bound::Included(s) => assert!(s == "lo"),
        _ => panic!("wrong variant"),
    }
    match exc2 {
        Bound::Excluded(s) => assert!(s == "hi"),
        _ => panic!("wrong variant"),
    }
    match ub2 {
        Bound::Unbounded => {}
        _ => panic!("wrong variant"),
    }
}

fn test_peek_mut_sift() {
    let mut heap = BinaryHeap::new();
    heap.push(5);
    heap.push(1);
    heap.push(3);
    heap.push(7);
    heap.push(2);
    assert!(*heap.peek().unwrap() == 7);
    {
        let mut top = heap.peek_mut().unwrap();
        *top = 0;
    }
    assert!(*heap.peek().unwrap() == 5);
    {
        let mut top = heap.peek_mut().unwrap();
        *top = 100;
    }
    assert!(*heap.peek().unwrap() == 100);
    assert!(heap.pop().unwrap() == 100);
    assert!(heap.pop().unwrap() == 3);
    assert!(heap.pop().unwrap() == 2);
    assert!(heap.pop().unwrap() == 1);
    assert!(heap.pop().unwrap() == 0);
}

fn main() {
    test_set_extension();
    test_bound_clone();
    test_peek_mut_sift();
    println!("STDLIB_GATEKEEPERS_OK");
}
