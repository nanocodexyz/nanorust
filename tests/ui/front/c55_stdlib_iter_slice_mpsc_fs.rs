// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home"
// RUN: printf '[package]\nname = "c55_iter_mpsc_fs"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/c55_iter_mpsc_fs" | FileCheck "%s"
// CHECK: c55-stdlib-iter-slice-mpsc-fs-ok

use core::cmp::Ordering;
use std::collections::VecDeque;
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::FileExt;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;
use std::sync::mpsc::{self, TryRecvError, TrySendError};

fn test_iterators() {
    let a = [1u32, 2, 3];
    let b = [1u32, 2, 4];
    assert_eq!(a.iter().cmp(b.iter()), Ordering::Less);
    assert!(a.iter().eq(&[1u32, 2, 3][..]));
    assert!(a.iter().ne(b.iter()));

    let sa = ["aa", "bb"];
    let sb = ["aa", "bc"];
    assert_eq!(sa.iter().copied().cmp(sb.iter().copied()), Ordering::Less);
    assert!(sa.iter().copied().eq(["aa", "bb"].into_iter()));

    let mut visited = 0u32;
    [1u32, 2, 3]
        .into_iter()
        .map(|x| {
            visited += x;
        })
        .collect::<()>();
    assert_eq!(visited, 6);

    let boxed: Box<[u32]> = [10u32, 20, 30].into_iter().map(|x| x + 1).collect();
    assert_eq!(boxed.len(), 3);
    assert_eq!(boxed[0], 11);
    assert_eq!(boxed[2], 31);

    let res_ok: Result<Vec<u32>, &str> = [Ok::<u32, &str>(1u32), Ok(2), Ok(3)].into_iter().collect();
    assert_eq!(res_ok.unwrap(), vec![1, 2, 3]);
    let res_err: Result<Vec<u32>, &str> = [Ok(1u32), Err("boom"), Ok(3)].into_iter().collect();
    assert!(res_err.unwrap_err() == "boom");

    let opt_some: Option<Vec<u32>> = [Some(4u32), Some(5)].into_iter().collect();
    assert_eq!(opt_some.unwrap(), vec![4, 5]);
    let opt_none: Option<Vec<u32>> = [Some(4u32), None, Some(6)].into_iter().collect();
    assert!(opt_none.is_none());

    let cyc: Vec<u32> = [1u32, 2].into_iter().cycle().take(5).collect();
    assert_eq!(cyc, vec![1, 2, 1, 2, 1]);

    let fm = [1u32, 3, 4, 6].into_iter().find_map(|x| if x % 2 == 0 { Some(x * 10) } else { None });
    assert_eq!(fm, Some(40u32));

    let mut emp = core::iter::empty::<u32>();
    let sh = emp.size_hint();
    assert_eq!(sh.0, 0);
    assert_eq!(sh.1, Some(0usize));
    assert_eq!(emp.next(), None);

    let up: String = 'a'.to_uppercase().collect();
    assert_eq!(up.as_str(), "A");
    let lo: String = 'Z'.to_lowercase().collect();
    assert_eq!(lo.as_str(), "z");

    let mut sum = 0u32;
    let mut add_fn = |x: u32| -> u32 {
        sum += x;
        x * 2
    };
    let mapped: Vec<u32> = [1u32, 2, 3].into_iter().map(&mut add_fn).collect();
    assert_eq!(mapped, vec![2, 4, 6]);
    assert_eq!(sum, 6);

    let mut keep_even = |x: u32| if x % 2 == 0 { Some(x + 1) } else { None };
    let fmapped: Vec<u32> = [1u32, 2, 3, 4].into_iter().filter_map(&mut keep_even).collect();
    assert_eq!(fmapped, vec![3, 5]);

    let mut under3 = |x: u32| if x < 3 { Some(x * 10) } else { None };
    let mwhile: Vec<u32> = [1u32, 2, 3, 1].into_iter().map_while(&mut under3).collect();
    assert_eq!(mwhile, vec![10, 20]);

    let flt = [1u32, 2, 3].into_iter().filter(|&x| x > 1);
    assert_eq!(flt.size_hint().0, 0);
}

fn test_vec_vecdeque_slice() {
    let mut v = vec![1u32, 2, 3, 4];
    v.retain_mut(|x| {
        *x *= 10;
        *x > 20
    });
    assert_eq!(v, vec![30, 40]);

    let mut vd = VecDeque::from([5u32, 6, 7, 8]);
    vd.retain_mut(|x| {
        *x += 1;
        *x % 2 == 0
    });
    assert_eq!(vd.len(), 2);
    assert_eq!(vd[0], 6);
    assert_eq!(vd[1], 8);

    let s = [1u8, 2, 3, 4];
    let (l, r) = s.split_at_checked(2).unwrap();
    assert_eq!(l, &[1, 2]);
    assert_eq!(r, &[3, 4]);
    assert!(s.split_at_checked(5).is_none());

    let mut ms = [10u8, 20, 30, 40];
    let (ml, mr) = ms.split_at_mut_checked(1).unwrap();
    ml[0] = 99;
    mr[2] = 88;
    assert_eq!(ms, [99, 20, 30, 88]);
    assert!(ms.split_at_mut_checked(5).is_none());

    assert_eq!(s.strip_prefix(&[1u8, 2][..]), Some(&[3u8, 4][..]));
    assert_eq!(s.strip_suffix(&[3u8, 4][..]), Some(&[1u8, 2][..]));
    let pfx_vec = vec![1u8, 2];
    assert_eq!(s.strip_prefix(pfx_vec.as_slice()), Some(&[3u8, 4][..]));
    let big = [100u128, 200, 300];
    assert_eq!(big.strip_prefix(&[100u128][..]), Some(&[200u128, 300][..]));
    assert_eq!(big.strip_suffix(&[300u128][..]), Some(&[100u128, 200][..]));
}

fn test_mpsc_catch_unwind_fs() {
    let (tx, rx) = mpsc::sync_channel::<u32>(2);
    let tx2 = tx.clone();
    tx.try_send(10).unwrap();
    tx2.send(20).unwrap();
    match tx.try_send(30) {
        Err(TrySendError::Full(v)) => assert_eq!(v, 30),
        _ => panic!("expected Full"),
    }
    assert_eq!(rx.try_recv().unwrap(), 10);
    tx.send(30).unwrap();
    drop(tx);
    drop(tx2);
    let items: Vec<u32> = rx.iter().collect();
    assert_eq!(items, vec![20, 30]);
    assert!(matches!(rx.try_recv(), Err(TryRecvError::Disconnected)));

    let (txd, rxd) = mpsc::sync_channel::<u32>(1);
    drop(rxd);
    assert!(matches!(txd.try_send(1), Err(TrySendError::Disconnected(1))));

    let mut acc = 10u32;
    let mut bump = || {
        acc += 5;
        acc
    };
    let ok = panic::catch_unwind(AssertUnwindSafe(&mut bump));
    assert_eq!(ok.unwrap(), 15);
    assert_eq!(acc, 15);
    let mut boom = || -> u32 {
        panic!("caught");
    };
    let err: Result<u32, _> = panic::catch_unwind(AssertUnwindSafe(&mut boom));
    assert!(err.is_err());

    let pid = std::process::id();
    let p1 = format!("/tmp/c55_stdlib_fs_{pid}_a.bin");
    let p2 = format!("/tmp/c55_stdlib_fs_{pid}_b.bin");
    let _ = fs::remove_file(&p1);
    let _ = fs::remove_file(&p2);
    assert!(!Path::new(&p1).try_exists().unwrap());

    {
        let mut f = OpenOptions::new().create(true).write(true).read(true).truncate(true).open(&p1).unwrap();
        f.write_all(b"hello_file_ext").unwrap();
        let mut buf = [0u8; 4];
        let n = f.read_at(&mut buf, 6).unwrap();
        assert_eq!(n, 4);
        assert_eq!(&buf, b"file");
        let mut exact = [0u8; 3];
        f.read_exact_at(&mut exact, 11).unwrap();
        assert_eq!(&exact, b"ext");
        let mut past = [0u8; 8];
        let eof = f.read_exact_at(&mut past, 10).unwrap_err();
        assert_eq!(eof.kind(), ErrorKind::UnexpectedEof);
    }
    assert!(Path::new(&p1).try_exists().unwrap());
    fs::hard_link(&p1, &p2).unwrap();
    assert!(Path::new(&p2).try_exists().unwrap());
    let content = fs::read_to_string(&p2).unwrap();
    assert_eq!(content.as_str(), "hello_file_ext");
    fs::remove_file(&p1).unwrap();
    fs::remove_file(&p2).unwrap();
    assert!(!Path::new(&p1).try_exists().unwrap());
    assert!(!Path::new(&p2).try_exists().unwrap());
}

fn main() {
    test_iterators();
    test_vec_vecdeque_slice();
    test_mpsc_catch_unwind_fs();
    println!("c55-stdlib-iter-slice-mpsc-fs-ok");
}
