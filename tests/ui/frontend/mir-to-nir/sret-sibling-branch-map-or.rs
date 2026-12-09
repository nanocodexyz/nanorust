// RUN: %rustc %backend --edition=2024 -Copt-level=0 "%s" -o "%t.o0" && "%t.o0" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=1 "%s" -o "%t.o1" && "%t.o1" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=2 "%s" -o "%t.o2" && "%t.o2" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t.o3" && "%t.o3" | %FileCheck "%s"
// CHECK: Some([1, 2])
// CHECK-NEXT: all_ok

use std::hint::black_box;

#[allow(dead_code)]
#[derive(Debug)]
pub struct Sidecar {
    a: Option<[u8; 32]>,
    b: Option<Vec<u8>>,
}

#[inline(never)]
fn build(root: Option<[u8; 32]>, requests: Option<Vec<u8>>) -> Sidecar {
    let sidecar = Sidecar { a: None, b: None };
    if let Some(requests) = requests {
        root.map_or(sidecar, |root| Sidecar {
            a: Some(root),
            b: Some(requests),
        })
    } else {
        sidecar
    }
}

#[derive(Debug, PartialEq)]
struct Big {
    tag: [u8; 32],
    data: Vec<u8>,
}

#[inline(never)]
fn drop_arg_after_build(v: Big, extra: Vec<u8>) -> Big {
    let out = Big {
        tag: [7u8; 32],
        data: extra,
    };
    black_box(&out);
    drop(v);
    out
}

#[inline(never)]
fn match_opt_drop_default(opt: Option<Vec<u8>>, flag: bool) -> Big {
    let default = Big {
        tag: [9u8; 32],
        data: vec![1, 2, 3],
    };
    if flag {
        match opt {
            Some(x) => drop_arg_after_build(default, x),
            None => default,
        }
    } else {
        default
    }
}

#[inline(never)]
fn consume_mut(mut x: [u64; 10]) -> u64 {
    x[0] = 999;
    black_box(&x);
    x[1]
}

#[inline(never)]
fn move_mutates_copied_src() -> [u64; 10] {
    let s = black_box([42u64; 10]);
    let d = s;
    let _ = consume_mut(s);
    d
}

#[inline(never)]
fn borrow_mutated_after_copy() -> [u64; 10] {
    let mut s = black_box([42u64; 10]);
    let p: *mut [u64; 10] = &mut s;
    let d = s;
    unsafe {
        (*p)[0] = 999;
    }
    black_box(s);
    d
}

#[inline(never)]
fn loop_overwrite_test(n: usize) -> [u64; 10] {
    let mut d = black_box([1u64; 10]);
    for i in 0..n {
        let s = black_box([i as u64 + 10; 10]);
        if i == 1 {
            d = s;
        }
        if i == 2 {
            assert_eq!(d[0], 11);
        }
    }
    d
}

#[inline(never)]
fn valid_nrvo(x: u64) -> [u64; 10] {
    let mut out = [0u64; 10];
    out[0] = x;
    out[9] = x + 1;
    out
}

fn main() {
    let s = build(black_box(Some([1; 32])), black_box(Some(vec![1, 2])));
    println!("{:?}", s.b);
    assert_eq!(s.b, Some(vec![1, 2]));
    drop(s);

    let s2 = build(black_box(None), black_box(Some(vec![3, 4])));
    assert_eq!(s2.b, None);

    let s3 = build(black_box(Some([2; 32])), black_box(None));
    assert_eq!(s3.b, None);

    let b = match_opt_drop_default(black_box(Some(vec![10, 20, 30])), black_box(true));
    assert_eq!(
        b,
        Big {
            tag: [7u8; 32],
            data: vec![10, 20, 30],
        }
    );

    let r2 = move_mutates_copied_src();
    assert_eq!(r2[0], 42);

    let r3 = borrow_mutated_after_copy();
    assert_eq!(r3[0], 42);

    let r4 = loop_overwrite_test(black_box(4));
    assert_eq!(r4[0], 11);

    let r5 = valid_nrvo(black_box(77));
    assert_eq!(r5[0], 77);
    assert_eq!(r5[9], 78);

    println!("all_ok");
}
