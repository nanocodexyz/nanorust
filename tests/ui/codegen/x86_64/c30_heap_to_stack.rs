// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

// CHECK-LABEL: <box_pair_sum>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn box_pair_sum(x: u64, y: u64) -> u64 {
    let b = Box::new((x, y));
    b.0.wrapping_add(b.1)
}

// CHECK-LABEL: <escape_box_into_raw>:
// CHECK: __rust_alloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn escape_box_into_raw(x: u64) -> *mut u64 {
    Box::into_raw(Box::new(x))
}

// CHECK-LABEL: <loop_local_box>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn loop_local_box(n: u64) -> u64 {
    let mut acc = 0u64;
    for i in 0..n {
        let b = Box::new(i.wrapping_mul(3).wrapping_add(1));
        acc = acc.wrapping_add(*b);
    }
    acc
}

// CHECK-LABEL: <loop_local_vec>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn loop_local_vec(n: u64) -> u64 {
    let mut total = 0u64;
    for i in 0..n {
        let mut v = Vec::with_capacity(4);
        v.push(i);
        v.push(i.wrapping_add(1));
        v.push(i.wrapping_add(2));
        for x in &v {
            total = total.wrapping_add(*x);
        }
    }
    total
}

// CHECK-LABEL: <string_push_len>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn string_push_len(n: usize) -> usize {
    let mut s = String::with_capacity(32);
    s.push_str("hello ");
    s.push_str("world");
    s.len() + n
}

// CHECK-LABEL: <vec_cap_push_index>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn vec_cap_push_index(a: u64, b: u64, c: u64) -> u64 {
    let mut v = Vec::with_capacity(4);
    v.push(a);
    v.push(b);
    v.push(c);
    v[0].wrapping_add(v[1]).wrapping_add(v[2])
}

// CHECK-LABEL: <vec_cap_push_iter_sum>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn vec_cap_push_iter_sum(a: u64, b: u64, c: u64) -> u64 {
    let mut v = Vec::with_capacity(4);
    v.push(a);
    v.push(b);
    v.push(c);
    let mut sum = 0u64;
    for x in &v {
        sum = sum.wrapping_add(*x);
    }
    sum
}

// CHECK-LABEL: <vec_zeroed_sum>:
// CHECK-NOT: __rust_alloc
// CHECK-NOT: __rust_dealloc
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn vec_zeroed_sum(idx: usize, val: u64) -> u64 {
    let mut v = vec![0u64; 8];
    v[idx & 7] = val;
    v.iter().copied().sum()
}

fn main() {
    assert_eq!(box_pair_sum(10, 32), 42);
    assert_eq!(vec_cap_push_index(11, 22, 33), 66);
    assert_eq!(vec_cap_push_iter_sum(100, 200, 300), 600);
    assert_eq!(vec_zeroed_sum(3, 99), 99);
    assert_eq!(vec_zeroed_sum(15, 77), 77);
    assert_eq!(string_push_len(5), 16);
    assert_eq!(loop_local_box(10), 145);
    assert_eq!(loop_local_vec(5), 45);
    let raw = escape_box_into_raw(12345);
    unsafe {
        assert_eq!(*raw, 12345);
        drop(Box::from_raw(raw));
    }
}
