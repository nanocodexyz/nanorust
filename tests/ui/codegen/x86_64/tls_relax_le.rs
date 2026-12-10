// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t" "%s"
// RUN: "%t"
// RUN: %llvm-objdump -d --disassemble-symbols=nr_tls_bump "%t" | %FileCheck "%s"

use std::cell::Cell;
use std::thread;

thread_local! {
    static COUNTER: Cell<u64> = const { Cell::new(100) };
    static ACCUM: Cell<i64> = const { Cell::new(-7) };
}

// CHECK-LABEL: <nr_tls_bump>:
// CHECK-NOT: __tls_get_addr
// CHECK: movq %fs:0x0, %rax

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn nr_tls_bump(delta: u64) -> i64 {
    let a = COUNTER.with(|c| {
        let v = c.get() + delta;
        c.set(v);
        v
    });
    let b = ACCUM.with(|c| {
        let v = c.get() + (delta as i64) * 3;
        c.set(v);
        v
    });
    (a as i64) + b
}

fn main() {
    let mut handles = Vec::new();
    for tid in 1..=8u64 {
        handles.push(thread::spawn(move || {
            let mut last = 0;
            for step in 1..=10u64 {
                last = nr_tls_bump(tid * step);
            }
            last
        }));
    }
    assert_eq!(nr_tls_bump(42), (100 + 42) + (-7 + 42 * 3));
    for (idx, h) in handles.into_iter().enumerate() {
        let tid = (idx as u64) + 1;
        let expected = (tid * 55) as i64;
        assert_eq!(h.join().unwrap(), (100 + expected) + (-7 + expected * 3));
    }
}
