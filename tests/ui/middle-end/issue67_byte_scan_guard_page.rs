// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" | %FileCheck "%s"

use std::hint::black_box;

unsafe extern "C" {
    fn mmap(a: *mut u8, l: usize, p: i32, f: i32, fd: i32, o: i64) -> *mut u8;
    fn mprotect(a: *mut u8, l: usize, p: i32) -> i32;
}

#[cfg(target_os = "macos")]
const MAP_FLAGS: i32 = 0x1002;
#[cfg(not(target_os = "macos"))]
const MAP_FLAGS: i32 = 0x22;

#[cfg(target_os = "macos")]
const PAGE: usize = 16384;
#[cfg(not(target_os = "macos"))]
const PAGE: usize = 4096;

#[inline(never)]
unsafe fn scan(p: *const u8, n: usize) -> usize {
    let mut i = 0;
    while i < n {
        if unsafe { *p.add(i) } == 0x20 {
            break;
        }
        i += 1;
    }
    i
}

// CHECK: 39
// CHECK-NEXT: 8195
fn main() {
    unsafe {
        let m = mmap(core::ptr::null_mut(), 2 * PAGE, 3, MAP_FLAGS, -1, 0);
        assert!(!m.is_null() && m as isize != -1);
        assert_eq!(mprotect(m.add(PAGE), PAGE, 0), 0);
        for tail in [1usize, 15, 16, 17, 39, 40, 41, 64] {
            let buf = m.add(PAGE - tail);
            for i in 0..tail {
                *buf.add(i) = 1;
            }
            *buf.add(tail - 1) = 0x20;
            assert_eq!(scan(black_box(buf), black_box(1000)), tail - 1);
        }
        let buf = m.add(PAGE - 40);
        for i in 0..40 {
            *buf.add(i) = 1;
        }
        *buf.add(39) = 0x20;
        println!("{}", scan(black_box(buf), black_box(1000)));
    }
    let mut big = vec![1u8; 10000];
    big[8195] = 0x20;
    println!("{}", unsafe { scan(black_box(big.as_ptr()), black_box(big.len())) });
}
