// RUN: %rustc --edition=2021 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump -d --demangle "%t.o" | %FileCheck "%s" --check-prefix=ASM
// RUN: %rustc --edition=2021 -O %backend -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s" --check-prefix=OUT

use core::ptr::swap_nonoverlapping;

#[no_mangle]
#[inline(never)]
pub unsafe fn revm_swap_u64x4(stack: *mut [u64; 4], top: usize, n: usize) {
    let a = stack.add(top - 1);
    let b = stack.add(top - 1 - n);
    swap_nonoverlapping(a, b, 1);
}

#[no_mangle]
#[inline(never)]
pub unsafe fn swap_mem_u64x4(a: &mut [u64; 4], b: &mut [u64; 4]) {
    core::mem::swap(a, b);
}

#[inline(never)]
unsafe fn check_fixed<const N: usize>() {
    let mut a = [0u8; N];
    let mut b = [0u8; N];
    for i in 0..N {
        a[i] = (i as u8).wrapping_mul(3).wrapping_add(1);
        b[i] = (i as u8).wrapping_mul(7).wrapping_add(5);
    }
    let orig_a = a;
    let orig_b = b;
    swap_nonoverlapping(a.as_mut_ptr(), b.as_mut_ptr(), N);
    assert_eq!(a, orig_b);
    assert_eq!(b, orig_a);
    core::mem::swap(&mut a, &mut b);
    assert_eq!(a, orig_a);
    assert_eq!(b, orig_b);
}

#[inline(never)]
unsafe fn check_dyn(n: usize) {
    let mut a = vec![11u64; n];
    let mut b = vec![22u64; n];
    swap_nonoverlapping(a.as_mut_ptr(), b.as_mut_ptr(), n);
    assert!(a.iter().all(|&x| x == 22));
    assert!(b.iter().all(|&x| x == 11));
}

fn main() {
    unsafe {
        let mut stack: [[u64; 4]; 4] = [
            [1, 2, 3, 4],
            [5, 6, 7, 8],
            [9, 10, 11, 12],
            [13, 14, 15, 16],
        ];
        revm_swap_u64x4(stack.as_mut_ptr(), 4, 2);
        assert_eq!(stack[3], [5, 6, 7, 8]);
        assert_eq!(stack[1], [13, 14, 15, 16]);
        let (left, right) = stack.split_at_mut(2);
        swap_mem_u64x4(&mut left[0], &mut right[0]);
        assert_eq!(stack[0], [9, 10, 11, 12]);
        assert_eq!(stack[2], [1, 2, 3, 4]);
        check_fixed::<0>();
        check_fixed::<1>();
        check_fixed::<2>();
        check_fixed::<3>();
        check_fixed::<4>();
        check_fixed::<7>();
        check_fixed::<8>();
        check_fixed::<12>();
        check_fixed::<15>();
        check_fixed::<16>();
        check_fixed::<24>();
        check_fixed::<31>();
        check_fixed::<32>();
        check_fixed::<48>();
        check_fixed::<63>();
        check_fixed::<64>();
        check_fixed::<80>();
        check_dyn(0);
        check_dyn(1);
        check_dyn(5);
        check_dyn(19);
    }
    println!("swap-inline-ok");
}

// ASM-LABEL: <revm_swap_u64x4>:
// ASM-NOT: swap_nonoverlapping_bytes
// ASM-NOT: swap_nonoverlapping_chunks
// ASM: ret
// ASM-LABEL: <swap_mem_u64x4>:
// ASM-NOT: swap_nonoverlapping_bytes
// ASM-NOT: swap_nonoverlapping_chunks
// ASM: ret
// OUT: swap-inline-ok
