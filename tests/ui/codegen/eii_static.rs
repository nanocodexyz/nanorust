// RUN: %rustc --edition=2024 -O %backend -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s" --check-prefix=RUNOUT
// RUN: %rustc --target aarch64-apple-darwin --edition=2024 -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump -t "%t.darwin.o" | %FileCheck "%s" --check-prefix=MACHO

#![allow(incomplete_features)]
#![feature(extern_item_impls)]
use std::cell::UnsafeCell;

struct SyncCell(UnsafeCell<u64>);
unsafe impl Sync for SyncCell {}

#[eii(hello)]
static HELLO: u64;

#[hello]
static HELLO_IMPL: u64 = 5;

#[eii(cell_st)]
static CELL: SyncCell;

#[cell_st]
static CELL_IMPL: SyncCell = SyncCell(UnsafeCell::new(7));

#[inline(never)]
fn check_mut_alias() -> (u64, u64, u64) {
    unsafe {
        let a = *CELL.0.get();
        *CELL_IMPL.0.get() = 42;
        let b = *CELL.0.get();
        *CELL.0.get() = 99;
        let c = *CELL_IMPL.0.get();
        (a, b, c)
    }
}

fn main() {
    println!("{HELLO_IMPL}");
    println!("{HELLO}");
    assert_eq!(core::hint::black_box(&raw const HELLO_IMPL), core::hint::black_box(&raw const HELLO));
    assert_eq!(core::hint::black_box(&raw const CELL_IMPL), core::hint::black_box(&raw const CELL));
    let (a, b, c) = check_mut_alias();
    println!("{a} {b} {c}");
}

// RUNOUT: 5
// RUNOUT-NEXT: 5
// RUNOUT-NEXT: 7 42 99

// MACHO-DAG: [[HELLO_ADDR:[0-9a-f]+]] g     O __TEXT,__const{{.*}}HELLO_IMPL
// MACHO-DAG: [[HELLO_ADDR]] g     O __TEXT,__const{{.*}}5HELLO
// MACHO-DAG: [[CELL_ADDR:[0-9a-f]+]] g     O __DATA,__data{{.*}}4CELL
// MACHO-DAG: [[CELL_ADDR]] g     O __DATA,__data{{.*}}CELL_IMPL
