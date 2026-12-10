// RUN: %rustc %backend --edition=2024 -Copt-level=1 "%s" -o "%t.o1" && "%t.o1" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=2 "%s" -o "%t.o2" && "%t.o2" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t.o3" && "%t.o3" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=1 -Zmir-opt-level=0 "%s" -o "%t.m0.o1" && "%t.m0.o1" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=2 -Zmir-opt-level=0 "%s" -o "%t.m0.o2" && "%t.m0.o2" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=3 -Zmir-opt-level=0 "%s" -o "%t.m0.o3" && "%t.m0.o3" | %FileCheck "%s"

// CHECK: 7

#![feature(custom_mir, core_intrinsics)]
use core::intrinsics::mir::*;

const C: i128 = 9;

#[custom_mir(dialect = "runtime", phase = "initial")]
pub fn f(mut a: i64, b: i64, mut t: i64) -> i32 {
    mir! {
        let p: *const i64;
        let s: u32;
        let x: i64;
        let k: i128;
        {
            s = 1_u32;
            Goto(bb3)
        }
        bb3 = {
            x = !a;
            a = b;
            match s { 1 => bb6, _ => bb5 }
        }
        bb5 = {
            s = 1_u32;
            Goto(bb3)
        }
        bb6 = {
            k = C;
            p = core::ptr::addr_of!(t);
            match k { C => bb7, _ => bb5 }
        }
        bb7 = {
            RET = 7_i32;
            match k { 1 => bb6, C => bb9, _ => bb5 }
        }
        bb9 = {
            match k { C => bb17, _ => bb14 }
        }
        bb14 = { Return() }
        bb17 = {
            (*p) = x;
            match k { 0 => bb14, 1 => bb17, 3 => bb9, C => bb14, _ => bb22 }
        }
        bb22 = {
            k = C;
            p = core::ptr::addr_of!(t);
            match k { C => bb7, _ => bb5 }
        }
    }
}

pub fn main() {
    println!("{}", f(std::hint::black_box(1), std::hint::black_box(5), 0));
}
