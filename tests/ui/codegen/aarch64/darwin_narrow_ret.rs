// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o2.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o2.o" | %FileCheck "%s"
// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=0 %backend --emit=obj -o "%t.o0.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o0.o" | %FileCheck "%s"

// CHECK-LABEL: <_call_narrow>:
// CHECK: uxtb w0,
// CHECK: ret
// CHECK-LABEL: <_ret_bool>:
// CHECK: {{(uxtb|cset)}} w0,
// CHECK: ret
// CHECK-LABEL: <_ret_i16>:
// CHECK: sxth w0,
// CHECK: ret
// CHECK-LABEL: <_ret_i8>:
// CHECK: sxtb w0,
// CHECK: ret
// CHECK-LABEL: <_ret_u8>:
// CHECK: uxtb w0,
// CHECK: ret

#![allow(internal_features)]
#![feature(no_core, lang_items)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for u8 {}
impl Copy for i8 {}
impl Copy for i16 {}
impl Copy for u16 {}
impl Copy for i32 {}
impl Copy for u64 {}
impl Copy for bool {}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn ret_u8(x: u64) -> u8 {
    x as u8
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn ret_i8(x: u64) -> i8 {
    x as i8
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn ret_i16(x: u64) -> i16 {
    x as i16
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn ret_bool(x: u8) -> bool {
    match x {
        7 => true,
        _ => false,
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn call_narrow(a: u64, b: u64, c: u64) -> u8 {
    let x: u8 = ret_u8(a);
    let y: i8 = ret_i8(b);
    let z: i16 = ret_i16(c);
    let ok: bool = ret_bool(x);
    if ok { y as u8 } else { z as u8 }
}
