// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::arch::{asm, global_asm};
use std::sync::atomic::{AtomicU8, Ordering};

global_asm!(
    ".globl nr_five",
    "nr_five:",
    "mov eax, 5",
    "ret",
    ".globl nr_add_const",
    "nr_add_const:",
    "lea eax, [rdi + {k}]",
    "ret",
    k = const 37,
);

global_asm!(
    ".globl nr_call_rust",
    "nr_call_rust:",
    "jmp {target}",
    target = sym rust_helper,
);

extern "C" fn rust_helper(x: u32) -> u32 {
    x * 10 + 1
}

unsafe extern "C" {
    fn nr_five() -> u32;
    fn nr_add_const(x: u32) -> u32;
    fn nr_call_rust(x: u32) -> u32;
}

#[repr(align(65536))]
struct Big(u8);

#[inline(never)]
fn check_align64k(v: u8) -> (usize, u8) {
    let b = Big(v);
    let addr = (&b as *const Big) as usize;
    let out = std::hint::black_box(&b).0;
    (addr, out)
}

#[inline(never)]
fn check_irp() -> u64 {
    let r: u64;
    unsafe {
        asm!(
            "xor {r}, {r}",
            ".irp n,1,2,3",
            r"add {r}, \n",
            ".endr",
            ".irpc d, 12",
            r"add {r}, \d",
            ".endr",
            ".rept 2",
            "add {r}, 5",
            ".endr",
            r = out(reg) r,
        );
    }
    r
}

#[used]
#[unsafe(link_section = ".mysect")]
static GUARD: AtomicU8 = AtomicU8::new(0);

fn main() {
    assert_eq!(unsafe { nr_five() }, 5);
    assert_eq!(unsafe { nr_add_const(5) }, 42);
    assert_eq!(unsafe { nr_call_rust(4) }, 41);
    assert_eq!(check_irp(), 19);
    let (addr, val) = check_align64k(77);
    assert_eq!(addr % 65536, 0);
    assert_eq!(val, 77);
    assert_eq!(GUARD.load(Ordering::Relaxed), 0);
    GUARD.store(9, Ordering::Relaxed);
    assert_eq!(GUARD.load(Ordering::Relaxed), 9);
}
