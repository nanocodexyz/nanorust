// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+bmi1,+bmi2 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+bmi1,+bmi2 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c51_chi_rho_step>:
// CHECK: andnq
// CHECK: rorxq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_chi_rho_step(a: u64, b: u64, c: u64) -> u64 {
    let chi = a ^ ((!b) & c);
    chi.rotate_left(17) ^ c.rotate_right(9)
}

// CHECK-LABEL: <c51_chi_rho_u32>:
// CHECK: andnl
// CHECK: rorxl
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_chi_rho_u32(a: u32, b: u32, c: u32) -> u32 {
    let chi = a ^ ((!b) & c);
    chi.rotate_left(11) ^ c.rotate_right(5)
}

// CHECK-LABEL: <c51_leaf_redzone_mix>:
// CHECK-NOT: subq {{.*}}, %rsp
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_leaf_redzone_mix(input: &[u64; 8]) -> u64 {
    let mut buf = [0u64; 8];
    for i in 0..8 {
        let a = input[i];
        let b = input[(i + 1) & 7];
        let c = input[(i + 2) & 7];
        buf[i] = a ^ ((!b) & c).rotate_left(13);
    }
    let p = buf.as_ptr();
    let mut acc = 0u64;
    for i in 0..8 {
        let v = unsafe { p.add(i).read_volatile() };
        acc ^= v.rotate_right(7);
    }
    acc
}

fn main() {
    let r64 = c51_chi_rho_step(
        black_box(0x0123_4567_89ab_cdef),
        black_box(0xfedc_ba98_7654_3210),
        black_box(0x55aa_33cc_9966_0ff0),
    );
    let r32 = c51_chi_rho_u32(
        black_box(0x1357_9bdf),
        black_box(0x2468_ace0),
        black_box(0xdead_beef),
    );
    let arr = [
        0x1111_2222_3333_4444u64,
        0x5555_6666_7777_8888,
        0x9999_aaaa_bbbb_cccc,
        0xdddd_eeee_ffff_0000,
        0x0123_4567_89ab_cdef,
        0xfedc_ba98_7654_3210,
        0x0f0f_f0f0_5a5a_a5a5,
        0x9e37_79b9_7f4a_7c15,
    ];
    let rz = c51_leaf_redzone_mix(black_box(&arr));
    println!("{r64:#018x} {r32:#010x} {rz:#018x}");
}
