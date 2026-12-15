// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

#![allow(unsafe_op_in_unsafe_fn)]
use core::arch::aarch64::*;

// CHECK-LABEL: <_i39_as_offset>:
// CHECK: ldp
// CHECK-NEXT: ldr
// CHECK-NEXT: orr
// CHECK-NEXT: orr
// CHECK-NEXT: cbnz
// CHECK: rev
// CHECK-NOT: cbnz
// CHECK-NOT: cbz
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn i39_as_offset(word: &[u8; 32]) -> Option<usize> {
    let (before, data) = word.split_last_chunk::<8>().unwrap();
    if !before.iter().all(|b| *b == 0) {
        return None;
    }
    Some(usize::from_be_bytes(*data))
}

pub struct PushState {
    pub code: Vec<u8>,
    pub pc: usize,
    pub stack: Vec<[u64; 4]>,
}

#[inline]
fn push_slice(stack: &mut Vec<[u64; 4]>, slice: &[u8]) -> bool {
    if slice.is_empty() {
        return true;
    }
    let n_words = slice.len().div_ceil(32);
    let new_len = stack.len() + n_words;
    if new_len > 1024 {
        return false;
    }
    unsafe {
        let dst = stack.as_mut_ptr().add(stack.len()).cast::<u64>();
        stack.set_len(new_len);
        let mut i = 0;
        let (words, partial) = slice.as_chunks::<32>();
        for word in words {
            for l in word.rchunks_exact(8) {
                dst.add(i).write(u64::from_be_bytes(l.try_into().unwrap()));
                i += 1;
            }
        }
        if partial.is_empty() {
            return true;
        }
        let limbs = partial.rchunks_exact(8);
        let rem = limbs.remainder();
        for l in limbs {
            dst.add(i).write(u64::from_be_bytes(l.try_into().unwrap()));
            i += 1;
        }
        if !rem.is_empty() {
            let mut tmp = [0u8; 8];
            tmp[8 - rem.len()..].copy_from_slice(rem);
            dst.add(i).write(u64::from_be_bytes(tmp));
            i += 1;
        }
        let m = i % 4;
        if m != 0 {
            dst.add(i).write_bytes(0, 4 - m);
        }
    }
    true
}

fn push_n<const N: usize>(st: &mut PushState) {
    let pc = st.pc;
    if push_slice(&mut st.stack, &st.code[pc..pc + N]) {
        st.pc += N;
    }
}

pub static PUSH_TABLE: [fn(&mut PushState); 16] = [
    push_n::<1>,
    push_n::<2>,
    push_n::<3>,
    push_n::<4>,
    push_n::<5>,
    push_n::<6>,
    push_n::<7>,
    push_n::<8>,
    push_n::<9>,
    push_n::<10>,
    push_n::<12>,
    push_n::<16>,
    push_n::<20>,
    push_n::<24>,
    push_n::<28>,
    push_n::<32>,
];

// CHECK-LABEL: <_i39_push20>:
// CHECK-NOT: push_slice
// CHECK-NOT: memcpy
// CHECK-NOT: memset
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn i39_push20(st: &mut PushState) {
    let pc = st.pc;
    if push_slice(&mut st.stack, &st.code[pc..pc + 20]) {
        st.pc += 20;
    }
}

#[inline]
fn sha512_round_x2(s: &mut [u64; 8], wk: [u64; 2]) {
    for &x in &wk {
        let [a, b, c, d, e, f, g, h] = *s;
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(x);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        *s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
    }
}

// CHECK-LABEL: <_i39_sha512_rounds>:
// CHECK-NOT: bl
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn i39_sha512_rounds(s: &mut [u64; 8], w: &[u64; 80]) {
    macro_rules! r2 {
        ($i:expr) => {
            sha512_round_x2(
                s,
                [
                    w[$i].wrapping_add(0x428a2f98d728ae22u64.wrapping_mul($i + 1)),
                    w[$i + 1].wrapping_add(0x7137449123ef65cdu64.wrapping_mul($i + 2)),
                ],
            );
        };
    }
    r2!(0); r2!(2); r2!(4); r2!(6); r2!(8); r2!(10); r2!(12); r2!(14);
    r2!(16); r2!(18); r2!(20); r2!(22); r2!(24); r2!(26); r2!(28); r2!(30);
    r2!(32); r2!(34); r2!(36); r2!(38); r2!(40); r2!(42); r2!(44); r2!(46);
    r2!(48); r2!(50); r2!(52); r2!(54); r2!(56); r2!(58); r2!(60); r2!(62);
    r2!(64); r2!(66); r2!(68); r2!(70); r2!(72); r2!(74); r2!(76); r2!(78);
}

// CHECK-LABEL: <_i39_swap_u64x4>:
// CHECK: ldp q
// CHECK: ldp q
// CHECK: stp q
// CHECK: stp q
// CHECK-NOT: bl
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn i39_swap_u64x4(a: *mut [u64; 4], b: *mut [u64; 4]) {
    core::ptr::swap_nonoverlapping(a, b, 1);
}

const R: u128 = 0x1000003d10u128;
const M52: u128 = 0xfffffffffffffu128;

// CHECK-LABEL: <_i39_u128_field_5x52>:
// CHECK-NOT: mov {{x[0-9]+}}, #0x0
// CHECK: and {{x[0-9]+}}, {{x[0-9]+}}, #0xfffffffffffff
// CHECK: umulh
// CHECK-NOT: mov {{x[0-9]+}}, #0x0
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn i39_u128_field_5x52(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    let a0 = a[0] as u128;
    let a1 = a[1] as u128;
    let a2 = a[2] as u128;
    let a3 = a[3] as u128;
    let a4 = a[4] as u128;
    let b0 = b[0] as u128;
    let b1 = b[1] as u128;
    let b2 = b[2] as u128;
    let b3 = b[3] as u128;
    let b4 = b[4] as u128;

    let mut d = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0;
    let mut c = a4 * b4;
    d += (c & M52) * R;
    c >>= 52;
    let t3 = d & M52;
    d >>= 52;

    d += a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;
    d += c * R;
    let t4 = d & M52;
    d >>= 52;
    let tx = t4 >> 48;
    let t4 = t4 & (M52 >> 4);

    c = a0 * b0;
    d += a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1;
    let u0 = d & M52;
    d >>= 52;
    let u0 = (u0 << 4) | tx;
    c += u0 * (R >> 4);
    let r0 = c & M52;
    c >>= 52;

    c += a0 * b1 + a1 * b0;
    d += a2 * b4 + a3 * b3 + a4 * b2;
    c += (d & M52) * R;
    d >>= 52;
    let r1 = c & M52;
    c >>= 52;

    c += a0 * b2 + a1 * b1 + a2 * b0;
    d += a3 * b4 + a4 * b3;
    c += (d & M52) * R;
    d >>= 52;
    let r2 = c & M52;
    c >>= 52;

    c += d * R + t3;
    let r3 = c & M52;
    c >>= 52;

    c += t4;
    [r0 as u64, r1 as u64, r2 as u64, r3 as u64, c as u64]
}

// CHECK-LABEL: <_i39_vcombine_u8>:
// CHECK-NEXT: zip1.2d v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vcombine_u8(a: uint8x8_t, b: uint8x8_t) -> uint8x16_t {
    vcombine_u8(a, b)
}

// CHECK-LABEL: <_i39_vcvtnq_s32_f32>:
// CHECK-NEXT: fcvtns.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vcvtnq_s32_f32(a: float32x4_t) -> int32x4_t {
    vcvtnq_s32_f32(a)
}

// CHECK-LABEL: <_i39_vcvtnq_s64_f64>:
// CHECK-NEXT: fcvtns.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vcvtnq_s64_f64(a: float64x2_t) -> int64x2_t {
    vcvtnq_s64_f64(a)
}

// CHECK-LABEL: <_i39_vget_high_u8>:
// CHECK-NEXT: mov d0, v0[1]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vget_high_u8(a: uint8x16_t) -> uint8x8_t {
    vget_high_u8(a)
}

// CHECK-LABEL: <_i39_vmaxnm_f32>:
// CHECK: fmaxnm.4s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vmaxnm_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    vmaxnm_f32(a, b)
}

// CHECK-LABEL: <_i39_vminnm_f32>:
// CHECK: fminnm.4s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vminnm_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    vminnm_f32(a, b)
}

// CHECK-LABEL: <_i39_vmlal_u32>:
// CHECK-NEXT: umlal.2d v0, v1, v2
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vmlal_u32(c: uint64x2_t, a: uint32x2_t, b: uint32x2_t) -> uint64x2_t {
    vmlal_u32(c, a, b)
}

// CHECK-LABEL: <_i39_vmovl_u8>:
// CHECK-NEXT: ushll.8h v0, v0, #0x0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vmovl_u8(a: uint8x8_t) -> uint16x8_t {
    vmovl_u8(a)
}

// CHECK-LABEL: <_i39_vmovn_u16>:
// CHECK-NEXT: uzp1.16b v0, v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vmovn_u16(a: uint16x8_t) -> uint8x8_t {
    vmovn_u16(a)
}

// CHECK-LABEL: <_i39_vmull_u32>:
// CHECK-NEXT: umull.2d v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vmull_u32(a: uint32x2_t, b: uint32x2_t) -> uint64x2_t {
    vmull_u32(a, b)
}

// CHECK-LABEL: <_i39_vqmovn_u16>:
// CHECK-NEXT: uqxtn.8b v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vqmovn_u16(a: uint16x8_t) -> uint8x8_t {
    vqmovn_u16(a)
}

// CHECK-LABEL: <_i39_vrbitq_u8>:
// CHECK-NEXT: rbit.16b v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrbitq_u8(a: uint8x16_t) -> uint8x16_t {
    vrbitq_u8(a)
}

// CHECK-LABEL: <_i39_vrecpeq_f32>:
// CHECK-NEXT: frecpe.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrecpeq_f32(a: float32x4_t) -> float32x4_t {
    vrecpeq_f32(a)
}

// CHECK-LABEL: <_i39_vrecpeq_f64>:
// CHECK-NEXT: frecpe.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrecpeq_f64(a: float64x2_t) -> float64x2_t {
    vrecpeq_f64(a)
}

// CHECK-LABEL: <_i39_vrndnq_f32>:
// CHECK-NEXT: frintn.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrndnq_f32(a: float32x4_t) -> float32x4_t {
    vrndnq_f32(a)
}

// CHECK-LABEL: <_i39_vrndnq_f64>:
// CHECK-NEXT: frintn.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrndnq_f64(a: float64x2_t) -> float64x2_t {
    vrndnq_f64(a)
}

// CHECK-LABEL: <_i39_vrsqrteq_f32>:
// CHECK-NEXT: frsqrte.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrsqrteq_f32(a: float32x4_t) -> float32x4_t {
    vrsqrteq_f32(a)
}

// CHECK-LABEL: <_i39_vrsqrteq_f64>:
// CHECK-NEXT: frsqrte.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vrsqrteq_f64(a: float64x2_t) -> float64x2_t {
    vrsqrteq_f64(a)
}

// CHECK-LABEL: <_i39_vshrn_n_u16>:
// CHECK-NEXT: shrn.8b v0, v0, #0x4
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vshrn_n_u16(a: uint16x8_t) -> uint8x8_t {
    vshrn_n_u16::<4>(a)
}

// CHECK-LABEL: <_i39_vtbl1_u8>:
// CHECK: tbl.16b v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn i39_vtbl1_u8(t: uint8x8_t, i: uint8x8_t) -> uint8x8_t {
    vtbl1_u8(t, i)
}
