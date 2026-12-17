// RUN: %rustc --crate-type bin -C opt-level=0 %backend -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"
// RUN: %rustc --crate-type lib -C opt-level=0 %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: %rustc --crate-type lib -C opt-level=0 %backend --emit=obj -o "%t.t2.o" "%s"
// RUN: cmp -s "%t.t1.o" "%t.t2.o"

// CHECK: fast_o0_ok: 2147483649 340282366920938463463374607431768211455 5373 42 77 1

#[derive(Clone, Copy)]
struct Big {
    a: u64,
    b: u64,
    c: u64,
    d: u64,
}

#[inline(never)]
fn take_u32_hi(x: u64, y: i32, z: u16, w: u8) -> u64 {
    x.wrapping_add(y as u64).wrapping_add(u64::from(z)).wrapping_add(u64::from(w))
}

#[inline(never)]
fn make_sret(seed: u64) -> Big {
    Big {
        a: seed.wrapping_add(1),
        b: seed.wrapping_mul(3),
        c: seed ^ 0x55aa,
        d: seed.wrapping_sub(7),
    }
}

#[inline(never)]
fn pair_ret(a: u64, b: u64) -> (u64, u64) {
    (a.wrapping_add(b), a ^ b)
}

#[inline(never)]
fn wide_math(x: u128, y: u128) -> u128 {
    let s = x.wrapping_add(y);
    let d = s.wrapping_sub(y);
    d ^ (u128::MAX ^ x)
}

#[inline(never)]
fn heavy_cfg_and_locals(n: i32, tag: u32, f: fn(u64, i32, u16, u8) -> u64) -> i64 {
    let mut s0 = n as i64;
    let mut s1 = (tag as i64) + 1;
    let mut s2 = s0 * 3 + 7;
    let mut s3 = s1 ^ s2;
    let mut s4 = s0 + s1 + s2;
    let mut s5 = s3 - s0;
    let mut s6 = s4 + 11;
    let mut s7 = s5 * 2;
    let mut s8 = s6 ^ 0x1f;
    let mut s9 = s7 + s8;
    let mut s10 = s9 - 5;
    let mut s11 = s10 + s0;
    let mut s12 = s11 ^ s1;
    let mut s13 = s12 + s2;
    let mut s14 = s13 - s3;
    let mut s15 = s14 + s4;
    let mut s16 = s15 ^ s5;
    let mut s17 = s16 + s6;
    let mut i = 0i32;
    while i < n {
        let l0 = i as i64 + 1;
        let l1 = l0 + 2;
        let l2 = l1 * 3;
        let l3 = l2 - 1;
        let l4 = l3 ^ l0;
        let l5 = l4 + l1;
        let l6 = l5 - l2;
        let l7 = l6 + l3;
        let l8 = l7 ^ l4;
        let l9 = l8 + l5;
        let l10 = l9 - l6;
        let l11 = l10 + l7;
        let l12 = l11 ^ l8;
        let l13 = l12 + l9;
        let l14 = l13 - l10;
        let l15 = l14 + l11;
        let l16 = l15 ^ l12;
        let l17 = l16 + l13;
        let l18 = l17 - l14;
        let l19 = l18 + l15;
        let pick = if (i & 1) == 0 {
            let b = make_sret((l19 as u64) ^ (i as u64));
            let c = b;
            (c.a.wrapping_add(c.b).wrapping_add(c.c).wrapping_add(c.d) & 0xff) as i64
        } else if (i & 3) == 1 {
            let (p, q) = pair_ret(l16 as u64, l17 as u64);
            ((p ^ q) & 0xff) as i64
        } else {
            let v = f(0x8000_0001u64, i, (i & 0xff) as u16, 1u8);
            (v & 0xff) as i64
        };
        match tag.wrapping_add(i as u32) & 3 {
            0 => {
                s0 += pick;
                s4 += l0;
                s8 += l4;
                s12 += l8;
                s16 += l12;
            }
            1 => {
                s1 += pick;
                s5 += l1;
                s9 += l5;
                s13 += l9;
                s17 += l13;
            }
            2 => {
                s2 += pick;
                s6 += l2;
                s10 += l6;
                s14 += l10;
            }
            _ => {
                s3 += pick;
                s7 += l3;
                s11 += l7;
                s15 += l11;
            }
        }
        i += 1;
    }
    let cond = (s0 & 1) == 0;
    let sel = if cond { s1 + s2 } else { s3 + s4 };
    s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + sel
}

#[inline(never)]
fn checked_ops(a: i32, b: i32) -> i32 {
    let x = a.checked_add(b).unwrap_or(0);
    let y = x.checked_sub(5).unwrap_or(0);
    let z = y.checked_mul(2).unwrap_or(0);
    z
}

#[inline(never)]
fn test_unwind(do_panic: bool) -> i32 {
    let res = std::panic::catch_unwind(|| {
        let _v = vec![1i32, 2, 3, 4];
        if do_panic {
            panic!("boom");
        }
        99
    });
    match res {
        Ok(v) => v,
        Err(_) => 1,
    }
}

fn main() {
    let hi = take_u32_hi(core::hint::black_box(0x8000_0001u64), 0, 0, 0);
    let w = wide_math(
        core::hint::black_box(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128),
        core::hint::black_box(0x1111_2222_3333_4444_5555_6666_7777_8888u128),
    );
    let h = heavy_cfg_and_locals(core::hint::black_box(12), core::hint::black_box(2), take_u32_hi);
    let c = checked_ops(core::hint::black_box(20), core::hint::black_box(6));
    let u = test_unwind(core::hint::black_box(true));
    let ok_flag = if h != 0 { 77 } else { 0 };
    println!("fast_o0_ok: {} {} {} {} {} {}", hi, w, h, c, ok_flag, u);
}
