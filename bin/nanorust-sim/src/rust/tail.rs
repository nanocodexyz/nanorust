use super::ast::{Stmt, Ty};
use super::expr::Gen;

pub const TAIL_FEATURES: &str = "#![feature(rust_preserve_none_cc, explicit_tail_calls)]\n#![allow(incomplete_features)]\n";

pub const TAIL_ITEMS: &str = r#"pub mod pn {
    use super::mix;

    pub type Step = extern "rust-preserve-none" fn(u64, u64, u8, &Table) -> u64;

    pub struct Table(pub [Step; 4]);

    pub static TABLE: Table = Table([step0, step1, step2, step3]);

    pub extern "rust-preserve-none" fn wide(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, i: u64, j: u64) -> u64 {
        mix(mix(mix(a, b.rotate_left(1)), mix(c ^ d.rotate_left(2), e)), mix(f.wrapping_sub(g), i ^ j.rotate_left(9)))
    }

    pub extern "rust-preserve-none" fn mixed(a: u8, b: u64, c: u16, d: u32, e: bool, f: u128, x: f64, g: u64, y: f32, i: i8) -> u64 {
        let folded = (f >> 64) as u64 ^ f as u64;
        let low = a as u64 | (c as u64) << 8 | (d as u64) << 24;
        mix(mix(low, b ^ folded), mix(g ^ e as u64, x.to_bits() ^ y.to_bits() as u64 ^ i as i64 as u64))
    }

    pub extern "rust-preserve-none" fn spill(a: u64, b: u64) -> u64 {
        wide(a, b, a ^ b, a >> 3, b << 3, a.wrapping_mul(b), a | b, a & b, 7)
    }

    pub extern "rust-preserve-none" fn step0(state: u64, n: u64, k: u8, t: &Table) -> u64 {
        if n == 0 {
            return state;
        }
        let next = mix(state, n ^ k as u64);
        become (t.0[(next % 4) as usize])(next, n - 1, k.wrapping_add(3), t)
    }

    pub extern "rust-preserve-none" fn step1(state: u64, n: u64, k: u8, t: &Table) -> u64 {
        if n == 0 {
            return state ^ 1;
        }
        become step2(state.rotate_left(k as u32 % 64) ^ n, n - 1, k ^ 0x5a, t)
    }

    pub extern "rust-preserve-none" fn step2(state: u64, n: u64, k: u8, t: &Table) -> u64 {
        if n % 7 == 3 {
            let side = wide(state, n, k as u64, state >> 3, n << 2, state ^ n, 11, 13, 17);
            return step0(side, n - 1, k, t) ^ side.rotate_left(5);
        }
        if n == 0 {
            return state.wrapping_mul(3);
        }
        become (t.0[(k % 4) as usize])(state.wrapping_add(n), n - 1, k.wrapping_mul(5), t)
    }

    pub extern "rust-preserve-none" fn step3(state: u64, n: u64, k: u8, t: &Table) -> u64 {
        if n == 0 {
            return state.rotate_right(9);
        }
        let folded = mixed(k, state, n as u16, (state >> 32) as u32, n & 1 == 1, (state as u128) << 3, n as f64, state ^ 5, k as f32, k as i8);
        become step0(folded, n - 1, k ^ 0x11, t)
    }

    #[inline(never)]
    pub fn hold(seed: u64, n: u64) -> u64 {
        let a = seed.rotate_left(3);
        let b = seed ^ 0x55;
        let c = seed.wrapping_mul(7);
        let d = n ^ 0xaa;
        let x = seed as f64 * 0.5;
        let r = step0(seed, n, seed as u8, &TABLE);
        let s = spill(r, a);
        mix(mix(r ^ s, a ^ b), mix(c ^ d, x.to_bits()))
    }

    pub extern "rust-preserve-none" fn deep(n: u64, base: usize) -> u64 {
        let here = std::hint::black_box(0u8);
        let at = &here as *const u8 as usize;
        if n == 0 {
            return (base.abs_diff(at) < 4096) as u64;
        }
        become deep(n - 1, base)
    }

    #[inline(never)]
    pub fn depth(n: u64) -> u64 {
        let anchor = std::hint::black_box(0u8);
        deep(n, &anchor as *const u8 as usize)
    }

    #[inline(never)]
    pub fn guarded(seed: u64, n: u64) -> u64 {
        let pad: [u64; 64] = std::hint::black_box(core::array::from_fn(|i| seed.rotate_left(i as u32) ^ n));
        let w = wide(seed, n, 2, 3, 4, 5, 6, 7, 8);
        let r = std::panic::catch_unwind(move || if n < 4000 { panic!("guarded {}", n) } else { w });
        w ^ r.unwrap_or(17) ^ pad[(n % 64) as usize]
    }

    #[inline(never)]
    pub fn odd128(a: u64, b: u128, c: u64, d: Option<i128>, e: u64) -> u64 {
        let folded = d.map_or(e, |v| v as u64 ^ (v >> 64) as u64);
        mix(mix(a ^ c.rotate_left(9), (b >> 64) as u64 ^ b as u64), mix(folded, e))
    }

    pub struct Spilled(pub u64, pub u64);

    impl core::fmt::Display for Spilled {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            let value = spill(self.0, self.1);
            write!(f, "{value:x}")
        }
    }

    pub struct Shown(pub u64, pub u8);

    impl core::fmt::Display for Shown {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            let first = wide(self.0, self.0 >> 7, self.1 as u64, 3, 5, self.0 ^ 9, 7, 1, 2);
            let second = mixed(self.1, self.0, self.0 as u16, 9, self.1 & 1 == 1, self.0 as u128 * 3, 1.5, 4, 2.5, self.1 as i8);
            let third = spill(self.0, u64::from(self.1));
            write!(f, "{first:x}:{second:x}:{third:x}")
        }
    }
}
"#;

const TAIL_WIDE: &str = "*h = mix(*h, pn::wide(x, y, x ^ y, x >> 1, y << 1, x.wrapping_add(y), 5, x | 1, y & 7));";
const TAIL_MIXED: &str = "*h = mix(*h, pn::mixed(x as u8, y, (x >> 8) as u16, (y >> 3) as u32, x & 1 == 1, (x as u128) << 64 | y as u128, x as f64 * 0.25, y ^ 3, (y % 1000) as f32, (x >> 13) as i8));";
const TAIL_CHAIN: &str = "*h = mix(*h, pn::step0(x, y % 2000, x as u8, &pn::TABLE));";
const TAIL_HOLD: &str = "*h = mix(*h, pn::hold(x, y % 2000));";
const TAIL_GUARDED: &str = "*h = mix(*h, pn::guarded(x, y % 2000));";
const TAIL_DEPTH: &str = "*h = mix(*h, pn::depth(1000 + y % 1000));";
const TAIL_ODD: &str =
    "*h = mix(*h, pn::odd128(x, (x as u128) << 64 | y as u128, y, if x & 1 == 1 { Some(y as i128 - 5) } else { None }, x ^ y));";
const TAIL_SHOWN: &str = "let text = format!(\"{}|{}|{}|{}\", pn::Shown(x, y as u8), y, pn::Spilled(x, y), pn::Shown(y, x as u8)); *h = mix(*h, text.bytes().fold(text.len() as u64, |a, b| a.rotate_left(5) ^ b as u64));";

impl Gen {
    pub fn tail_stmt(&mut self, out: &mut Vec<Stmt>) {
        let body = *self.prng.pick(&[
            TAIL_WIDE,
            TAIL_MIXED,
            TAIL_CHAIN,
            TAIL_HOLD,
            TAIL_GUARDED,
            TAIL_DEPTH,
            TAIL_ODD,
            TAIL_SHOWN,
        ]);
        self.tail_line(body.to_string(), out);
    }

    pub fn tail_probe(&mut self, out: &mut Vec<Stmt>) {
        self.tail_line(
            [
                TAIL_WIDE,
                TAIL_MIXED,
                TAIL_CHAIN,
                TAIL_HOLD,
                TAIL_GUARDED,
                TAIL_DEPTH,
                TAIL_ODD,
                TAIL_SHOWN,
            ]
            .join(" "),
            out,
        );
    }

    fn tail_line(&mut self, body: String, out: &mut Vec<Stmt>) {
        let x = self.expr(&Ty::u64(), 2);
        let y = self.expr(&Ty::u64(), 2);
        out.push(Stmt::line(format!("{{ let x: u64 = $0; let y: u64 = $1; {body} }}"), vec![x, y]));
    }
}
