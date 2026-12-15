// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

#[inline(never)]
fn fa(a: i16, b: i128, c: u128, d: u64, e: i128, f: u64, g: f32) -> f32 {
    let _ = (a, b, c, d, e, f);
    g
}

#[inline(never)]
fn ta(g_bits: u32, salt: u64) -> u32 {
    let g = f32::from_bits(g_bits);
    let out = fa(
        salt as i16,
        -(salt as i128) - 1,
        (salt as u128).wrapping_mul(0x0123_4567_89ab_cdef_u128),
        salt ^ 0x5555_aaaa,
        ((salt as i128) << 64) | 0x1122_3344_5566_7788_i128,
        salt.wrapping_add(99),
        g,
    );
    out.to_bits()
}

fn main() {
    assert_eq!(ta(0x3f80_0000, 7), 0x3f80_0000);
    assert_eq!(ta(0xbf80_0000, 42), 0xbf80_0000);
    assert_eq!(ta(0x4049_0fdb, 12345), 0x4049_0fdb);
}
