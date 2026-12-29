// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_wrapping_width"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_wrapping_width"

const WORDS: [&str; 4] = ["if", "while", "let", "break"];

const fn index(s: &[u8]) -> usize {
    let x = s[0] as u32 | (s[1] as u32) << 8 | (s[s.len() - 1] as u32) << 16 | (s.len() as u32) << 24;
    (x.wrapping_mul(0x7849_be11) >> 24) as usize
}

const TABLE: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < WORDS.len() {
        let s = WORDS[i].as_bytes();
        let h = index(s);
        t[h] = (i + 1) as u8;
        i += 1;
    }
    t
};

const fn wrap(x: i8) -> i32 {
    let y = x.wrapping_add(1);
    let z = {
        let y = 0u16;
        y.wrapping_sub(1) as i32
    };
    (y as i32) + z
}

const WIDENED: u32 = 255u8.wrapping_add(1) as u32;
const MAX: u32 = u16::MAX.wrapping_mul(2) as u32;
const CHECK: i32 = wrap(127);

fn main() {
    assert!(WIDENED == 0);
    assert!(MAX == 65534);
    assert!(CHECK == 65407);
    assert!(TABLE[148] == 1);
    assert!(TABLE[49] == 2);
    assert!(TABLE[41] == 3);
    assert!(TABLE[168] == 4);
}
