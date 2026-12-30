// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w8_turnlog_smolgen_schema"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w8_turnlog_smolgen_schema" | FileCheck "%s"
// CHECK: into_ok
// CHECK: hex_color_ok
// CHECK: bitflags_ok
// CHECK: let_else_ctfe_ok
use std::path::PathBuf;

fn from_path(p: PathBuf) -> String {
    p.into_os_string().into_string().unwrap_or_default()
}

fn hex_color(text: &str) -> Option<(u8, u8, u8)> {
    if !text.starts_with('#') || text.len() != 7 {
        return None;
    }
    let channel = |range: std::ops::Range<usize>| u8::from_str_radix(text.get(range)?, 16).ok();
    Some((channel(1..3)?, channel(3..5)?, channel(5..7)?))
}

#[derive(Clone, Copy)]
struct Flags(u32);

impl Flags {
    const A: Self = Self(1);
    const B: Self = Self(2);
    const C: Self = Self(4);
    const ALL: Self = Self(Self::A.0 | Self::B.0 | Self::C.0);
}

struct Wrapper(String);

impl From<&str> for Wrapper {
    fn from(s: &str) -> Self {
        Wrapper(s.to_owned())
    }
}

fn accept_wrapper(w: Wrapper) -> String {
    w.0
}

const fn checked_enc(bytes: usize) -> Option<usize> {
    let Some(complete) = (bytes / 3).checked_mul(4) else {
        return None;
    };
    let rem = bytes % 3;
    if rem == 0 {
        Some(complete)
    } else {
        complete.checked_add(rem + 1)
    }
}

const ENC_16: usize = match checked_enc(16) {
    Some(n) => n,
    None => panic!("overflow"),
};

const fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

const EPOCH_DAY: i64 = days_from_civil(1970, 1, 1);
const MIN_DAY: i64 = days_from_civil(-9999, 1, 1);

fn main() {
    let p = PathBuf::from("/tmp/test");
    let s = from_path(p);
    assert_eq!(s, "/tmp/test");
    let w: Wrapper = "hello".into();
    assert_eq!(accept_wrapper(w), "hello");
    println!("into_ok");

    let c = hex_color("#ff8040");
    assert_eq!(c, Some((255, 128, 64)));
    assert_eq!(hex_color("not_hex"), None);
    assert_eq!(hex_color("#fff"), None);
    println!("hex_color_ok");

    assert_eq!(Flags::ALL.0, 7);
    assert_eq!(Flags::A.0 | Flags::B.0, 3);
    println!("bitflags_ok");

    assert_eq!(ENC_16, 22);
    assert_eq!(EPOCH_DAY, 0);
    assert_eq!(MIN_DAY, -4_371_587);
    println!("let_else_ctfe_ok");
}
