// RUN: rm -rf "%t" && mkdir -p "%t/ws/seed/src" "%t/ws/app/src" "%t/home" "%t/target"
// RUN: printf '[workspace]\nmembers = ["seed", "app"]\nresolver = "2"\n\n[profile.dev.package.seed]\nopt-level = 2\n' > "%t/ws/Cargo.toml"
// RUN: printf '[package]\nname = "seed"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/ws/seed/Cargo.toml"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nseed = { path = "../seed" }\n' > "%t/ws/app/Cargo.toml"
// RUN: printf 'pub fn seeded() -> u64 { 1 }\n' > "%t/ws/seed/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/ws/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); log="$2/build.log"; env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 CARGO_TARGET_DIR="$2/target" "$1" build --manifest-path "$2/ws/Cargo.toml" --cold-front --trace-rustc --no-store -j 1 >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; grep -q "crate=seed.*reason=ineligible: opt-level=2" "$log"; ! grep -q "crate=app" "$log"; "$2/target/debug/app"' _ "%nanorust" "%t" | FileCheck "%s"
// CHECK: 42405 16 1 99

struct Marker;
static ZERO_STATIC: Marker = Marker;

#[derive(Clone, Copy)]
struct PairData {
    a: u64,
    b: u64,
}

impl PairData {
    const fn new(a: u64, b: u64) -> Self {
        Self { a, b }
    }

    const fn diff_borrow(&self) -> (u64, u64) {
        let (d, b1) = self.a.overflowing_sub(self.b);
        (d, b1 as u64)
    }
}

const fn nibble(digit: u8) -> u8 {
    match digit {
        b'0'..=b'9' => digit - b'0',
        b'a'..=b'f' => digit - b'a' + 10,
        b'A'..=b'F' => digit - b'A' + 10,
        _ => panic!("hex digit"),
    }
}

const fn parse_hex_u16(s: &str) -> u64 {
    let bytes = s.as_bytes();
    assert!(bytes.len() == 4);
    let mut acc = 0u64;
    let mut i = 0usize;
    while i < 4 {
        acc = (acc << 4) | nibble(bytes[i]) as u64;
        i += 1;
    }
    acc
}

const TABLE_ENTRY: PairData = {
    let a = parse_hex_u16("a5A5");
    let b = parse_hex_u16("0010");
    let base = PairData::new(a, b);
    let (d, _) = base.diff_borrow();
    PairData { a: d.wrapping_add(b), b }
};

fn use_uninit_tuple(flag: bool) -> u64 {
    let (val, _): (u64, u64);
    if flag {
        val = 99;
    } else {
        val = 11;
    }
    val
}

fn main() {
    let _ = seed::seeded();
    let _m: &Marker = &ZERO_STATIC;
    let (_, borrow) = PairData::new(1, 5).diff_borrow();
    println!(
        "{} {} {} {}",
        TABLE_ENTRY.a,
        TABLE_ENTRY.b,
        borrow,
        use_uninit_tuple(true)
    );
}
