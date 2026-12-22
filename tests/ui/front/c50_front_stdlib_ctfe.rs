// RUN: rm -rf "%t" && mkdir -p "%t/ws/seed/src" "%t/ws/app/src" "%t/home" "%t/target"
// RUN: printf '[workspace]\nmembers = ["seed", "app"]\nresolver = "2"\n\n[profile.dev.package.seed]\nopt-level = 2\n' > "%t/ws/Cargo.toml"
// RUN: printf '[package]\nname = "seed"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/ws/seed/Cargo.toml"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nseed = { path = "../seed" }\n' > "%t/ws/app/Cargo.toml"
// RUN: printf 'pub fn seeded() -> u64 { 1 }\n' > "%t/ws/seed/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/ws/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); log="$2/build.log"; env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 CARGO_TARGET_DIR="$2/target" "$1" build --manifest-path "$2/ws/Cargo.toml" --cold-front --trace-rustc --no-store -j 1 >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; grep -q "crate=seed.*reason=ineligible: opt-level=2" "$log"; ! grep -q "crate=app" "$log"; "$2/target/debug/app"' _ "%nanorust" "%t" | FileCheck "%s"
// CHECK: 4 7 18 42 hi:world 3 15 10 1 77

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::num::NonZeroU32;
use std::path::Path;
use std::sync::Arc;

const BASELINES: [u32; 8] = [0, 4, 8, 16, 32, 48, 64, 96];

#[derive(Clone, Copy)]
enum Mode {
    Fast,
    Normal,
    Deep,
}

impl Mode {
    const fn weight(self) -> u32 {
        match self {
            Self::Fast | Self::Normal => 9,
            Self::Deep => 8,
        }
    }
}

const fn code_table<const N: usize>(baselines: &[u32], shift: u32) -> [u8; N] {
    let mut table = [0_u8; N];
    let mut value = 0;
    while value < N {
        let mut code = 0;
        while code + 1 < baselines.len() && baselines[code + 1] <= value as u32 + shift {
            code += 1;
        }
        table[value] = code as u8;
        value += 1;
    }
    table
}

static SMALL_CODES: [u8; 64] = code_table(&BASELINES, 0);
static LARGE_CODES: [u8; 128] = code_table(&BASELINES, 3);
const COMBINED_WEIGHT: u32 = Mode::Fast.weight() + Mode::Normal.weight();

#[derive(Default)]
struct Counter {
    val: u64,
}

trait Producer {
    type Item;
    fn produce(&self) -> Self::Item;
}

struct Seven;
impl Producer for Seven {
    type Item = u64;
    fn produce(&self) -> u64 {
        77
    }
}

fn read_assoc<P>(p: &P) -> u64
where
    P: Producer,
    P::Item: Into<u64>,
{
    p.produce().into()
}

fn index_boxed<T: Copy>(items: &Box<[T]>, idx: usize) -> T {
    items[idx]
}

fn main() {
    let _ = seed::seeded();
    let c1 = SMALL_CODES[35];
    let c2 = LARGE_CODES[100];

    let mut map: BTreeMap<Box<str>, u64> = BTreeMap::new();
    map.insert(String::from("alpha").into_boxed_str(), 42);
    let mval = *map.get("alpha").unwrap();

    let b: Cow<'_, str> = Cow::Borrowed("hi");
    let o: Cow<'_, str> = Cow::Owned(String::from("world"));
    let b2 = b.clone();
    let o2 = o.clone();
    let dbg_ok = format!("{:?}:{:?}", b2, o2) == r#""hi":"world""#;
    let pair_str = if dbg_ok {
        format!("{}:{}", b2, o2)
    } else {
        String::from("bad")
    };

    let mut comp_count = 0usize;
    for comp in Path::new("a/b/c").components() {
        if !comp.as_os_str().is_empty() {
            comp_count += 1;
        }
    }

    let folded = [1u64, 2, 3, 4, 5].iter().fold(0u64, |acc, &x| acc + x);
    let mut sum_fe = 0u64;
    [2u64, 3, 5].iter().for_each(|&x| sum_fe += x);

    let nz = NonZeroU32::new(7).unwrap();
    let frac_ok = usize::from((3.25f64.fract() - 0.25).abs() < 1e-9 && nz.get() == 7);
    let last_part = "x:y:z".split(':').next_back().unwrap();
    let arc_def: Arc<Counter> = Arc::default();
    let boxed_arr: Box<[u64]> = vec![10u64, 77u64].into_boxed_slice();
    let assoc_v = if last_part == "z" && arc_def.val == 0 && index_boxed(&boxed_arr, 1) == 77 {
        read_assoc(&Seven)
    } else {
        0
    };

    println!(
        "{} {} {} {} {} {} {} {} {} {}",
        c1, c2, COMBINED_WEIGHT, mval, pair_str, comp_count, folded, sum_fe, frac_ok, assoc_v
    );
}
