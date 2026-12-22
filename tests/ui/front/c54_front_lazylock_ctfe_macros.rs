// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c54_front_lazylock_ctfe_macros_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c54_front_lazylock_ctfe_macros_bin" | FileCheck "%s"
// CHECK: c54-lazylock-ctfe-ok

use std::sync::{Condvar, LazyLock};
use std::sync::atomic::{AtomicU32, Ordering};

static INIT_CALLS: AtomicU32 = AtomicU32::new(0);
static SHARED_VAL: LazyLock<u64> = LazyLock::new(|| {
    INIT_CALLS.fetch_add(1, Ordering::SeqCst);
    1000 + 234
});
static COND: Condvar = Condvar::new();

fn local_lazy() -> u32 {
    static LOCAL: LazyLock<u32> = LazyLock::new(|| 55);
    *LOCAL + *LazyLock::force(&LOCAL)
}

#[derive(Clone, Copy)]
enum Mode {
    A,
    B,
    C,
    D,
    E,
}

fn mode_code(m: Mode) -> u32 {
    match m {
        Mode::A => 1,
        Mode::B => 2,
        Mode::C => 3,
        #[cfg(target_os = "linux")]
        Mode::D => 4,
        #[cfg(not(target_os = "linux"))]
        Mode::D => 40,
        Mode::E => 5,
    }
}

trait TagCode {
    const CODE: u32;
}

impl TagCode for u32 {
    const CODE: u32 = 7;
}

const BASE: usize = 3;
const TABLE: [u32; 4] = [10, 20, 30, 40];
const TOTAL_LEN: usize = BASE + TABLE.len();
const COMBINED: u32 = <u32 as TagCode>::CODE + const_check(Some(5), &[1, 2, 3]);

const fn const_check(opt: Option<u32>, xs: &[u8]) -> u32 {
    let mut acc = 0u32;
    if let Some(v) = &opt && *v > 2 {
        acc += *v;
    }
    if !xs.is_empty() {
        let bytes = acc.to_le_bytes();
        acc += bytes[0] as u32 + xs.len() as u32;
    }
    acc
}

fn main() {
    assert_eq!(*SHARED_VAL, 1234);
    assert_eq!(*SHARED_VAL, 1234);
    assert_eq!(INIT_CALLS.load(Ordering::SeqCst), 1);
    assert_eq!(local_lazy(), 110);
    COND.notify_all();

    assert_eq!(mode_code(Mode::A), 1);
    assert_eq!(mode_code(Mode::D), 4);
    assert_eq!(mode_code(Mode::E), 5);

    let arr: [u32; TOTAL_LEN] = [1; TOTAL_LEN];
    assert_eq!(arr.len(), 7);
    assert_eq!(COMBINED, 7 + 5 + 5 + 3);

    assert_eq!(macro_user::GENERATED, 321);
    println!("c54-lazylock-ctfe-ok");
}

mod macro_defs {
    macro_rules! make_val {
        ($name:ident, $v:expr) => {
            pub const $name: u32 = $v;
        };
    }
    pub(crate) use make_val;
}

mod macro_user {
    use super::macro_defs::make_val;
    make_val!(GENERATED, 321);
}
