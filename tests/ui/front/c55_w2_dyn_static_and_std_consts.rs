// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_w2_dyn_static_and_std_consts_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w2_dyn_static_and_std_consts_bin" | FileCheck "%s"
// CHECK: c55-w2-dyn-static-consts-ok

use std::any::Any;
use std::process::ExitCode;
use std::sync::Mutex;
use std::time::{Duration, UNIX_EPOCH};

type Word = u64;
const WORD_BITS: usize = std::mem::size_of::<Word>() * 8;

static POOL: Mutex<Vec<u32>> = Mutex::new(Vec::new());
static LABEL: Mutex<&'static str> = Mutex::new("none");
static PAIRS: Mutex<[(u32, u32); 2]> = Mutex::new([(0, 0); 2]);

fn inspect_payload(p: &(dyn Any + Send)) -> &'static str {
    if let Some(s) = p.downcast_ref::<&'static str>() {
        s
    } else {
        "other"
    }
}

fn check_exit_code() -> ExitCode {
    if WORD_BITS == 64 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn main() {
    assert_eq!(WORD_BITS, 64);

    {
        let mut guard = POOL.lock().unwrap();
        guard.push(10);
        guard.push(20);
        assert_eq!(guard.len(), 2);
        assert_eq!(guard[0] + guard[1], 30);
    }
    {
        let mut g = LABEL.lock().unwrap();
        assert_eq!(*g, "none");
        *g = "ready";
        assert_eq!(*g, "ready");
    }
    {
        let mut g = PAIRS.lock().unwrap();
        assert_eq!(g[0], (0, 0));
        g[1] = (3, 4);
        assert_eq!(g[1], (3, 4));
    }

    let boxed: Box<dyn Any + Send> = Box::new("boom");
    assert_eq!(inspect_payload(boxed.as_ref()), "boom");

    let os = std::env::consts::OS;
    let arch = std::env::consts::ARCH;
    assert!(!os.is_empty());
    assert!(!arch.is_empty());

    assert!(Duration::MAX > Duration::ZERO);
    let _epoch = UNIX_EPOCH;
    let _ec = check_exit_code();

    println!("c55-w2-dyn-static-consts-ok");
}
