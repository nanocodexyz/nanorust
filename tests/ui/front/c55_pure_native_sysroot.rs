// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home" "%t/exp1" "%t/exp2"
// RUN: printf '[package]\nname = "c55_pure_native_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; FRONT="$(dirname "$1")/nanorust-front"; env -i HOME="$HOME" PATH="/usr/bin:/bin" NANORUST_MAX_THREADS=2 "$FRONT" export-sysroot --out "$2/exp1"; env -i HOME="$HOME" PATH="/usr/bin:/bin" NANORUST_MAX_THREADS=1 "$FRONT" export-sysroot --out "$2/exp2"; for f in "$2/exp1"/*.nrx; do b=$(basename "$f"); cmp -s "$f" "$2/exp2/$b" || { echo "DIFF $b"; exit 1; }; done' _ "%nanorust" "%t"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH="/usr/bin:/bin" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: sh -c 'set -eu; d=$(dirname "$(find "$2/home/sysroot-export" -name "core-*.nrx" | head -n 1)"); mv "$d" "$(dirname "$d")/native-legacy"; python3 "$3" "$(dirname "$d")/native-legacy"; env -i HOME="$HOME" PATH="/usr/bin:/bin" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target2" NANORUST_STORE="$2/store2" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t" "%S/Inputs/downgrade_nrx.py"
// RUN: sh -c 'set -eu; core=$(find "$1/home/sysroot-export" -name "core-*.nrx" -not -path "*native-legacy*" | head -n 1); python3 -c "import sys; b=open(sys.argv[1],\"rb\").read(12); assert int.from_bytes(b[8:12],\"little\")==2" "$core"' _ "%t"
// RUN: sh -c 'set -eu; ls "$1/home/sysroot-export"/native-*/core-*.nrx "$1/home/sysroot-export"/native-*/alloc-*.nrx "$1/home/sysroot-export"/native-*/std-*.nrx >/dev/null' _ "%t"
// RUN: "%t/target/debug/c55_pure_native_sysroot" "%t/probe.txt" hello | FileCheck "%s"
// CHECK: c55-pure-native-sysroot-ok

use std::collections::{BTreeMap, HashMap};
use std::process::{Command, ExitCode};
use std::sync::{Arc, Mutex};
use std::time::Duration;

static SHARED_POOL: Mutex<Vec<u32>> = Mutex::new(Vec::new());

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    assert_eq!(args.len(), 2);
    assert_eq!(args[1], "hello");

    let mut v = vec![10u32, 20, 30];
    assert!(v == &[10u32, 20, 30][..]);
    let t1 = (1u32, String::from("ok"));
    let t2 = (1u32, String::from("ok"));
    assert_eq!(t1, t2);
    v.push(40);

    let nested = vec![vec![1u32, 2], vec![3, 4]];
    let flat: Vec<u32> = nested.into_iter().flatten().map(|x| x * 2).collect();
    assert_eq!(flat, vec![2u32, 4, 6, 8]);

    let mut map: HashMap<String, u32> = HashMap::new();
    *map.entry(String::from("k")).or_insert(5) += 7;
    assert_eq!(map.get("k").copied(), Some(12u32));

    let mut bmap: BTreeMap<u32, u32> = BTreeMap::new();
    bmap.insert(2, 20);
    bmap.insert(1, 10);
    assert_eq!(bmap.get(&1).copied(), Some(10u32));

    let shared = Arc::new(String::from("arc-val"));
    let shared_clone = Arc::clone(&shared);
    let mut scoped_sum = 0u32;
    std::thread::scope(|s| {
        let h = s.spawn(|| {
            if let Ok(mut g) = SHARED_POOL.lock() {
                g.push(42);
            }
            shared_clone.len() as u32
        });
        scoped_sum = h.join().unwrap();
    });
    assert_eq!(scoped_sum, 7);
    assert_eq!(SHARED_POOL.lock().unwrap().as_slice(), &[42u32][..]);

    let caught = std::panic::catch_unwind(|| 99u32).unwrap();
    assert_eq!(caught, 99);
    assert!(Duration::MAX > Duration::ZERO);

    let bslice: &[u8] = b"alpha.beta";
    assert!(bslice.ends_with(b"beta"));

    std::fs::write(&args[0], "native-fs-ok").unwrap();
    let got = std::fs::read_to_string(&args[0]).unwrap();
    assert_eq!(got, "native-fs-ok");

    let out = Command::new("/bin/echo").arg("cmd-ok").output().unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "cmd-ok");

    println!("c55-pure-native-sysroot-ok");
    ExitCode::SUCCESS
}
