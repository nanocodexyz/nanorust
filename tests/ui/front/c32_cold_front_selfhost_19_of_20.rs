// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c32_cold_front_selfhost_19_of_20"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c32_cold_front_selfhost_19_of_20"

use std::error::Error;
use std::io::Write;
use std::sync::Arc;

fn main() {
    let a = [10i32, 20, 30, 40];
    let b = [1i32, 2, 3, 4];
    let zipped: Vec<i32> = a.iter().zip(b.iter()).map(|(x, y)| *x + *y).collect();
    assert_eq!(zipped, vec![11, 22, 33, 44]);

    assert_eq!(a.iter().copied().min(), Some(10));
    assert_eq!(a.iter().copied().max(), Some(40));
    let empty: [i32; 0] = [];
    assert_eq!(empty.iter().copied().min(), None);
    assert_eq!(empty.iter().copied().max(), None);

    let arc = Arc::new(String::from("selfhost"));
    let s: &String = arc.as_ref();
    assert_eq!(s.as_str(), "selfhost");

    let err: Box<dyn Error + Send + Sync> = From::from("boom");
    let mut buf: Vec<u8> = Vec::new();
    write!(&mut buf, "err={}", err).unwrap();
    assert_eq!(buf.as_slice(), b"err=boom");

    let parts: &[&str] = &["a", "b", "c"];
    let mut dbg_buf: Vec<u8> = Vec::new();
    write!(&mut dbg_buf, "{:?}", parts).unwrap();
    assert_eq!(dbg_buf.as_slice(), b"[\"a\", \"b\", \"c\"]");
}
