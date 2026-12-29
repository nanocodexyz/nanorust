// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/binpkg/src" "%t.dir/fixture/src/math/arch/x86" "%t.dir/fixture/src/math/generic" "%t.dir/out-sa1" "%t.dir/out-sa2" "%t.dir/out-sys"
// RUN: printf '[package]\nname="djs_libm_unmod"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/binpkg/Cargo.toml"
// RUN: printf 'pub fn lib_entry() -> u32 { 1 }\n' > "%t.dir/fixture/src/lib.rs"
// RUN: printf 'pub fn fma_x86() -> u32 { 1 }\n' > "%t.dir/fixture/src/math/arch/x86/fma.rs"
// RUN: printf 'pub mod x86;\n' > "%t.dir/fixture/src/math/arch/x86.rs"
// RUN: printf 'pub fn sqrt_gen() -> u32 { 2 }\n' > "%t.dir/fixture/src/math/generic/sqrt.rs"
// RUN: printf 'fn ignore_test() {}\n' > "%t.dir/fixture/src/math/generic/sqrt_tests.rs"
// RUN: printf 'ignore text\n' > "%t.dir/fixture/src/math/notes.txt"
// RUN: printf 'pub mod arch;\npub mod generic;\n' > "%t.dir/fixture/src/math/mod.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/binpkg/src/main.rs"
// RUN: cd "%t.dir/binpkg" && /usr/bin/env -i HOME="%t.dir/binpkg" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_TIER=speed NANORUST_FULL_DIAGNOSTICS=1 %nanorust build --standalone -j 1 --target-dir target-sa
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i CARGO_MANIFEST_DIR="%t.dir/fixture" OUT_DIR="%t.dir/out-sa1" "%t.dir/binpkg/target-sa/debug/djs_libm_unmod" > "%t.dir/stdout-sa1.txt"
// RUN: printf 'cargo:rerun-if-changed=%t.dir/fixture/src/lib.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/arch/x86/fma.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/arch/x86.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/generic/sqrt.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/mod.rs\ncargo:rerun-if-changed=build.rs\n' > "%t.dir/expected-stdout.txt"
// RUN: cmp "%t.dir/expected-stdout.txt" "%t.dir/stdout-sa1.txt"
// RUN: printf 'pub const SOURCE_HASH: u32 = 0x1b63abbf;\n' > "%t.dir/expected-hash1.txt"
// RUN: cmp "%t.dir/expected-hash1.txt" "%t.dir/out-sa1/source_hash.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off CARGO_TARGET_DIR="$2/target-sys" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/binpkg/Cargo.toml"' _ "%nanorust" "%t.dir"
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i CARGO_MANIFEST_DIR="%t.dir/fixture" OUT_DIR="%t.dir/out-sys" "%t.dir/target-sys/debug/djs_libm_unmod" > "%t.dir/stdout-sys.txt"
// RUN: cmp "%t.dir/expected-stdout.txt" "%t.dir/stdout-sys.txt"
// RUN: cmp "%t.dir/expected-hash1.txt" "%t.dir/out-sys/source_hash.rs"
// RUN: printf '// nested edit\n' >> "%t.dir/fixture/src/math/generic/sqrt.rs"
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i CARGO_MANIFEST_DIR="%t.dir/fixture" OUT_DIR="%t.dir/out-sa2" "%t.dir/binpkg/target-sa/debug/djs_libm_unmod" > "%t.dir/stdout-sa2.txt"
// RUN: cmp "%t.dir/expected-stdout.txt" "%t.dir/stdout-sa2.txt"
// RUN: printf 'pub const SOURCE_HASH: u32 = 0x9e58674c;\n' > "%t.dir/expected-hash2.txt"
// RUN: cmp "%t.dir/expected-hash2.txt" "%t.dir/out-sa2/source_hash.rs"

use std::path::{Path, PathBuf};

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .expect("cannot read src/")
        .map(|e| e.expect("cannot read src/").path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect(&p, out);
        } else if p.extension().is_some_and(|e| e == "rs")
            && !p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.ends_with("tests.rs"))
        {
            out.push(p);
        }
    }
}

fn fnv(mut h: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        if b == b'\r' {
            continue;
        }
        h = (h ^ b as u32).wrapping_mul(0x0100_0193);
    }
    h
}

fn main() {
    let root = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let mut files = Vec::new();
    collect(&root.join("src"), &mut files);
    let mut h: u32 = 0x811c_9dc5;
    for f in &files {
        println!("cargo:rerun-if-changed={}", f.display());
        let rel = f.strip_prefix(&root).unwrap_or(f);
        h = fnv(h, rel.to_string_lossy().replace('\\', "/").as_bytes());
        h = fnv(h, &[0]);
        h = fnv(h, &std::fs::read(f).expect("cannot read a source file"));
        h = fnv(h, &[0]);
    }
    println!("cargo:rerun-if-changed=build.rs");
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out_dir.join("source_hash.rs"), format!("pub const SOURCE_HASH: u32 = {h:#010x};\n")).unwrap();
}
