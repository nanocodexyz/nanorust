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
// RUN: rm -rf "%t.dir/autobuild" && mkdir -p "%t.dir/autobuild/src/math/arch/x86" "%t.dir/autobuild/src/math/generic"
// RUN: printf '[package]\nname="djs_libm_auto"\nversion="0.1.0"\nedition="2024"\nautolib=false\n\n[[bin]]\nname="djs_libm_auto"\npath="main.rs"\n' > "%t.dir/autobuild/Cargo.toml"
// RUN: printf 'pub fn lib_entry() -> u32 { 1 }\n' > "%t.dir/autobuild/src/lib.rs"
// RUN: printf 'pub fn fma_x86() -> u32 { 1 }\n' > "%t.dir/autobuild/src/math/arch/x86/fma.rs"
// RUN: printf 'pub mod x86;\n' > "%t.dir/autobuild/src/math/arch/x86.rs"
// RUN: printf 'pub fn sqrt_gen() -> u32 { 2 }\n' > "%t.dir/autobuild/src/math/generic/sqrt.rs"
// RUN: printf 'fn ignore_test() {}\n' > "%t.dir/autobuild/src/math/generic/sqrt_tests.rs"
// RUN: printf 'ignore text\n' > "%t.dir/autobuild/src/math/notes.txt"
// RUN: printf 'pub mod arch;\npub mod generic;\n' > "%t.dir/autobuild/src/math/mod.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/autobuild/build.rs"
// RUN: printf 'include!(concat!(env!("OUT_DIR"), "/source_hash.rs"));\nfn main() { println!("{SOURCE_HASH:#010x}"); }\n' > "%t.dir/autobuild/main.rs"
// RUN: cd "%t.dir/autobuild" && /usr/bin/env -i HOME="%t.dir/autobuild" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/auto-b1.err"
// RUN: grep -q '1 build-scripts' "%t.dir/auto-b1.err"
// RUN: sh -c 'h=$(find "$1/target" -name source_hash.rs | head -n 1); cmp "$2" "$h"' _ "%t.dir/autobuild" "%t.dir/expected-hash1.txt"
// RUN: sh -c 'test "$("$1/target/debug/djs_libm_auto")" = "0x1b63abbf"' _ "%t.dir/autobuild"
// RUN: cd "%t.dir/autobuild" && /usr/bin/env -i HOME="%t.dir/autobuild" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/auto-b1b.err"
// RUN: grep -q '0 build-scripts' "%t.dir/auto-b1b.err"
// RUN: printf '// nested edit\n' >> "%t.dir/autobuild/src/math/generic/sqrt.rs"
// RUN: cd "%t.dir/autobuild" && /usr/bin/env -i HOME="%t.dir/autobuild" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/auto-b2.err"
// RUN: grep -q '1 build-scripts' "%t.dir/auto-b2.err"
// RUN: sh -c 'h=$(find "$1/target" -name source_hash.rs | head -n 1); cmp "$2" "$h"' _ "%t.dir/autobuild" "%t.dir/expected-hash2.txt"
// RUN: sh -c 'test "$("$1/target/debug/djs_libm_auto")" = "0x9e58674c"' _ "%t.dir/autobuild"
// RUN: cd "%t.dir/autobuild" && /usr/bin/env -i HOME="%t.dir/autobuild" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/auto-b3.err"
// RUN: grep -q '0 build-scripts' "%t.dir/auto-b3.err"
// RUN: printf '// nested edit 2\n' >> "%t.dir/autobuild/src/math/generic/sqrt.rs"
// RUN: cd "%t.dir/autobuild" && /usr/bin/env -i HOME="%t.dir/autobuild" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/auto-b4.err"
// RUN: grep -q '1 build-scripts' "%t.dir/auto-b4.err"
// RUN: rm -rf "%t.dir/dirwatch" && mkdir -p "%t.dir/dirwatch/src" "%t.dir/dirwatch/assets"
// RUN: printf '[package]\nname="dirwatch_pkg"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dirwatch/Cargo.toml"
// RUN: printf 'alpha\n' > "%t.dir/dirwatch/assets/a.txt"
// RUN: printf 'use std::path::PathBuf;\nfn main() {\n    println!("cargo::rerun-if-changed=assets");\n    let root = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());\n    let mut n: u32 = 0;\n    let dir = root.join("assets"); for e in std::fs::read_dir(&dir).unwrap() {\n        let p = e.unwrap().path();\n        n += std::fs::read(&p).unwrap().len() as u32;\n    }\n    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());\n    std::fs::write(out.join("sz.rs"), format!("pub const SZ: u32 = {n};\\n")).unwrap();\n}\n' > "%t.dir/dirwatch/build.rs"
// RUN: printf 'include!(concat!(env!("OUT_DIR"), "/sz.rs"));\nfn main() { println!("{SZ}"); }\n' > "%t.dir/dirwatch/src/main.rs"
// RUN: cd "%t.dir/dirwatch" && /usr/bin/env -i HOME="%t.dir/dirwatch" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/dw1.err"
// RUN: grep -q '1 build-scripts' "%t.dir/dw1.err"
// RUN: sh -c 'test "$("$1/target/debug/dirwatch_pkg")" = "6"' _ "%t.dir/dirwatch"
// RUN: cd "%t.dir/dirwatch" && /usr/bin/env -i HOME="%t.dir/dirwatch" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/dw2.err"
// RUN: grep -q '0 build-scripts' "%t.dir/dw2.err"
// RUN: printf 'beta\n' > "%t.dir/dirwatch/assets/b.txt"
// RUN: cd "%t.dir/dirwatch" && /usr/bin/env -i HOME="%t.dir/dirwatch" PATH=/nonexistent NANORUST_REMOTE=off NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -v 2> "%t.dir/dw3.err"
// RUN: grep -q '1 build-scripts' "%t.dir/dw3.err"
// RUN: sh -c 'test "$("$1/target/debug/dirwatch_pkg")" = "11"' _ "%t.dir/dirwatch"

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
