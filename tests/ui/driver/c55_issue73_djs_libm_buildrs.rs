// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/binpkg/src" "%t.dir/fixture/src/math/arch/x86" "%t.dir/fixture/src/math/generic" "%t.dir/out1" "%t.dir/out2"
// RUN: printf '[package]\nname="djs_libm_sa"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/binpkg/Cargo.toml"
// RUN: printf 'pub fn lib_entry() -> u32 { 1 }\n' > "%t.dir/fixture/src/lib.rs"
// RUN: printf 'pub fn fma_x86() -> u32 { 1 }\n' > "%t.dir/fixture/src/math/arch/x86/fma.rs"
// RUN: printf 'pub mod x86;\n' > "%t.dir/fixture/src/math/arch/x86.rs"
// RUN: printf 'pub fn sqrt_gen() -> u32 { 2 }\n' > "%t.dir/fixture/src/math/generic/sqrt.rs"
// RUN: printf 'fn ignore_test() {}\n' > "%t.dir/fixture/src/math/generic/sqrt_tests.rs"
// RUN: printf 'ignore text\n' > "%t.dir/fixture/src/math/notes.txt"
// RUN: printf 'pub mod arch;\npub mod generic;\n' > "%t.dir/fixture/src/math/mod.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/binpkg/src/main.rs"
// RUN: cd "%t.dir/binpkg" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir/binpkg" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --standalone -j 1
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i CARGO_MANIFEST_DIR="%t.dir/fixture" OUT_DIR="%t.dir/out1" "%t.dir/binpkg/target/debug/djs_libm_sa" > "%t.dir/stdout1.txt"
// RUN: printf 'cargo:rerun-if-changed=%t.dir/fixture/src/lib.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/arch/x86/fma.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/arch/x86.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/generic/sqrt.rs\ncargo:rerun-if-changed=%t.dir/fixture/src/math/mod.rs\ncargo:rerun-if-changed=build.rs\n' > "%t.dir/expected_stdout.txt"
// RUN: cmp "%t.dir/expected_stdout.txt" "%t.dir/stdout1.txt"
// RUN: printf 'pub const SOURCE_HASH: u32 = 0x1b63abbf;\n' > "%t.dir/expected_hash1.txt"
// RUN: cmp "%t.dir/expected_hash1.txt" "%t.dir/out1/source_hash.rs"
// RUN: printf '// nested edit\n' >> "%t.dir/fixture/src/math/generic/sqrt.rs"
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i CARGO_MANIFEST_DIR="%t.dir/fixture" OUT_DIR="%t.dir/out2" "%t.dir/binpkg/target/debug/djs_libm_sa" > "%t.dir/stdout2.txt"
// RUN: cmp "%t.dir/expected_stdout.txt" "%t.dir/stdout2.txt"
// RUN: printf 'pub const SOURCE_HASH: u32 = 0x9e58674c;\n' > "%t.dir/expected_hash2.txt"
// RUN: cmp "%t.dir/expected_hash2.txt" "%t.dir/out2/source_hash.rs"
// RUN: printf '[package]\nname="djs_libm_pkg"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/fixture/Cargo.toml"
// RUN: cp "%t.dir/binpkg/src/main.rs" "%t.dir/fixture/build.rs"
// RUN: cd "%t.dir/fixture" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir/fixture" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --standalone -j 1 --target-dir script-target
// RUN: /bin/sh -c 'cmp "$1" "$(find "$2" -name source_hash.rs | head -n 1)"' _ "%t.dir/expected_hash2.txt" "%t.dir/fixture/script-target"

use std::path::{Path, PathBuf};

fn ends_with_str(s: &str, suffix: &str) -> bool {
    let sb = s.as_bytes();
    let pb = suffix.as_bytes();
    if suffix.len() > s.len() {
        return false;
    }
    let off = s.len() - suffix.len();
    let mut i = 0usize;
    while i < suffix.len() {
        if sb[off + i] != pb[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("cannot read src/")
        .map(|e| {
            let de = e.expect("cannot read dir entry");
            std::fs::sa_dir_entry_path(&de)
        })
        .collect();
    entries.sort();
    for p in &entries {
        if std::fs::sa_path_is_dir(p.as_path()) {
            collect(p.as_path(), out);
        } else if std::fs::sa_path_extension(p.as_path()).is_some_and(|e| e == "rs")
            && !p.file_name().is_some_and(|n| {
                let name = n.to_string_lossy();
                ends_with_str(name.as_str(), "tests.rs")
            })
        {
            out.push(p.clone());
        }
    }
}

fn fnv(mut h: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        if b == b'\r' {
            continue;
        }
        h = (((h ^ b as u32) as u64 * 0x0100_0193u64) & 0xffff_ffff) as u32;
    }
    h
}

fn hex8(v: u32) -> String {
    let mut out = String::from("0x");
    let digits = b"0123456789abcdef";
    let mut shift = 28u32;
    loop {
        let d = ((v >> shift) & 0xf) as usize;
        out.push(digits[d] as char);
        if shift == 0 {
            break;
        }
        shift -= 4;
    }
    out
}

fn main() {
    let root = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let src_dir = root.join("src");
    assert!(std::fs::sa_path_exists(src_dir.as_path()));
    assert!(std::fs::sa_path_is_dir(src_dir.as_path()));
    assert!(!std::fs::sa_path_is_file(src_dir.as_path()));
    let lib_rs = src_dir.join("lib.rs");
    assert!(std::fs::sa_path_is_file(lib_rs.as_path()));
    let meta = std::fs::metadata(&lib_rs).expect("metadata lib.rs");
    assert!(meta.is_file() && !meta.is_dir() && meta.len() == 32 && !meta.is_empty());
    assert!(std::fs::read_dir(&root.join("nonexistent_dir")).is_err());
    assert!(std::fs::read_dir(&lib_rs).is_err());

    let mut names = Vec::new();
    names.push(String::from("zeta"));
    names.push(String::from("alpha"));
    names.push(String::from("mu"));
    let mut kept: Vec<String> = names.filter(|s| s.as_str() != "mu").collect();
    kept.sort();
    assert!(kept.len() == 2 && kept.as_slice()[0].as_str() == "alpha" && kept.as_slice()[1].as_str() == "zeta");
    let replaced = String::from("a\\b\\c").replace('\\', "/").replace("a/", "x/");
    assert!(replaced.as_str() == "x/b/c");

    let mut files = Vec::new();
    collect(&src_dir, &mut files);
    let mut h: u32 = 0x811c_9dc5;
    for f in &files {
        println!("cargo:rerun-if-changed={}", f.as_path().to_string_lossy());
        let rel = f.strip_prefix(&root).unwrap_or(f.as_path());
        h = fnv(h, rel.to_string_lossy().replace('\\', "/").as_bytes());
        h = fnv(h, &[0]);
        let data = std::fs::read(f).expect("cannot read source file");
        h = fnv(h, data.as_slice());
        h = fnv(h, &[0]);
    }
    println!("cargo:rerun-if-changed=build.rs");
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let hash_hex = hex8(h);
    std::fs::write(
        out_dir.join("source_hash.rs"),
        format!("pub const SOURCE_HASH: u32 = {hash_hex};\n"),
    )
    .unwrap();
}
