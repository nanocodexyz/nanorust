// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="var-os-probe"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/build.rs"
// RUN: printf '#[cfg(wide)]\nfn main() { println!("wide"); }\n#[cfg(not(wide))]\nfn main() { panic!("wrong cfg"); }\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 PROBE=word PROBE_MORE=other EMPTY= %nanorust build --standalone -j 1
// RUN: "%t.dir/target/debug/var-os-probe" | %FileCheck "%s"
// CHECK: wide

use std::env;

fn main() {
    let arch = env::var_os("CARGO_CFG_TARGET_ARCH").unwrap();
    let width = env::var_os("CARGO_CFG_TARGET_POINTER_WIDTH").unwrap();
    if arch == "aarch64" || arch == "x86_64" || width == "64" {
        println!("cargo:rustc-cfg=wide");
    }

    let value = env::var_os("PROBE").unwrap();
    assert!(value == "word");
    assert!(value != "work");
    assert!("wor" != value);
    assert!(env::var_os("PRO").is_none());
    assert!(env::var_os("EMPTY").unwrap() == "");
    let _out = std::path::PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let _path = std::path::PathBuf::from(String::from("src"));
}
