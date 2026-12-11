// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/lib/src" "%t.dir/bin/src" "%t.dir/home"
// RUN: printf '[workspace]\nmembers = ["lib", "bin"]\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname = "cutoff_lib"\nversion = "0.1.0"\nedition = "2021"\n[lib]\npath = "src/lib.rs"\n' > "%t.dir/lib/Cargo.toml"
// RUN: printf '[package]\nname = "cutoff_bin"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ncutoff_lib = { path = "../lib" }\n' > "%t.dir/bin/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/lib/src/lib.rs"
// RUN: printf 'fn main() { println!("v={}", cutoff_lib::public_value()); }\n' > "%t.dir/bin/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/target/debug/cutoff_bin" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/lib/src/lib.rs'; s=open(p).read(); open(p,'w').write(s.replace('10 + 20', '10 * 20'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=REBUILD
// RUN: "%t.dir/target/debug/cutoff_bin" | %FileCheck "%s" --check-prefix=AFTER

pub fn public_value() -> i32 {
    private_helper()
}

fn private_helper() -> i32 {
    10 + 20
}

// BEFORE: v=30
// REBUILD: rebuilt without cargo
// AFTER: v=200
