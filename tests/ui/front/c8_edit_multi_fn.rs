// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c8_edit_multi_fn"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c8_edit_multi_fn" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/crate/src/main.rs'; s=open(p).read(); open(p,'w').write(s.replace('10', '20').replace('5', '7'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=FASTPATH
// RUN: "%t.dir/crate/target/debug/c8_edit_multi_fn" | %FileCheck "%s" --check-prefix=AFTER

fn alpha(x: u64) -> u64 {
    x.wrapping_add(10)
}

fn beta(x: u64) -> u64 {
    x.wrapping_mul(5)
}

fn main() {
    let a = alpha(1);
    let b = beta(a);
    println!("{b}");
}

// BEFORE: 55
// FASTPATH: rebuilt without cargo
// AFTER: 147
