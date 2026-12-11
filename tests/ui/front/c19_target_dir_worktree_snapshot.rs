// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c19_wt_td"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build --target-dir "$2/td1"' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/td1/debug/c19_wt_td"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build --target-dir "$2/td2" 2>&1 | grep -q "no cargo"' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/td2/debug/c19_wt_td"

fn main() {
    let mut sum = 0u64;
    for i in 1..=10 {
        sum += i;
    }
    assert_eq!(sum, 55);
}
