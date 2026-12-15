// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "neg_generic"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/neg_generic" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/crate/src/main.rs'; s=open(p).read(); open(p,'w').write(s.replace('x + x', 'x * x'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=FASTPATH
// RUN: "%t.dir/crate/target/debug/neg_generic" | %FileCheck "%s" --check-prefix=AFTER

fn double<T: std::ops::Add<Output = T> + std::ops::Mul<Output = T> + Copy>(x: T) -> T {
    x + x
}

fn main() {
    println!("{}", double(5i32));
}

// BEFORE: 10
// FASTPATH: rebuilt without cargo
// AFTER: 25
