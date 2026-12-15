// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c11_labeled_block"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c11_labeled_block" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/crate/src/main.rs'; s=open(p).read(); open(p,'w').write(s.replace('base + 5', 'base + 20'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=FASTPATH
// RUN: "%t.dir/crate/target/debug/c11_labeled_block" | %FileCheck "%s" --check-prefix=AFTER

fn early_exit(x: i32) -> i32 {
    let result = 'outer: {
        if x < 0 {
            break 'outer -1;
        }
        if x == 0 {
            break 'outer 0;
        }
        x * 2
    };
    result
}

fn nested_labeled(a: i32, b: i32) -> i32 {
    let v = 'first: {
        let w = 'second: {
            if a > b {
                break 'first a;
            }
            b - a
        };
        w + 10
    };
    v
}

fn labeled_in_loop(limit: i32) -> i32 {
    let mut sum = 0i32;
    let mut i = 0;
    while i < limit {
        let contrib = 'pick: {
            if i % 3 == 0 {
                break 'pick 0;
            }
            i
        };
        sum += contrib;
        i += 1;
    }
    sum
}

fn compute(base: i32) -> i32 {
    base + 5
}

fn main() {
    let a = early_exit(7);
    let b = early_exit(-3);
    let c = early_exit(0);
    let d = nested_labeled(10, 3);
    let e = nested_labeled(2, 8);
    let f = labeled_in_loop(10);
    let total = compute(a + b + c + d + e + f);
    println!("{total}");
}

// BEFORE: 71
// FASTPATH: rebuilt without cargo
// AFTER: 86
