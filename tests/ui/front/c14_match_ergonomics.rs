// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c14_match_ergonomics"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c14_match_ergonomics"

extern "C" {
    fn _exit(code: i32);
}

struct Pair(i32, i32);

enum Wrap {
    One(i32),
    Ref(i32),
}

fn sum_mut_ergonomics(p: &Pair) -> i32 {
    match p {
        Pair(mut a, b) => {
            a += *b;
            a * 2
        }
    }
}

fn read_nested_ref(r: &i32) -> i32 {
    let pair = (r, 1i32);
    match &pair {
        (&v, n) => v + *n,
    }
}

fn read_mut_in_enum(w: &Wrap) -> i32 {
    match w {
        Wrap::One(mut x) => {
            x += 5;
            x
        }
        Wrap::Ref(r) => *r,
    }
}

fn main() {
    let p = Pair(3, 4);
    let a = sum_mut_ergonomics(&p);
    let val = 41i32;
    let b = read_nested_ref(&val);
    let w1 = Wrap::One(7);
    let w2 = Wrap::Ref(9);
    let c = read_mut_in_enum(&w1);
    let d = read_mut_in_enum(&w2);
    if a != 14 || b != 42 || c != 12 || d != 9 {
        unsafe {
            _exit(1);
        }
    }
}
