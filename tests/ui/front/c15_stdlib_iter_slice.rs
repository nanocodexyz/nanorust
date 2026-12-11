// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c15_stdlib_iter_slice"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c15_stdlib_iter_slice"

extern "C" {
    fn _exit(code: i32);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Red,
    Green,
    Blue,
}

fn check_derived_ne_and_iter_pipelines() -> u64 {
    let palette = [Color::Red, Color::Green, Color::Blue];
    let found_pos = palette.iter().position(|c| *c == Color::Blue).unwrap_or(99) as u64;
    let found_ne = palette.iter().copied().find(|c| *c != Color::Red);
    let ok_ne = found_ne == Some(Color::Green) && Color::Red != Color::Blue && !(Color::Green != Color::Green);
    let weights = [10u64, 20, 30, 40];
    let total: u64 = weights.iter().sum();
    if ok_ne { found_pos + total } else { 0 }
}

fn check_enumerate(xs: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (i, &v) in xs.iter().enumerate() {
        acc += (i as u64 + 1) * v;
    }
    acc
}

fn check_enumerate_next(xs: &[u64]) -> u64 {
    let mut it = xs.iter().enumerate();
    let mut sum = 0u64;
    while let Some((i, &v)) = it.next() {
        sum += (i as u64) * 10 + v;
    }
    sum
}

fn check_array_iter_mut() -> u64 {
    let mut arr = [1u64, 2, 3, 4];
    for x in arr.iter_mut() {
        *x *= 3;
    }
    let mut s = 0u64;
    for &x in arr.iter() {
        s += x;
    }
    s
}

fn check_slice_get_and_first_last(xs: &mut [u64]) -> u64 {
    let a = match xs.get(1) {
        Some(&v) => v,
        None => 999,
    };
    let b = match xs.get(99) {
        Some(&v) => v,
        None => 7,
    };
    if let Some(slot) = xs.get_mut(2) {
        *slot += 100;
    }
    if let Some(f) = xs.first_mut() {
        *f += 10;
    }
    if let Some(l) = xs.last_mut() {
        *l += 20;
    }
    let u = unsafe { *xs.get_unchecked(2) };
    a + b + u + xs[0] + xs[xs.len() - 1]
}

fn check_ptr_eq() -> bool {
    let x = 42u64;
    let y = 42u64;
    let px: *const u64 = &x;
    let py: *const u64 = &y;
    core::ptr::eq(px, px) && !core::ptr::eq(px, py)
}

fn main() {
    let data = [10u64, 20, 30];
    let r0 = check_derived_ne_and_iter_pipelines();
    let r1 = check_enumerate(&data);
    let r2 = check_enumerate_next(&data);
    let r3 = check_array_iter_mut();
    let mut buf = [1u64, 2, 3, 4];
    let r4 = check_slice_get_and_first_last(&mut buf);
    let r5 = check_ptr_eq();
    if r0 != 102 || r1 != 140 || r2 != 90 || r3 != 30 || r4 != (2 + 7 + 103 + 11 + 24) || !r5 {
        unsafe {
            _exit(1);
        }
    }
}
