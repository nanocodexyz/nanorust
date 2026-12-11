// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c10_front_multimod"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: printf 'pub fn add(a: i32, b: i32) -> i32 { a + b }\npub fn mul(a: i32, b: i32) -> i32 { a * b }\npub const MAGIC: i32 = 42;\n' > "%t.dir/crate/src/math.rs"
// RUN: printf 'pub fn greet(name: &str) -> String { let mut s = String::from("Hello, "); s.push_str(name); s.push_str("!"); s }\npub fn repeat(word: &str, n: usize) -> String { let mut s = String::new(); let mut i = 0; while i < n { if i > 0 { s.push_str(", "); } s.push_str(word); i += 1; } s }\n' > "%t.dir/crate/src/text.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c10_front_multimod" | %FileCheck "%s"

mod math;
mod text;

fn main() {
    let sum = math::add(10, 32);
    let product = math::mul(6, 7);
    println!("{} {} {}", sum, product, math::MAGIC);

    let greeting = text::greet("nanorust");
    println!("{}", greeting);

    let repeated = text::repeat("go", 3);
    println!("{}", repeated);

    let combined = math::add(math::mul(3, 4), 5);
    println!("{}", combined);
}

// CHECK: 42 42 42
// CHECK: Hello, nanorust!
// CHECK: go, go, go
// CHECK: 17
