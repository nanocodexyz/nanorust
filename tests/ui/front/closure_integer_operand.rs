// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="closure_integer_operand"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit
// RUN: sed 's/random(5)/random(5u64)/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected u32, found u64

fn main() {
    let mut state = 8u64;
    let mut random = |n| {
        state = state + 1;
        state as u32 % n
    };
    assert!(random(5) == 4);
    assert!(random(3u32) == 1);
    let next = |n| n + 1u64;
    assert!(next(4294967296) == 4294967297);
}
