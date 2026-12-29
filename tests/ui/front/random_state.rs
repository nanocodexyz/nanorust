// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="random_state"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/random_state"

use std::hash::{BuildHasher, Hash, Hasher, RandomState};

fn main() {
    let state = RandomState::new();
    let value = 0x9e37_79b9_7f4a_7c15u64;
    let h = state.hash_one(value);
    assert!(state.clone().hash_one(value) == h);
    let mut hasher = state.build_hasher();
    value.hash(&mut hasher);
    assert!(hasher.finish() == h);
    let other = RandomState::new();
    let third = RandomState::default();
    assert!(other.hash_one(value) != h || third.hash_one(value) != h);
}
