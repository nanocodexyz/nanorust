// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_derive_default"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit

#[derive(Default)]
enum Phase {
    Busy,
    #[default]
    Idle,
}

#[derive(Default)]
struct State {
    phase: Phase,
    owner: Option<u32>,
    count: u32,
}

#[derive(Default)]
struct Journal(Vec<u64>, State);

#[derive(Default)]
struct Marker;

fn main() {
    let j = Journal::default();
    assert!(j.0.is_empty());
    assert!(matches!(j.1.phase, Phase::Idle));
    assert!(j.1.owner.is_none_or(|x| x == 0));
    assert!(!j.1.owner.is_some_and(|x| x == 0));
    assert!(j.1.count == 0);
    let _ = Marker::default();
}
