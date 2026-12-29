// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="local_enum_import"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/local_enum_import"
// RUN: printf 'fn main() { enum Tone { Quiet } { use Tone::*; let _ = Quiet; } let _ = Quiet; }\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/negative" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir "%t.dir/bad" 2>&1 | %FileCheck "%s"
// CHECK: unresolved name

const fn score(input: &[u8]) -> usize {
    enum Phase {
        Empty,
        Full { count: usize },
        Done,
    }
    use Phase::*;
    let mut phase = Empty;
    let mut i = 0;
    while i < input.len() {
        phase = match (phase, input[i]) {
            (Empty | Done, 1) => Full { count: 1 },
            (Full { count }, 1) => Full { count: count + 1 },
            _ => Done,
        };
        i += 1;
    }
    match phase {
        Full { count } => count,
        Empty | Done => 0,
    }
}

fn renamed(x: usize) -> usize {
    enum Slot {
        Used(usize),
        Free,
    }
    use Slot::{Free, Used as Value};
    match if x == 0 { Free } else { Value(x) } {
        Value(n) => n,
        Free => 9,
    }
}

fn main() {
    assert!(score(&[]) == 0);
    assert!(score(&[1, 1, 0]) == 0);
    assert!(score(&[0, 1, 1]) == 2);
    assert!(renamed(0) == 9);
    assert!(renamed(12) == 12);
}
