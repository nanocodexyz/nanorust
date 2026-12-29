// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_static_callbacks"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_static_callbacks"
// RUN: sed 's/|acc, n, args|/|acc, n: bool, args|/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected u32, found bool

struct Entry {
    label: &'static str,
    run: fn(&mut u32, u32, &[u32]) -> Option<u32>,
}

const fn entry(label: &'static str, run: fn(&mut u32, u32, &[u32]) -> Option<u32>) -> Entry {
    Entry { label, run }
}

fn add(acc: &mut u32, n: u32) -> Option<u32> {
    *acc += n;
    Some(*acc)
}

static TABLE: &[Entry] = &[
    entry("first", |acc, n, args| {
        add(acc, n + args[0])
    }),
    entry("second", |acc, _, args| add(acc, args[1])),
    entry("third", |_, _, _| None),
];

fn main() {
    let mut acc = 3;
    assert!(TABLE[0].label == "first");
    assert!((TABLE[0].run)(&mut acc, 5, &[4, 6]).unwrap() == 12);
    assert!((TABLE[1].run)(&mut acc, 5, &[4, 6]).unwrap() == 18);
    assert!((TABLE[2].run)(&mut acc, 5, &[]).is_none());
    assert!(acc == 18);
}
