// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="vec_extend_refs"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/vec_extend_refs"
// RUN: echo "pub fn bad(v: u8) -> Vec<&'static u8> { let bytes = [v, v]; let mut out: Vec<&u8> = Vec::new(); out.extend(&bytes); out }" > "%t.dir/local.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/local.rs" --crate local --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s"
// CHECK: borrowed value `bytes` does not live long enough

fn refs<T>(input: &[T]) -> Vec<&T> {
    let mut out: Vec<&T> = Vec::new();
    out.extend(input);
    out
}

struct Word(u32);

fn main() {
    let bytes = [11u8, 11, 33, 44, 55];
    let mut items = refs(&bytes);
    assert!(items.len() == 5);
    assert!(items[1] as *const u8 == &bytes[1] as *const u8);
    items.extend(&bytes);
    assert!(items.len() == 10);
    assert!(items[0] as *const u8 == &bytes[0] as *const u8);
    assert!(items[9] as *const u8 == &bytes[4] as *const u8);
    assert!(*items[7] == 33);

    let words = [Word(13), Word(29)];
    let wide = refs(&words);
    assert!(wide[1] as *const Word == &words[1] as *const Word);
    assert!(wide[1].0 == 29);

    let units: &[()] = &[(), (), ()];
    let zero = refs(units);
    assert!(zero.len() == 3);
    assert!(zero[2] as *const () == units.as_ptr());
    let empty: [u8; 0] = [];
    assert!(refs(&empty).is_empty());
}
