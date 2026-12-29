// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="nested_impl_trait_param"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/text.chars()/text.bytes()/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected char, found u8
// RUN: echo 'pub fn bad(f: fn(Option<impl Iterator<Item = char>>)) { let _ = f; }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=POINTER
// POINTER: sig_err crate::bad
// POINTER-SAME: Unsupported("trait object or impl trait type"

fn single(input: Option<impl Iterator<Item = char>>, fallback: char) -> char {
    let Some(mut iter) = input else {
        return fallback;
    };
    match (iter.next(), iter.next()) {
        (Some(c), None) => c,
        _ => fallback,
    }
}

pub fn from_text(text: &str) -> char {
    single(Some(text.chars()), '?')
}

fn pair<T>(iters: (Option<impl Iterator<Item = T>>, impl Iterator<Item = char>)) -> (Option<T>, Option<char>) {
    let (left, mut right) = iters;
    let first = match left {
        Some(mut it) => it.next(),
        None => None,
    };
    (first, right.next())
}

pub fn independent(text: &str) -> (Option<u8>, Option<char>) {
    pair((Some(text.bytes()), std::iter::once('x')))
}
