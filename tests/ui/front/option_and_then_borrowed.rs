// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="option_and_then_borrowed"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/option_and_then_borrowed"

fn lookup(value: Option<u32>, key: &impl Fn(u32) -> Option<u8>) -> Option<u8> {
    value.and_then(key)
}

fn check(values: &[Option<u32>], key: &impl Fn(u32) -> Option<u8>) -> bool {
    values.iter().all(|v| v.and_then(key) == Some(7))
}

fn apply(value: Option<u32>, f: &mut impl FnMut(u32) -> Option<u32>) -> Option<u32> {
    value.and_then(f)
}

fn main() {
    let offset = 10u32;
    let key = |n: u32| if n >= offset { Some((n - offset) as u8) } else { None };
    assert_eq!(lookup(Some(17), &key), Some(7));
    assert_eq!(lookup(Some(9), &key), None);
    assert_eq!(lookup(None, &key), None);
    assert_eq!(lookup(None, &|_| panic!("unexpected callback")), None);
    assert!(check(&[Some(17), Some(17)], &key));
    assert!(!check(&[Some(17), None], &key));

    let mut total = 0u32;
    let mut add = move |n: u32| {
        total += n;
        Some(total)
    };
    assert_eq!(apply(Some(3), &mut add), Some(3));
    assert_eq!(apply(None, &mut add), None);
    assert_eq!(apply(Some(5), &mut add), Some(8));
}
