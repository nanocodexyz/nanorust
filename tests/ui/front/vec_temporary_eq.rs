// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="vec_temporary_eq"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/vec_temporary_eq"
// RUN: not "%t.dir/target/debug/vec_temporary_eq" last 2>&1 | %FileCheck "%s" --check-prefix=LAST
// RUN: not "%t.dir/target/debug/vec_temporary_eq" length 2>&1 | %FileCheck "%s" --check-prefix=LENGTH
// RUN: not "%t.dir/target/debug/vec_temporary_eq" equal 2>&1 | %FileCheck "%s" --check-prefix=EQUAL
// LAST: assertion failed: vec![9u8, 3, 5, 9] == vec![9u8, 3, 5, 7]
// LENGTH: assertion failed: vec![9u8, 3, 5] == vec![9u8, 3, 5, 9]
// EQUAL: assertion failed: vec![9u8, 3, 5, 9] != vec![9u8, 3, 5, 9]

fn main() {
    if let Some(case) = std::env::args().nth(1) {
        match case.as_str() {
            "last" => assert_eq!(vec![9u8, 3, 5, 9], vec![9u8, 3, 5, 7]),
            "length" => assert_eq!(vec![9u8, 3, 5], vec![9u8, 3, 5, 9]),
            "equal" => assert_ne!(vec![9u8, 3, 5, 9], vec![9u8, 3, 5, 9]),
            _ => panic!("unknown case"),
        }
        return;
    }
    let left = vec![9u8, 3, 5, 9];
    let right = vec![9u8, 3, 5, 7];
    assert_ne!(left, right);
    assert_eq!(left, vec![9u8, 3, 5, 9]);
    assert!(left != right);
    assert!(vec![9u8, 3, 5, 9] == vec![9u8, 3, 5, 9]);
    assert!(vec![9u8, 3, 5, 9] != vec![9u8, 3, 5, 7]);
    assert!(!(vec![9u8, 3, 5, 9] == vec![9u8, 3, 5, 7]));
    assert_eq!(vec![9u8, 3, 5, 9], vec![9u8, 3, 5, 9]);
    assert_ne!(vec![9u8, 3, 5, 9], vec![7u8, 3, 5, 9]);
    assert_ne!(vec![9u8, 3, 5, 9], vec![9u8, 2, 5, 9]);
    assert_ne!(vec![9u8, 3, 5, 9], vec![9u8, 3, 6, 9]);
    assert_ne!(vec![9u8, 3, 5, 9], vec![9u8, 3, 5, 7]);
    assert_ne!(vec![9u8, 3, 5, 9], vec![9u8, 3, 5]);
    assert_ne!(vec![9u8, 3, 5], vec![9u8, 3, 5, 9]);
    assert_eq!(Vec::<u8>::new(), Vec::<u8>::new());
    assert_ne!(Vec::<u8>::new(), vec![0u8]);
    assert_ne!(vec![1u32, 2, 3], vec![1u32, 2, 259]);
}
