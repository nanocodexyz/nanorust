// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="vec_extend_copy_adapters"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/vec_extend_copy_adapters"

#[derive(Clone, Copy, PartialEq, Eq)]
struct Key([u8; 32]);

fn extend(dst: &mut Vec<Key>, src: &[Key], end: usize, skip: usize) {
    dst.extend(src[..end].iter().rev());
    dst.extend(src.iter().skip(skip));
}

fn main() {
    let source = vec![Key([1; 32]), Key([2; 32]), Key([3; 32]), Key([4; 32])];
    let mut keys = vec![Key([9; 32])];
    extend(&mut keys, &source, 3, 1);
    assert!(keys.len() == 7);
    for (index, byte) in [9u8, 3, 2, 1, 2, 3, 4].iter().enumerate() {
        assert!(keys[index] == Key([*byte; 32]));
    }
    extend(&mut keys, &source, 0, usize::MAX);
    extend(&mut keys, &[], 0, 0);
    assert!(keys.len() == 7);
    assert!(source[1] == Key([2; 32]));
}
