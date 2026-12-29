// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="vec_array_try_from"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/vec_array_try_from"

fn convert(bytes: Vec<u8>) -> Result<[u8; 32], Vec<u8>> {
    bytes.try_into()
}

fn main() {
    let mut empty = convert(Vec::new()).unwrap_err();
    assert!(empty.is_empty());
    assert!(empty.capacity() == 0);
    empty.push(23);
    assert!(empty[0] == 23);

    let mut bytes = Vec::with_capacity(40);
    for i in 0..31u8 {
        bytes.push(i);
    }
    let ptr = bytes.as_ptr();
    let cap = bytes.capacity();
    let mut short = convert(bytes).unwrap_err();
    assert!(short.len() == 31);
    assert!(short.capacity() == cap);
    assert!(short.as_ptr() == ptr);
    short.push(31);
    let array = <[u8; 32]>::try_from(short).unwrap();
    for i in 0..32 {
        assert!(array[i] == i as u8);
    }

    let long = <[u8; 32]>::try_from(vec![7u8; 33]).unwrap_err();
    assert!(long.len() == 33);
    assert!(long[32] == 7);
    let borrowed: [u8; 2] = (&long[..2]).try_into().unwrap();
    assert!(borrowed[1] == 7);
    let moved: [u16; 2] = vec![1000, 2000].try_into().unwrap();
    assert!(moved[1] == 2000);
    let zero: [u8; 0] = Vec::<u8>::with_capacity(2).try_into().unwrap();
    assert!(zero.is_empty());
}
