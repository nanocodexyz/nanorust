// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="prim_bytes_fn_ptr"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/prim_bytes_fn_ptr"
// RUN: sed 's/let decode: fn(\[u8; 2\])/let decode: fn([u8; 4])/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected fn([u8; 4]) -> u16, found fn([u8; 2]) -> u16

fn read_number<T, const N: usize>(convert: fn([u8; N]) -> T, bytes: [u8; N]) -> T {
    convert(bytes)
}

struct Reader<T, const N: usize> {
    convert: fn([u8; N]) -> T,
    bytes: [u8; N],
}

const fn reader<T, const N: usize>(convert: fn([u8; N]) -> T) -> Reader<T, N> {
    Reader { convert, bytes: [0; N] }
}

fn main() {
    assert_eq!(read_number(u16::from_be_bytes, [0, 7]), 7);
    assert_eq!(read_number(u8::from_le_bytes, [254]), 254);
    assert_eq!(read_number(i32::from_be_bytes, [255, 255, 255, 254]), -2);
    assert_eq!(read_number(u64::from_le_bytes, [1, 0, 0, 0, 0, 0, 0, 2]), 0x0200_0000_0000_0001);
    let mut r = reader(u32::from_be_bytes);
    r.bytes[1] = 3;
    assert_eq!((r.convert)(r.bytes), 0x0003_0000);
    let decode: fn([u8; 2]) -> u16 = u16::from_le_bytes;
    let encode: fn(u16) -> [u8; 2] = u16::to_be_bytes;
    assert_eq!(decode(encode(0x1234)), 0x3412);
    let local = u16::from_be_bytes;
    assert_eq!(local([2, 1]), 513);
    assert_eq!(u16::from_be_bytes([1, 2]), 258);
    assert_eq!(read_number(i16::from_ne_bytes, i16::to_ne_bytes(-99)), -99);
}
