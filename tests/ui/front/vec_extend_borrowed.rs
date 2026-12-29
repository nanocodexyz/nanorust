// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate vec_extend_borrowed --edition 2024 --strict --emit-ir "$2/out.ir" --emit-obj "$2/out.o"' _ "%nanorust" "%t.dir" | %FileCheck "%s"
// CHECK: sig_err=0 refused=0
// RUN: sed 's/Vec<u8>/Vec<u16>/' "%t.dir/src/lib.rs" > "%t.dir/src/bad.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/bad.rs" --crate vec_extend_borrowed --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=WRONG
// WRONG: mismatched types: expected u16, found &u8
// RUN: sed 's/u32/String/g' "%t.dir/src/lib.rs" > "%t.dir/src/bad.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/bad.rs" --crate vec_extend_borrowed --edition 2024 -v' _ "%nanorust" "%t.dir" | %FileCheck "%s" --check-prefix=OWNED
// OWNED: extending a Vec from borrowed elements requires Copy

pub struct Bytes(pub Vec<u8>);

impl From<&[u8]> for Bytes {
    fn from(input: &[u8]) -> Self {
        let mut bytes = Vec::with_capacity(2 + input.len());
        bytes.extend(&[0u8; 2]);
        bytes.extend(input);
        Self(bytes)
    }
}

pub fn refs(input: &[u8]) -> Vec<&u8> {
    let mut items = Vec::with_capacity(input.len());
    items.extend(input);
    items
}

pub fn numbers(input: &[u32]) -> Vec<u32> {
    let mut values = Vec::new();
    values.extend(input);
    values
}
