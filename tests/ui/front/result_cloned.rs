// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="result_cloned"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^fn main/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: printf 'use result_cloned::{duplicate, Item, Failure};\n' > "%t.dir/src/main.rs"
// RUN: sed -n '/^fn main/,$p' "%s" >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/result_cloned"

#[derive(Clone)]
pub struct Item {
    pub bytes: Vec<u8>,
}

pub struct Failure(pub String);

pub fn duplicate<T: Clone, E>(input: Result<&T, E>) -> Result<T, E> {
    input.cloned()
}

fn main() {
    let item = Item { bytes: vec![3, 5] };
    let input: Result<&Item, Failure> = Ok(&item);
    let mut copy = duplicate(input).ok().unwrap();
    copy.bytes[0] = 7;
    assert!(copy.bytes[0] == 7);
    assert!(item.bytes[0] == 3);
    let error = Failure(String::from("stop"));
    let before = error.0.as_ptr();
    let input: Result<&Item, Failure> = Err(error);
    let after = duplicate(input).err().unwrap();
    assert!(after.0.as_ptr() == before);
    assert!(after.0 == "stop");
    let mut n = 9u32;
    let input: Result<&mut u32, ()> = Ok(&mut n);
    assert!(input.cloned().unwrap() == 9);
}
