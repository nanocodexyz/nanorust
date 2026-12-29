// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="boxed_as_ref_utf8_error"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/boxed_as_ref_utf8_error"

enum Value {
    Number(u64),
    Bytes(Vec<u8>),
}

fn inspect(value: &mut Box<Value>) -> u64 {
    match value.as_ref() {
        Value::Number(n) => *n,
        Value::Bytes(bytes) => bytes.len() as u64,
    }
}

fn check_error(bytes: Vec<u8>, valid: usize, len: Option<usize>) {
    match String::from_utf8(bytes) {
        Ok(_) => panic!("expected invalid UTF-8"),
        Err(error) => {
            let utf8 = error.utf8_error();
            assert!(utf8.valid_up_to() == valid);
            assert!(utf8.error_len() == len);
            assert!(error.as_bytes().len() > valid);
        }
    }
}

fn main() {
    let mut value = Box::new(Value::Number(43));
    assert!(inspect(&mut value) == 43);
    *value = Value::Bytes(vec![3, 5]);
    assert!(inspect(&mut value) == 2);
    check_error(vec![65, 66, 255], 2, Some(1));
    check_error(vec![65, 226, 130], 1, None);
}
