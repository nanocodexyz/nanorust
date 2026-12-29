// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bufreader_dyn"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/bufreader_dyn"

use std::fs::File;
use std::io::{BufRead, BufReader, Read};

fn check(reader: &mut dyn BufRead) {
    assert!(reader.fill_buf().unwrap() == b"abcd".as_slice());
    reader.consume(1);
    let mut bytes = [0u8; 2];
    reader.read_exact(&mut bytes).unwrap();
    assert!(bytes.as_slice() == b"bc".as_slice());
    let mut line = String::new();
    assert!(reader.read_line(&mut line).unwrap() == 3);
    assert!(line == "de\n");
    assert!(reader.skip_until(b':').unwrap() == 5);
    let mut tail = Vec::new();
    assert!(reader.read_until(b'!', &mut tail).unwrap() == 3);
    assert!(tail.as_slice() == b"xy!".as_slice());
    assert!(reader.read_to_end(&mut tail).unwrap() == 1);
    assert!(tail.as_slice() == b"xy!z".as_slice());
    assert!(reader.fill_buf().unwrap().is_empty());
    assert!(reader.skip_until(b'?').unwrap() == 0);
    assert!(reader.read_exact(&mut bytes).unwrap_err().kind() == std::io::ErrorKind::UnexpectedEof);
}

fn main() {
    std::fs::write("input", b"abcde\nskip:xy!z").unwrap();
    let reader = BufReader::with_capacity(4, File::open("input").unwrap());
    let mut boxed: Box<dyn BufRead + Send> = Box::new(reader);
    check(&mut *boxed);
}
