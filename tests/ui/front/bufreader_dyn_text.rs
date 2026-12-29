// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bufreader_dyn_text"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/bufreader_dyn_text"

use std::fs::File;
use std::io::{BufRead, BufReader, ErrorKind, Read};

fn check(reader: &mut dyn BufRead) {
    let mut text = String::from("a");
    assert!(reader.read_line(&mut text).unwrap_err().kind() == ErrorKind::InvalidData);
    assert!(text == "a");
    assert!(reader.read_line(&mut text).unwrap() == 4);
    assert!(text == "a€\n");
    assert!(reader.read_to_string(&mut text).unwrap_err().kind() == ErrorKind::InvalidData);
    assert!(text == "a€\n");
}

fn main() {
    std::fs::write("input", b"x\xff\n\xe2\x82\xac\n\xe2\x82").unwrap();
    let mut reader = BufReader::with_capacity(2, File::open("input").unwrap());
    check(&mut reader);
}
