// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bufreader_capacity"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/bufreader_capacity"

use std::io::{BufRead, BufReader, Read, Result};

struct Pattern(u8);

impl Read for Pattern {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        for byte in buf.iter_mut() {
            *byte = self.0;
            self.0 += 1;
        }
        Ok(buf.len())
    }
}

fn main() {
    let mut empty = BufReader::with_capacity(0, Pattern(7));
    assert!(empty.fill_buf().unwrap().is_empty());
    let mut bytes = [0; 5];
    empty.read_exact(&mut bytes).unwrap();
    assert!(bytes == [7, 8, 9, 10, 11]);
    assert!(empty.buffer().is_empty());

    let mut pattern = Pattern(1);
    let mut reader = BufReader::with_capacity(4, &mut pattern);
    assert!(reader.read(&mut bytes).unwrap() == 5);
    assert!(bytes == [1, 2, 3, 4, 5]);
    assert!(reader.buffer().is_empty());
    assert!(reader.read(&mut bytes[..1]).unwrap() == 1 && bytes[0] == 6);
    assert!(reader.buffer() == [7, 8, 9].as_slice());
    let ptr = reader.fill_buf().unwrap().as_ptr();
    reader.consume(1);
    assert!(reader.fill_buf().unwrap().as_ptr() == unsafe { ptr.add(1) });
    assert!(reader.read(&mut bytes).unwrap() == 2);
    assert!(bytes == [8, 9, 3, 4, 5]);
    assert!(reader.fill_buf().unwrap() == [10, 11, 12, 13].as_slice());
}
