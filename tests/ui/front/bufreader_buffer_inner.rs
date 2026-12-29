// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bufreader_buffer_inner"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/bufreader_buffer_inner"

use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::rc::Rc;

struct Input {
    file: File,
    owner: Rc<u64>,
}

impl Read for Input {
    fn read(&mut self, data: &mut [u8]) -> std::io::Result<usize> {
        self.file.read(data)
    }
}

fn check_owned_reader() {
    std::fs::write("input", b"one\ntwo\nXYZ").unwrap();
    let track = Rc::new(47u64);
    {
        let input = Input {
            file: File::open("input").unwrap(),
            owner: track.clone(),
        };
        let mut reader = BufReader::with_capacity(8, input);
        let mut line = Vec::new();
        assert!(reader.buffer().is_empty());
        assert!(reader.read_until(b'\n', &mut line).unwrap() == 4);
        assert!(reader.buffer() == b"two\n".as_slice());
        let mut taken = reader.into_inner();
        assert!(Rc::strong_count(&track) == 2 && *taken.owner == 47);
        let mut data = [0u8; 3];
        taken.read_exact(&mut data).unwrap();
        assert!(data.as_slice() == b"XYZ".as_slice());
    }
    assert!(Rc::strong_count(&track) == 1);
}

fn main() {
    check_owned_reader();
    std::fs::write("input", b"ab\ncdefghij").unwrap();
    let mut reader = BufReader::with_capacity(8, File::open("input").unwrap());
    assert!(reader.buffer().is_empty());
    let mut line = Vec::new();
    assert!(reader.read_until(b'\n', &mut line).unwrap() == 3);
    assert!(reader.buffer() == b"cdefg".as_slice());
    let start = reader.buffer().as_ptr();
    let mut byte = [0u8; 1];
    reader.read_exact(&mut byte).unwrap();
    assert!(byte[0] == b'c');
    assert!(reader.buffer() == b"defg".as_slice());
    assert!(reader.buffer().as_ptr() == unsafe { start.add(1) });
    let mut file = reader.into_inner();
    let mut rest = [0u8; 3];
    file.read_exact(&mut rest).unwrap();
    assert!(rest.as_slice() == b"hij".as_slice());
}
