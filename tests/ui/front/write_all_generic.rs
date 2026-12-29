// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="write_all_generic"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^fn main/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: printf 'use write_all_generic::{Window, send}; use std::io::ErrorKind;\n' > "%t.dir/src/main.rs"
// RUN: sed -n '/^fn main/,$p' "%s" >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/write_all_generic"

use std::io::{self, Error, ErrorKind, Write};

pub struct Window<T> {
    pub stream: T,
    pub calls: usize,
}

impl<T: Write> Write for Window<T> {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.calls += 1;
        match self.calls {
            2 => Err(Error::from(ErrorKind::Interrupted)),
            5 => Ok(0),
            6 => Err(Error::from(ErrorKind::WouldBlock)),
            _ => self.stream.write(&data[..1]),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

pub fn send<W: Write>(writer: &mut W, bytes: &[u8]) -> io::Result<()> {
    writer.write_all(bytes)
}

fn main() {
    let mut writer = Window { stream: Vec::<u8>::new(), calls: 0 };
    send(&mut writer, b"").unwrap();
    assert!(writer.calls == 0);
    send(&mut writer, b"abc").unwrap();
    assert!(writer.calls == 4);
    assert!(writer.stream.as_slice() == b"abc".as_slice());
    assert!(send(&mut writer, b"d").unwrap_err().kind() == ErrorKind::WriteZero);
    assert!(send(&mut writer, b"e").unwrap_err().kind() == ErrorKind::WouldBlock);
    assert!(writer.calls == 6);
    assert!(writer.stream.len() == 3);
}
