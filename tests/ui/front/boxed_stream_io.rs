// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="boxed_stream_io"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^fn transfer/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: printf 'use boxed_stream_io::Stream;\nuse std::io::{ErrorKind, Read, Write};\n' > "%t.dir/src/main.rs"
// RUN: sed -n '/^fn transfer/,$p' "%s" >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/boxed_stream_io"

use std::io::{Error, ErrorKind, Read, Result, Write};

pub struct Stream {
    pub byte: u8,
    pub flushed: bool,
}

impl Read for Stream {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        if !self.flushed {
            return Err(Error::from(ErrorKind::WouldBlock));
        }
        if buf.is_empty() {
            return Ok(0);
        }
        buf[0] = self.byte;
        self.flushed = false;
        Ok(1)
    }
}

impl Write for Stream {
    fn write(&mut self, buf: &[u8]) -> Result<usize> {
        if buf.is_empty() {
            return Err(Error::from(ErrorKind::InvalidInput));
        }
        self.byte = buf[0];
        self.flushed = false;
        Ok(1)
    }

    fn flush(&mut self) -> Result<()> {
        if self.flushed {
            return Err(Error::from(ErrorKind::BrokenPipe));
        }
        self.flushed = true;
        Ok(())
    }
}

fn transfer(stream: &mut Box<Stream>, byte: u8) {
    let mut buf = [0, 77];
    assert!(stream.write(&[]).unwrap_err().kind() == ErrorKind::InvalidInput);
    assert!(stream.write(&[byte, 99]).unwrap() == 1);
    assert!(stream.read(&mut buf).unwrap_err().kind() == ErrorKind::WouldBlock);
    stream.flush().unwrap();
    assert!(stream.flush().unwrap_err().kind() == ErrorKind::BrokenPipe);
    assert!(stream.read(&mut []).unwrap() == 0);
    assert!(stream.read(&mut buf).unwrap() == 1);
    assert!(buf[0] == byte && buf[1] == 77);
}

fn main() {
    let mut stream = Box::new(Stream { byte: 0, flushed: false });
    transfer(&mut stream, 42);
    transfer(&mut stream, 17);
    let mut out = Box::new(Vec::<u8>::new());
    assert!(out.write(&[5, 6]).unwrap() == 2);
    out.flush().unwrap();
    assert!(out[1] == 6);
}
