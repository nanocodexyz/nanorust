// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="bufreader_generic"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '/^fn main/,$d' "%s" | grep -v '^//' > "%t.dir/src/lib.rs"
// RUN: printf 'use bufreader_generic::{Window, peek, exact};\nuse std::io::{BufRead, BufReader, Read, Write, ErrorKind};\n' > "%t.dir/src/main.rs"
// RUN: sed -n '/^fn main/,$p' "%s" >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/bufreader_generic"

use std::io::{BufRead, BufReader, Error, ErrorKind, Read, Result};

pub struct Window<T> {
    pub stream: T,
    pub calls: usize,
}

impl<T: Read> Read for Window<T> {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize> {
        self.calls += 1;
        if self.calls == 1 {
            return Err(Error::from(ErrorKind::WouldBlock));
        }
        if self.calls == 3 {
            return Err(Error::from(ErrorKind::Interrupted));
        }
        let length = buf.len().min(3);
        let mut received = 0;
        while received < length {
            let count = self.stream.read(&mut buf[received..length])?;
            if count == 0 {
                break;
            }
            received += count;
        }
        Ok(received)
    }
}

pub fn peek<S: Read>(reader: &mut BufReader<S>) -> Result<&[u8]> {
    reader.fill_buf()
}

pub fn exact<R: BufRead>(reader: &mut R) -> Result<[u8; 2]> {
    let mut bytes = [0; 2];
    reader.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn main() {
    use std::net::{TcpListener, TcpStream};
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mut sender = TcpStream::connect(("127.0.0.1", listener.local_addr().unwrap().port())).unwrap();
    let (stream, _) = listener.accept().unwrap();
    sender.write_all(b"abcdef").unwrap();
    drop(sender);
    let mut reader = BufReader::with_capacity(4, Window { stream, calls: 0 });
    assert!(peek(&mut reader).unwrap_err().kind() == ErrorKind::WouldBlock);
    assert!(reader.buffer().is_empty());
    assert!(peek(&mut reader).unwrap() == b"abc".as_slice());
    assert!(peek(&mut reader).unwrap() == b"abc".as_slice());
    reader.consume(2);
    assert!(reader.buffer() == b"c".as_slice());
    assert!(exact(&mut reader).unwrap() == [b'c', b'd']);
    assert!(exact(&mut reader).unwrap() == [b'e', b'f']);
    assert!(peek(&mut reader).unwrap().is_empty());
    assert!(exact(&mut reader).unwrap_err().kind() == ErrorKind::UnexpectedEof);
    assert!(reader.into_inner().calls == 6);
}
