// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="file_read_exact_at"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/file_read_exact_at"

use std::fs::File;
use std::io::{ErrorKind, Read};
use std::os::unix::fs::FileExt;

fn read(file: &File, offset: u64, len: usize) -> std::io::Result<Vec<u8>> {
    let mut bytes = vec![0u8; len];
    file.read_exact_at(&mut bytes, offset)?;
    Ok(bytes)
}

fn main() {
    std::fs::write("input", b"0123456789").unwrap();
    let mut file = File::open("input").unwrap();
    let mut buf = [0; 2];
    file.read_exact_at(&mut buf, 1).unwrap();
    assert!(buf == [b'1', b'2']);
    assert!(file.read(&mut buf).unwrap() == 2 && buf == [b'0', b'1']);
    assert!(read(&file, 6, 4).unwrap().as_slice() == b"6789".as_slice());
    file.read_exact_at(&mut [], u64::MAX).unwrap();
    assert!(file.read_exact_at(&mut buf, 9).unwrap_err().kind() == ErrorKind::UnexpectedEof);
    assert!(file.read_exact_at(&mut buf, 4294967297).unwrap_err().kind() == ErrorKind::UnexpectedEof);
    assert!(file.read(&mut buf).unwrap() == 2 && buf == [b'2', b'3']);
    const EBADF: i32 = 9;
    let write_only = File::create("output").unwrap();
    let error = write_only.read_exact_at(&mut buf, 0).unwrap_err();
    assert!(error.raw_os_error() == Some(EBADF));
}
