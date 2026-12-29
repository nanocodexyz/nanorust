// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="fs_as_ref_path"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: cd "%t.dir" && timeout 10 "target/debug/fs_as_ref_path"

use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

struct Selected {
    other: PathBuf,
    path: PathBuf,
}

impl AsRef<Path> for Selected {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

fn link(source: &Selected, dest: impl AsRef<Path>) -> std::io::Result<()> {
    fs::hard_link(source, dest.as_ref())
}

fn main() {
    let source = Selected {
        other: PathBuf::from("other"),
        path: PathBuf::from("source"),
    };
    fs::write(&source.other, b"other").unwrap();
    fs::write(&source.path, b"first").unwrap();
    assert!(link(&source, "other").unwrap_err().kind() == ErrorKind::AlreadyExists);
    link(&source, "dest").unwrap();
    assert!(link(&source, "dest").unwrap_err().kind() == ErrorKind::AlreadyExists);
    fs::write(&source.path, b"second").unwrap();
    assert!(fs::read("dest").unwrap() == b"second");
    fs::remove_file(&source).unwrap();
    assert!(fs::remove_file(&source).unwrap_err().kind() == ErrorKind::NotFound);
    assert!(link(&source, "missing").unwrap_err().kind() == ErrorKind::NotFound);
    assert!(fs::read("dest").unwrap() == b"second");
    assert!(fs::read(&source.other).unwrap() == b"other");
    assert!(fs::remove_file("dest\0suffix").unwrap_err().kind() == ErrorKind::InvalidInput);
    assert!(fs::hard_link("dest", "new\0suffix").unwrap_err().kind() == ErrorKind::InvalidInput);
    let dest = Selected {
        other: PathBuf::from("ignored"),
        path: PathBuf::from("dest"),
    };
    fs::hard_link(&&dest, &source).unwrap();
    fs::remove_file(dest).unwrap();
    assert!(fs::read(&source.path).unwrap() == b"second");
    fs::remove_file(source.path).unwrap();
    fs::remove_file(&source.other).unwrap();
}
