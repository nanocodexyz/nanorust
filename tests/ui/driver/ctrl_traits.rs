// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="ctrl_traits"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1

use std::collections::BTreeMap;
use std::io::{self, Write};
use std::num::FpCategory;

pub fn wide(f: f64) -> FpCategory {
    f.classify()
}

pub fn narrow(f: f32) -> FpCategory {
    f.classify()
}

pub fn replace(target: &mut BTreeMap<String, String>, source: &BTreeMap<String, String>) {
    target.clone_from(source);
}

pub struct Sink;

impl Write for Sink {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        Ok(data.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn relay<W: Write>(mut writer: W, data: &[u8]) -> io::Result<()> {
    writer.write_all(data)
}

pub fn forward(writer: &mut Sink, data: &[u8]) -> io::Result<()> {
    relay(writer, data)
}
