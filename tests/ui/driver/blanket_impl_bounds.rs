// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/consumer"
// RUN: sed 's/read(.mut Pipe(41))/42u32.read()/' "%t.dir/src/main.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: ::main: Unsupported("method not found"

pub trait Source {
    fn value(&mut self) -> u32;
}

pub trait Extra: Source {
    fn read(&mut self) -> u32 {
        self.value() + 1
    }
}

impl<T: Source + ?Sized> Extra for T {}

// client
use provider::{Extra, Source};

struct Pipe(u32);

impl Source for Pipe {
    fn value(&mut self) -> u32 {
        self.0
    }
}

fn read<R: Source>(item: &mut R) -> u32 {
    item.read()
}

fn main() {
    assert_eq!(read(&mut Pipe(41)), 42);
}
