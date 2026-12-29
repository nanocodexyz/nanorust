// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="pinned_supertraits"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/\.flush()/\.missing()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: method not found
use std::pin::Pin;

pub trait ReadSide {
    fn read(self: Pin<&mut Self>, bytes: &mut [u8]) -> usize;
}

pub trait WriteSide {
    fn write(self: Pin<&mut Self>, bytes: &[u8]) -> usize;
    fn flush(self: Pin<&mut Self>);
}

pub trait Channel: ReadSide + WriteSide + Send + Unpin {}

impl ReadSide for Box<dyn Channel> {
    fn read(self: Pin<&mut Self>, bytes: &mut [u8]) -> usize {
        Pin::new(&mut **self.get_mut()).read(bytes)
    }
}

impl WriteSide for Box<dyn Channel> {
    fn write(self: Pin<&mut Self>, bytes: &[u8]) -> usize {
        Pin::new(&mut **self.get_mut()).write(bytes)
    }

    fn flush(self: Pin<&mut Self>) {
        Pin::new(&mut **self.get_mut()).flush()
    }
}
