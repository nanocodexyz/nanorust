// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_split_reunite"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/let stream = other.stream.clone();/let stream: bool = other.stream.clone();/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: ::reunite: Type("mismatched types

use std::sync::Arc;

pub trait Shared {}

pub struct ReadHalf<S: Shared> {
    stream: Arc<S>,
}

pub struct WriteHalf<S: Shared> {
    stream: Arc<S>,
    shutdown_on_drop: bool,
}

pub struct ReuniteError<S: Shared>(pub ReadHalf<S>, pub WriteHalf<S>);

pub fn split<S: Shared>(stream: S) -> (ReadHalf<S>, WriteHalf<S>) {
    let shared = Arc::new(stream);
    (
        ReadHalf {
            stream: shared.clone(),
        },
        WriteHalf {
            stream: shared,
            shutdown_on_drop: true,
        },
    )
}

impl<S: Shared> ReadHalf<S> {
    pub fn reunite(self, mut other: WriteHalf<S>) -> Result<Arc<S>, ReuniteError<S>> {
        if !Arc::ptr_eq(&self.stream, &other.stream) {
            return Err(ReuniteError(self, other));
        }
        other.shutdown_on_drop = false;
        let stream = other.stream.clone();
        drop(other);
        drop(self);
        Ok(stream)
    }
}

pub struct Socket(pub u32);

impl Shared for Socket {}

pub fn round_trip(socket: Socket) -> Result<Arc<Socket>, ReuniteError<Socket>> {
    let (reader, writer) = split(socket);
    reader.reunite(writer)
}
