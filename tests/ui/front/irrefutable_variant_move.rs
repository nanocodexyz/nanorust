// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="irrefutable_variant_move"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/Infallible>/u8>/g' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: pattern binding that moves a droppable value
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs" && echo 'impl Drop for Owner { fn drop(&mut self) {} }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs" && echo 'pub enum Pair { Both { a: Arc<u8>, b: Arc<u8> } }' >> "%t.dir/src/lib.rs"
// RUN: echo 'pub fn duplicate(input: Pair) { let Pair::Both { a: _x, a: _y } = input; }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=DUP
// DUP: duplicate field in pattern

use std::convert::Infallible;
use std::sync::Arc;

pub fn take(input: Result<Arc<u8>, Infallible>) -> Arc<u8> {
    let Ok(value) = input;
    value
}

pub fn make(n: u8) -> Arc<u8> {
    let Ok(value) = Ok::<_, Infallible>(Arc::new(n));
    value
}

pub enum Owner {
    Value(Arc<u8>),
}

pub fn consume(input: Owner) {
    let Owner::Value(_value) = input;
}
