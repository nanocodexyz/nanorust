// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/type Error = E;/type Error = u16;/' "%t.dir/src/lib.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::borrow: Type("mismatched types:
// CHECK-SAME: u16

pub trait Access<'de> {
    type Error;
}

impl<'de, A: Access<'de>> Access<'de> for &mut A {
    type Error = A::Error;
}

pub struct Wrap<A>(pub A);

pub trait Read<'de> {
    type Error;
}

impl<'de, A: Access<'de>> Read<'de> for Wrap<A> {
    type Error = A::Error;
}

pub trait Visitor<'de> {
    fn visit<A: Access<'de>>(self, a: A) -> Result<(), A::Error>;
    fn read<A: Read<'de>>(self, a: A) -> Result<(), A::Error>;
}

// client
use provider::{Access, Visitor, Wrap};

struct Seq<E>(E);

impl<'de, E> Access<'de> for Seq<E> {
    type Error = E;
}

pub fn borrow<'de, E, V: Visitor<'de>>(v: V, e: E) -> Result<(), E> {
    let mut seq = Seq(e);
    v.visit(&mut seq)
}

pub fn wrap<'de, A: Access<'de>, V: Visitor<'de>>(v: V, a: A) -> Result<(), A::Error> {
    v.read(Wrap(a))
}
