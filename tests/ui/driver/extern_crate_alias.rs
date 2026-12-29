// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/provider as renamed/provider as other/' "%t.dir/src/lib.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: sig_err
// CHECK-SAME: unresolved dyn trait bound

pub mod de {
    pub trait Expected {}
    pub trait Visitor<'de> {
        type Value;
    }
}

// client
extern crate provider as renamed;

pub mod consumer {
    use renamed::de::{self, Expected};

    pub fn inspect(_expected: &dyn Expected) {}

    pub fn visit<'de, V>(_: V, value: V::Value) -> V::Value
    where
        V: de::Visitor<'de>,
    {
        value
    }
}
