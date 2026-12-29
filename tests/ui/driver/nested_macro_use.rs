// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src/layer"
// RUN: printf '[package]\nname="nested_macro_use"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: printf '#[macro_use]\nmod layer;\npub mod consumer;\n' > "%t.dir/src/lib.rs"
// RUN: printf '#[macro_use]\nmod rules;\n' > "%t.dir/src/layer/mod.rs"
// RUN: sed '/^\/\/ consumer/,$d' "%s" | grep -v '^//' > "%t.dir/src/layer/rules.rs"
// RUN: sed '1,/^\/\/ consumer/d' "%s" > "%t.dir/src/consumer.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: mv "%t.dir/src/layer/mod.rs" "%t.dir/src/layer.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: printf 'mod rules;\n' > "%t.dir/src/layer.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: printf '#[macro_use]\nmod rules;\n' > "%t.dir/src/layer.rs"
// RUN: printf 'mod layer;\npub mod consumer;\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: printf 'pub mod consumer;\n#[macro_use]\nmod layer;\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: printf '#[cfg(any())]\n#[macro_use]\nmod layer;\npub mod consumer;\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: sig_err crate::consumer::Selected
// CHECK-SAME: Unsupported("unresolved type path"{{.*}}["Choice"]

macro_rules! declare {
    ($name:ident { $($item:ident),+ }) => {
        pub enum $name { $($item),+ }
    };
}

// consumer
declare!(Choice { Left, Right });
pub type Selected = Choice;
