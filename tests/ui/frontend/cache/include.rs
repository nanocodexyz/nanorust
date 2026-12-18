// RUN: cp -R "%S/Inputs" "%t"
// RUN: cp "%s" "%t/main.rs"
// RUN: echo 'pub fn value() {} // before' > "%t/data.rs"
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" %nanorust build --release --locked --offline
// RUN: echo 'pub fn value() {} // after' > "%t/data.rs"
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" %nanorust build --release --locked --offline
// RUN: "%t/target/release/cache_fixture" | %FileCheck "%s"
// RUN: rm -rf "%t/target"
// RUN: echo 'pub fn value() {} // store' > "%t/data.rs"
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" NANORUST_JOURNAL=0 %nanorust build --release --locked --offline
// RUN: "%t/target/release/cache_fixture" | %FileCheck "%s" --check-prefix=STORE
// CHECK: // after
// STORE: // store

mod data;

macro_rules! source {
    ($($path:tt)*) => {
        include_str!($($path)*)
    };
}

fn main() {
    data::value();
    print!("{}", source!(concat!(env!("CARGO_MANIFEST_DIR"), "/data.rs")));
}
