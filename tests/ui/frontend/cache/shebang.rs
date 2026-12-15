#!/**/[allow(unused)] fn value() -> u32 { 1 }
// RUN: cp -R "%S/Inputs" "%t"
// RUN: cp "%s" "%t/main.rs"
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" %nanorust build --release --locked --offline
// RUN: sed '1s/{ 1 }/{ 2 }/' "%s" > "%t/main.rs"
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" %nanorust build --release --locked --offline
// RUN: "%t/target/release/cache_fixture" | %FileCheck "%s"
// CHECK: value=2

fn main() {
    println!("value={}", value());
}
