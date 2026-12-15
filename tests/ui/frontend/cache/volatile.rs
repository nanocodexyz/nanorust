// RUN: cp -R "%S/Inputs" "%t"
// RUN: cp "%s" "%t/main.rs"
// RUN: cd "%t" && env -u COLUMNS NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" TERM=aaa %nanorust build --release --locked --offline
// RUN: cd "%t" && env -u COLUMNS NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" TERM=aaa SHLVL=9 _=/x PYRAMID_UNUSED=1 %nanorust build --release --locked --offline 2>&1 | %FileCheck "%s" --check-prefix=HIT
// RUN: cd "%t" && env -u COLUMNS NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" TERM=bbb %nanorust build --release --locked --offline
// RUN: "%t/target/release/cache_fixture" | %FileCheck "%s"
// RUN: rm -rf "%t/target"
// RUN: cd "%t" && env -u COLUMNS NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" TERM=bbb %nanorust build --release --locked --offline 2>&1 | %FileCheck "%s" --check-prefix=RESTORE
// RUN: cd "%t" && env NANORUST_HOME="%t.home" NANORUST_STORE="%t.store" TERM=bbb COLUMNS=80 %nanorust build --release --locked --offline
// RUN: "%t/target/release/cache_fixture" | %FileCheck "%s" --check-prefix=SET
// HIT: inputs and outputs unchanged
// CHECK: bbb -
// RESTORE: outputs restored from the store
// SET: bbb 80

fn main() {
    println!("{} {}", env!("TERM"), option_env!("COLUMNS").unwrap_or("-"));
}
