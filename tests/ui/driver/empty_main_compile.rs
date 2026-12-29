// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" "%t.dir/implicit" "%t.dir/explicit"
// RUN: printf '[package]\nname="empty"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir/implicit" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir implicit/target
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir/explicit" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --standalone --target-dir explicit/target
// RUN: cmp "%t.dir/implicit/target/debug/empty" "%t.dir/explicit/target/debug/empty"
// RUN: %llvm-objdump -t "%t.dir/explicit/target/debug/empty" | %FileCheck "%s"
// CHECK-DAG: .text {{[0-9a-f]+}} _start{{$}}
// CHECK-DAG: .text {{[0-9a-f]+}} main{{$}}
fn main() {}
