// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/ws/deplib/src" "%t.dir/ws/app/src"
// RUN: printf '[workspace]\nmembers = ["deplib", "app"]\n' > "%t.dir/ws/Cargo.toml"
// RUN: printf '[package]\nname="libc"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/ws/deplib/Cargo.toml"
// RUN: printf 'pub fn shadow_ok() -> u32 { 42 }\n' > "%t.dir/ws/deplib/src/lib.rs"
// RUN: printf '[package]\nname="export_dedup_bin"\nversion="0.1.0"\nedition="2024"\n\n[dependencies]\nlibc={path="../deplib"}\n' > "%t.dir/ws/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/ws/app/src/main.rs"
// RUN: cd "%t.dir/ws" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -p export_dedup_bin -j 1 2>"%t.dir/stderr.txt"
// RUN: timeout 10 "%t.dir/ws/target/debug/export_dedup_bin" | %FileCheck "%s"
// CHECK: shadow_ok=42
fn main() {
    println!("shadow_ok={}", libc::shadow_ok());
}
