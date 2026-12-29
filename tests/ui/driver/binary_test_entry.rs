// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: echo '[package]' > "%t.dir/Cargo.toml"
// RUN: echo 'name = "binary-test-entry"' >> "%t.dir/Cargo.toml"
// RUN: echo 'version = "0.1.0"' >> "%t.dir/Cargo.toml"
// RUN: echo 'edition = "2024"' >> "%t.dir/Cargo.toml"
// RUN: cp "%s" "%t.dir/src/main.rs"
// RUN: env HOME="%t.dir" PATH=/nonexistent %nanorust test --standalone --jit --manifest-path "%t.dir/Cargo.toml" | %FileCheck "%s"
// RUN: env HOME="%t.dir" PATH=/nonexistent %nanorust test --standalone --jit --manifest-path "%t.dir/Cargo.toml" | %FileCheck "%s"
// CHECK: called binary entry
// CHECK-NEXT: test calls_original_main ... ok
// CHECK-NEXT: test result: ok. 1 passed; 0 failed; 0 ignored

fn main() -> std::process::ExitCode {
    println!("called binary entry");
    std::process::ExitCode::FAILURE
}

#[test]
fn calls_original_main() {
    let _ = main();
}
