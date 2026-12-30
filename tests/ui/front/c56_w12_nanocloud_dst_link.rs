// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/base/src" "%t.dir/alias/src" "%t.dir/top/src" "%t.dir/empty"
// RUN: printf '[workspace]\nmembers = ["base", "alias", "top"]\nresolver = "2"\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname = "base"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/base/Cargo.toml"
// RUN: printf '[package]\nname = "alias"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nbase = { path = "../base" }\n' > "%t.dir/alias/Cargo.toml"
// RUN: printf '[package]\nname = "top"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nbase = { path = "../base" }\nmy_alias = { package = "alias", path = "../alias" }\n' > "%t.dir/top/Cargo.toml"
// RUN: printf '#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub struct Part(pub u32);\n#[derive(Clone, Debug, PartialEq, Eq)]\npub enum StoreError { Backend(String) }\n' > "%t.dir/base/src/lib.rs"
// RUN: printf 'pub use base::{Part, StoreError};\npub fn check(p: &Part) -> Result<u32, StoreError> {\n    if p.0 == 0 { Err(StoreError::Backend("zero".into())) } else { Ok(p.0) }\n}\n' > "%t.dir/alias/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/top/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -p top -j 1
// RUN: "%t.dir/target/debug/top" | FileCheck "%s"
// CHECK: cross_nrx_type_identity_ok
// CHECK: from_blanket_across_nrx_ok
// CHECK: alias_reexport_ok
fn cross_nrx(p: &base::Part) -> Result<u32, base::StoreError> {
    my_alias::check(p)?;
    Ok(p.0 + 1)
}

fn from_blanket() -> Result<(), base::StoreError> {
    let p = base::Part(42);
    let val = my_alias::check(&p).map_err(base::StoreError::from)?;
    assert_eq!(val, 42);
    Ok(())
}

fn main() {
    match cross_nrx(&base::Part(10)) {
        Ok(11) => println!("cross_nrx_type_identity_ok"),
        other => println!("FAIL_cross: {other:?}"),
    }
    match from_blanket() {
        Ok(()) => println!("from_blanket_across_nrx_ok"),
        Err(e) => println!("FAIL_from: {e:?}"),
    }
    match my_alias::check(&base::Part(5)) {
        Ok(5) => println!("alias_reexport_ok"),
        other => println!("FAIL_alias: {other:?}"),
    }
}
