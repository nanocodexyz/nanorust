// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="foreign_static"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/foreign_static"

unsafe extern "C" {
    #[link_name = "environ"]
    static ENV_ALIAS: *const *const u8;
}

fn read_pointer() -> *const *const u8 {
    unsafe extern "C" {
        static environ: *const *const u8;
    }
    unsafe { environ }
}

fn main() {
    let ptr = read_pointer();
    assert!(!ptr.is_null());
    assert!(ptr == unsafe { ENV_ALIAS });
}
