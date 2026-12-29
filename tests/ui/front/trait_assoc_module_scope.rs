// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="trait_assoc_module_scope"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/trait_assoc_module_scope"
// RUN: sed 's/^fn main()/use collision::Other; fn main()/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: associated item not found

trait Int {
    fn from_bool(b: bool) -> Self;
    fn add_flag(self, b: bool) -> Self;
}

impl Int for u32 {
    fn from_bool(b: bool) -> Self {
        b as u32
    }

    fn add_flag(self, b: bool) -> Self {
        self + Self::from_bool(b)
    }
}

mod collision {
    pub trait Other {
        fn from_bool(b: bool) -> Self;
    }

    impl Other for u32 {
        fn from_bool(_: bool) -> Self {
            99
        }
    }
}

fn main() {
    assert!(41u32.add_flag(true) == 42);
    assert!(u32::from_bool(false) == 0);
}
