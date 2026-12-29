// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="private_deref_field"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs"
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/pub(crate) Vec<u8>/Vec<u8>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: field not found on the type or through Deref
// RUN: sed 's/Wrapper<T>(T)/Wrapper<T>(pub T)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=SHADOW
// SHADOW: method not found

mod storage {
    pub struct Wrapper<T>(T);

    impl<T> std::ops::Deref for Wrapper<T> {
        type Target = T;

        fn deref(&self) -> &T {
            &self.0
        }
    }

    pub mod child {
        pub fn direct<T>(value: &super::Wrapper<T>) -> &T {
            &value.0
        }
    }
}

mod data {
    pub struct Row(pub(crate) Vec<u8>);
}

pub struct Table {
    row: storage::Wrapper<data::Row>,
}

impl Table {
    pub fn bytes(&self) -> &[u8] {
        self.row.0.as_ref()
    }
}
