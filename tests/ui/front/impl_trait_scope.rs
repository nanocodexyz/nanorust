// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="impl_trait_scope"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: echo 'use other::Backup;' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/negative" NANORUST_REMOTE=off %nanorust build -j 1 --target-dir bad 2>&1 | %FileCheck "%s"
// CHECK: ::convert: Unsupported("associated item not found"

pub mod first {
    pub trait Construct {
        fn make<T>(input: T) -> Self;
        fn convert(input: u8) -> Self;
    }
}

pub mod other {
    pub trait Backup {
        fn make<T>(input: T) -> Self;
    }
}

pub struct Ticket(pub u8);

impl first::Construct for Ticket {
    fn make<T>(_: T) -> Self {
        Ticket(1)
    }

    fn convert(input: u8) -> Self {
        Ticket::make(input)
    }
}

impl other::Backup for Ticket {
    fn make<T>(_: T) -> Self {
        Ticket(2)
    }
}
