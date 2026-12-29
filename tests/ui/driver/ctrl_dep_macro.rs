// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="ctrl_dep_macro"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: printf 'mod macros;\npub type Output = u8;\n' > "%t.dir/provider/src/lib.rs"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/macros.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/use renamed::supply;/use renamed::disabled as supply;/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

#[macro_export(local_inner_macros)]
macro_rules! supply {
    ($($name:ident)*) => { $(helper! { $name })* };
}

#[macro_export(local_inner_macros)]
macro_rules! helper {
    ($name:ident) => { body! { $name } };
}

#[macro_export]
macro_rules! body {
    ($name:ident) => {
        pub fn $name(self) -> $crate::Output {
            27
        }
    };
}

#[cfg(any())]
#[macro_export]
macro_rules! disabled {
    ($($name:ident)*) => { $crate::supply! { $($name)* } };
}

// client
extern crate provider as renamed;

mod nested {
    use renamed::supply;

    pub struct Reader;

    impl Reader {
        supply! { first second }
    }
}

pub fn read() -> u8 {
    nested::Reader.first() + nested::Reader.second()
}
