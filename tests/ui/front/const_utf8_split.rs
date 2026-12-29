// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_utf8_split"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_utf8_split"
// RUN: sed 's/part("βeta", 2)/part("βeta", 6)/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: static initializer

const fn trim(text: &'static str) -> &'static str {
    let bytes = text.as_bytes();
    if bytes.len() > 1 && bytes[bytes.len() - 1] == b'_' {
        match core::str::from_utf8(bytes.split_at(bytes.len() - 1).0) {
            Ok(name) => name,
            Err(_) => text,
        }
    } else {
        text
    }
}

const fn part(text: &'static str, at: usize) -> &'static str {
    match core::str::from_utf8(text.as_bytes().split_at(at).1) {
        Ok(value) => value,
        Err(_) => "invalid",
    }
}

macro_rules! names {
    ($($name:ident),*) => { [$(trim(stringify!($name))),*] };
}

const NAMES: [&str; 3] = names!(in_, add, if_);
static TAIL: &str = part("βeta", 2);
const INVALID: &str = part("βeta", 1);
const EMPTY: &str = part("βeta", 5);

mod shadow {
    mod core {
        pub mod str {
            pub const fn from_utf8(_: &[u8]) -> Result<&'static str, ()> {
                Ok("local")
            }
        }
    }

    pub const WORD: &str = match core::str::from_utf8(b"other") {
        Ok(s) => s,
        Err(_) => "err",
    };
}

fn main() {
    assert!(NAMES[0] == "in" && NAMES[1] == "add" && NAMES[2] == "if");
    assert!(TAIL == "eta" && INVALID == "invalid" && EMPTY == "");
    assert!(shadow::WORD == "local");
}
