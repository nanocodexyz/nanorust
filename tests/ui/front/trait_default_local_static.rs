// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="trait_default_local_static"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sed 's/DIGITS/OTHER/g' "%t.dir/src/lib.rs" > "%t.dir/src/nested.rs"
// RUN: echo 'pub mod nested;' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/Space => b. .,/Space => DIGITS[0],/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/negative" NANORUST_REMOTE=off %nanorust build -j 1 --target-dir bad 2>&1 | %FileCheck "%s"
// CHECK: ::encode: Unsupported("unresolved name"

pub enum Token {
    Space,
    Digit(u8),
}

pub trait Encode {
    fn encode(&self, token: Token) -> u8 {
        use self::Token::*;
        match token {
            Space => b' ',
            Digit(index) => {
                static DIGITS: [u8; 16] = *b"0123456789abcdef";
                DIGITS[(index & 15) as usize]
            }
        }
    }
}

pub struct Encoder;
impl Encode for Encoder {}

pub fn sample(token: Token) -> u8 {
    Encoder.encode(token)
}
