// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_method_bytes"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_method_bytes"
// RUN: sed 's/SHORT: \[u8; 2\]/SHORT: [u8; 1]/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: const array length mismatch

struct Word(u64);

impl Word {
    const TAGGED: Word = Word::pack(5, 0x1234);

    const fn pack(tag: u16, payload: u32) -> Word {
        Word(0xfff8_0000_0000_0000 | ((tag as u64) << 32) | payload as u64)
    }

    const fn to_bits(self) -> u64 {
        self.0
    }

    const fn low(self) -> u16 {
        self.0 as u16
    }
}

struct Small(u16);

impl Small {
    const fn to_bits(self) -> u16 {
        self.0 ^ 0x00ff
    }
}

const fn encode(word: Word) -> [u8; 2] {
    word.low().to_be_bytes()
}

const HIGH: u64 = Word::pack(4, 0).to_bits() >> 32;
const LONG: [u8; 8] = Word::TAGGED.to_bits().to_le_bytes();
const SHORT: [u8; 2] = Small(0xabcd).to_bits().to_be_bytes();
const LOW: [u8; 2] = encode(Word::TAGGED);
const DOUBLE: [u8; 8] = 1.0f64.to_bits().to_be_bytes();
const SINGLE: [u8; 4] = 1.0f32.to_bits().to_be_bytes();

fn main() {
    assert!(HIGH == 0xfff8_0004);
    assert!(LONG[0] == 0x34 && LONG[4] == 5 && LONG[7] == 0xff);
    assert!(SHORT[0] == 0xab && SHORT[1] == 0x32);
    assert!(LOW[0] == 0x12 && LOW[1] == 0x34);
    assert!(DOUBLE[0] == 0x3f && DOUBLE[1] == 0xf0);
    assert!(SINGLE[0] == 0x3f && SINGLE[1] == 0x80);
}
