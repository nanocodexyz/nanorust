// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_table_helper"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_table_helper"
// RUN: sed 's/const fn mix(h:/fn mix(h:/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: constants need const eval

struct Row {
    code: u8,
    extra: Option<u8>,
}

impl Row {
    const fn uses(&self, mask: u8) -> bool {
        self.code & mask != 0
    }
}

const ROWS: &[Row] = &[Row { code: 1, extra: None }, Row { code: 2, extra: Some(0) }];

const FLAGS: [u32; 2] = {
    let mut flags = [0u32; 2];
    let mut i = 0;
    while i < ROWS.len() {
        let row = &ROWS[i];
        if row.extra.is_some() || row.uses(4) {
            flags[i] |= 8;
        }
        if row.extra.is_none() {
            flags[i] |= 4;
        }
        i += 1;
    }
    flags
};

const fn mix(_: u32, _: u8) -> u32 {
    0
}

const fn fold(rows: &[Row]) -> u32 {
    const fn mix(h: u32, byte: u8) -> u32 {
        (h ^ byte as u32).wrapping_mul(3)
    }
    let mut h = 1u32;
    let mut i = 0;
    while i < rows.len() {
        let row = &rows[i];
        h = mix(h, row.code);
        h = mix(h, match row.extra {
            Some(k) => k + 1,
            None => 0,
        });
        i += 1;
    }
    h
}

struct Descriptor {
    value: u32,
}

const TABLE: Descriptor = Descriptor { value: fold(ROWS) };

fn main() {
    assert!(FLAGS[0] == 4 && FLAGS[1] == 8);
    assert!(TABLE.value == 21 && mix(7, 0) == 0);
}
