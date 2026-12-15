// RUN: %rustc --edition=2024 --crate-type=lib --emit=mir="%t.mir" "%s"
// RUN: %FileCheck "%s" --input-file="%t.mir"

// CHECK-LABEL: fn shared_hash(
// CHECK: bb0:
// CHECK: return;
pub fn shared_hash(input: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0usize;
    while i < input.len() {
        h ^= input[i] as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
}

// CHECK-LABEL: fn shared_validate(
// CHECK: bb0:
// CHECK: return;
pub fn shared_validate(data: &[u8], expected: u64) -> bool {
    shared_hash(data) == expected
}
