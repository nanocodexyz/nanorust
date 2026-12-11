// RUN: %rustc --edition=2024 --crate-type=lib --emit=mir="%t.mir" "%s"
// RUN: %FileCheck "%s" --input-file="%t.mir"

// CHECK-LABEL: fn process_batch(
// CHECK: bb0:
// CHECK: return;
pub fn process_batch(items: &[u32]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0usize;
    while i < items.len() {
        total = total.wrapping_add(items[i] as u64);
        i += 1;
    }
    total
}

// CHECK-LABEL: fn merge_results(
// CHECK: bb0:
// CHECK: return;
pub fn merge_results(a: u64, b: u64) -> u64 {
    a.wrapping_add(b).wrapping_mul(0x517c_c1b7_2722_0a95)
}

// CHECK-LABEL: fn partition_key(
// CHECK: bb0:
// CHECK: return;
pub fn partition_key(agent_id: u32, crate_hash: u64) -> u64 {
    (agent_id as u64).wrapping_mul(crate_hash) ^ 0x9e37_79b9_7f4a_7c15
}
