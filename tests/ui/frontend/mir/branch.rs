// RUN: %rustc --edition=2024 --crate-type=lib --emit=mir="%t.mir" "%s"
// RUN: %FileCheck "%s" --input-file="%t.mir"

// CHECK-LABEL: fn choose(
// CHECK: switchInt(copy _1) -> [0: {{bb[0-9]+}}, otherwise: {{bb[0-9]+}}];
// CHECK-DAG: _0 = const 17_u32;
// CHECK-DAG: _0 = const 23_u32;
// CHECK: return;
pub fn choose(flag: bool) -> u32 {
    if flag { 17 } else { 23 }
}
