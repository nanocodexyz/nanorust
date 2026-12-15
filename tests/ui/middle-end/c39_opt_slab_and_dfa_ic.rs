// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

pub struct Special {
    pub max: u32,
    pub quit_id: u32,
    pub min_match: u32,
    pub max_match: u32,
}

impl Special {
    #[inline(always)]
    pub fn is_special(&self, id: u32) -> bool {
        id <= self.max
    }
    #[inline(always)]
    pub fn is_dead(&self, id: u32) -> bool {
        id == 0
    }
    #[inline(always)]
    pub fn is_quit(&self, id: u32) -> bool {
        id == self.quit_id
    }
    #[inline(always)]
    pub fn is_match(&self, id: u32) -> bool {
        self.min_match <= id && id <= self.max_match
    }
}

pub struct DenseDfa {
    pub classes: [u8; 256],
    pub table: Vec<u32>,
    pub special: Special,
    pub start: u32,
}

impl DenseDfa {
    #[inline(always)]
    pub fn next_state(&self, current: u32, input: u8) -> u32 {
        let cls = self.classes[input as usize] as usize;
        self.table[(current as usize) + cls]
    }

    // CHECK-LABEL: <c39_01_dfa_find_fwd_fast>:
    // CHECK: {{cmpl|cmp}}
    // CHECK: ret
    #[unsafe(no_mangle)]
    #[inline(never)]
    pub fn c39_01_dfa_find_fwd_fast(&self, haystack: &[u8], out_match: &mut Option<usize>) -> bool {
        let mut sid = self.start;
        let mut at = 0usize;
        let len = haystack.len();
        let mut mat: Option<usize> = None;
        while at < len {
            while at < len {
                let prev = self.next_state(sid, haystack[at]);
                if self.special.is_special(prev) || at + 1 >= len {
                    sid = prev;
                    break;
                }
                at += 1;
                sid = self.next_state(prev, haystack[at]);
                if self.special.is_special(sid) {
                    break;
                }
                at += 1;
            }
            if self.special.is_special(sid) {
                if self.special.is_match(sid) {
                    mat = Some(at);
                    *out_match = mat;
                } else if self.special.is_dead(sid) {
                    *out_match = mat;
                    return mat.is_some();
                } else if self.special.is_quit(sid) {
                    return false;
                }
            }
            at += 1;
        }
        *out_match = mat;
        mat.is_some()
    }
}

// CHECK-LABEL: <c39_02_state_machine_switch>:
// CHECK-NOT: {{cmpl[[:space:]]+[$]0x2,|cmp[[:space:]]+w[0-9]+,[[:space:]]+#2}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c39_02_state_machine_switch(code: &[u8], init: u64) -> u64 {
    let mut state = 0u32;
    let mut acc = init;
    for &op in code {
        match state {
            0 => {
                acc = acc.wrapping_add(op as u64);
                state = if op & 1 == 0 { 1 } else { 2 };
            }
            1 => {
                acc ^= (op as u64) << 3;
                state = if op < 128 { 2 } else { 0 };
            }
            2 => {
                acc = acc.wrapping_mul(3).wrapping_add(op as u64);
                state = if op & 3 == 0 { 0 } else { 1 };
            }
            _ => {
                state = 0;
            }
        }
    }
    acc
}

pub trait StepOp {
    fn apply(&self, acc: u64, x: u64) -> u64;
}

pub struct OpAdd(pub u64);
impl StepOp for OpAdd {
    fn apply(&self, acc: u64, x: u64) -> u64 {
        acc.wrapping_add(x ^ self.0)
    }
}

pub struct OpMul(pub u64);
impl StepOp for OpMul {
    fn apply(&self, acc: u64, x: u64) -> u64 {
        acc.wrapping_mul(self.0).wrapping_add(x)
    }
}

pub struct OpSub(pub u64);
impl StepOp for OpSub {
    fn apply(&self, acc: u64, x: u64) -> u64 {
        acc.wrapping_sub(x.wrapping_add(self.0))
    }
}

// CHECK-LABEL: <c39_03_dyn_loop_dispatch>:
// CHECK: {{leaq|adrp}}
// CHECK: {{cmpq|cmp}}
// CHECK: {{callq[[:space:]]+[*]|blr}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c39_03_dyn_loop_dispatch(op: &dyn StepOp, data: &[u64]) -> u64 {
    let mut acc = 1u64;
    for &x in data {
        acc = op.apply(acc, x);
    }
    acc
}

// CHECK-LABEL: <c39_04_dyn_slice_dispatch>:
// CHECK: {{leaq|adrp}}
// CHECK: {{cmpq|cmp}}
// CHECK: {{callq[[:space:]]+[*]|blr}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c39_04_dyn_slice_dispatch(ops: &[&dyn StepOp], data: &[u64]) -> u64 {
    let mut acc = 7u64;
    for (op, &x) in ops.iter().zip(data.iter()) {
        acc = op.apply(acc, x);
    }
    acc
}

fn fn_add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b.rotate_left(5))
}

fn fn_xor(a: u64, b: u64) -> u64 {
    a ^ b.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn fn_sub(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b ^ 0x1234)
}

// CHECK-LABEL: <c39_05_fnptr_loop_dispatch>:
// CHECK: {{leaq|adrp}}
// CHECK: {{cmpq|cmp}}
// CHECK: {{callq[[:space:]]+[*]|blr}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c39_05_fnptr_loop_dispatch(f: fn(u64, u64) -> u64, data: &[u64]) -> u64 {
    let mut acc = 3u64;
    for &x in data {
        acc = f(acc, x);
    }
    acc
}

fn ref_dfa_find(dfa: &DenseDfa, hay: &[u8]) -> (bool, Option<usize>) {
    let mut sid = dfa.start;
    let mut mat = None;
    for (at, &b) in hay.iter().enumerate() {
        sid = dfa.next_state(sid, b);
        if dfa.special.is_special(sid) {
            if dfa.special.is_match(sid) {
                mat = Some(at);
            } else if dfa.special.is_dead(sid) {
                return (mat.is_some(), mat);
            } else if dfa.special.is_quit(sid) {
                return (false, mat);
            }
        }
    }
    (mat.is_some(), mat)
}

fn main() {
    let mut classes = [0u8; 256];
    for b in 0..256usize {
        classes[b] = match b as u8 {
            b'a'..=b'z' => 1,
            b'0'..=b'9' => 2,
            b' ' => 3,
            b'!' => 4,
            b'?' => 5,
            _ => 0,
        };
    }
    let stride = 8usize;
    let mut table = vec![24u32; 6 * stride];
    table[3 * stride + 1] = 32;
    table[3 * stride + 4] = 0;
    table[3 * stride + 5] = 8;
    table[4 * stride + 1] = 32;
    table[4 * stride + 2] = 40;
    table[4 * stride + 3] = 24;
    table[4 * stride + 4] = 0;
    table[4 * stride + 5] = 8;
    table[5 * stride + 2] = 40;
    table[5 * stride + 1] = 16;
    table[5 * stride + 3] = 24;
    for c in 0..stride {
        table[2 * stride + c] = 24;
    }
    let dfa = DenseDfa {
        classes,
        table,
        special: Special {
            max: 16,
            quit_id: 8,
            min_match: 16,
            max_match: 16,
        },
        start: 24,
    };

    let samples: [&[u8]; 8] = [
        b"",
        b"a",
        b"a5",
        b"a5b",
        b"xx a5b yy",
        b"aa12bb ! a9z",
        b"aa12bb ? a9z",
        b"   abc123def   xyz9q   ",
    ];
    for sample in samples {
        let mut out = Some(999);
        let ok = dfa.c39_01_dfa_find_fwd_fast(black_box(sample), &mut out);
        let (exp_ok, exp_mat) = ref_dfa_find(&dfa, sample);
        assert_eq!(ok, exp_ok);
        if exp_ok || exp_mat.is_none() && !sample.contains(&b'?') {
            assert_eq!(out, exp_mat);
        }
    }

    let vm_inputs: [&[u8]; 5] = [&[], &[0], &[1, 128, 4, 255], b"hello world 12345", &[170, 85, 3, 0, 127, 129]];
    for inp in vm_inputs {
        let mut st = 0u32;
        let mut expected = 42u64;
        for &op in inp {
            match st {
                0 => {
                    expected = expected.wrapping_add(op as u64);
                    st = if op & 1 == 0 { 1 } else { 2 };
                }
                1 => {
                    expected ^= (op as u64) << 3;
                    st = if op < 128 { 2 } else { 0 };
                }
                _ => {
                    expected = expected.wrapping_mul(3).wrapping_add(op as u64);
                    st = if op & 3 == 0 { 0 } else { 1 };
                }
            }
        }
        assert_eq!(c39_02_state_machine_switch(black_box(inp), black_box(42)), expected);
    }

    let data: Vec<u64> = (1..=64u64).map(|i| i.wrapping_mul(0x1234_5678_9abc)).collect();
    let o1 = OpAdd(0xdead_beef);
    let o2 = OpMul(31);
    let o3 = OpSub(17);
    let expected_add = data.iter().fold(1u64, |a, &x| o1.apply(a, x));
    let expected_mul = data.iter().fold(1u64, |a, &x| o2.apply(a, x));
    let expected_sub = data.iter().fold(1u64, |a, &x| o3.apply(a, x));
    assert_eq!(c39_03_dyn_loop_dispatch(black_box(&o1), black_box(&data)), expected_add);
    assert_eq!(c39_03_dyn_loop_dispatch(black_box(&o2), black_box(&data)), expected_mul);
    assert_eq!(c39_03_dyn_loop_dispatch(black_box(&o3), black_box(&data)), expected_sub);

    let ops: Vec<&dyn StepOp> = (0..data.len())
        .map(|i| match i % 3 {
            0 => &o1 as &dyn StepOp,
            1 => &o2 as &dyn StepOp,
            _ => &o3 as &dyn StepOp,
        })
        .collect();
    let expected_slice = ops.iter().zip(data.iter()).fold(7u64, |a, (op, &x)| op.apply(a, x));
    assert_eq!(c39_04_dyn_slice_dispatch(black_box(&ops), black_box(&data)), expected_slice);

    let exp_f1 = data.iter().fold(3u64, |a, &x| fn_add(a, x));
    let exp_f2 = data.iter().fold(3u64, |a, &x| fn_xor(a, x));
    let exp_f3 = data.iter().fold(3u64, |a, &x| fn_sub(a, x));
    assert_eq!(c39_05_fnptr_loop_dispatch(black_box(fn_add), black_box(&data)), exp_f1);
    assert_eq!(c39_05_fnptr_loop_dispatch(black_box(fn_xor), black_box(&data)), exp_f2);
    assert_eq!(c39_05_fnptr_loop_dispatch(black_box(fn_sub), black_box(&data)), exp_f3);
}
