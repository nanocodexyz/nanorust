// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=0 -C debug-assertions=on %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn -C %t.o | %FileCheck %s

pub struct State {
    pub pos: usize,
    pub queue: Vec<u64>,
    pub calls: usize,
}

impl State {
    #[inline(never)]
    fn inc(mut self: Box<Self>) -> Result<Box<Self>, Box<Self>> {
        self.calls += 1;
        Ok(self)
    }

    #[inline(never)]
    fn checkpoint(self: Box<Self>) -> Box<Self> {
        self
    }

    #[inline(never)]
    fn restore(self: Box<Self>) -> Box<Self> {
        self
    }
}

// CHECK-LABEL: <sequence_non_rpo>:
// CHECK: callq *%r11
// CHECK: sete %al
// CHECK-NEXT: movq %rax, [[ERR_SETE:-0x[0-9a-f]+]](%rbp)
// CHECK: R_X86_64_PLT32 {{.*}}Vec<u64>>::len
// CHECK-NOT: movq %rax, [[ERR_SETE]](%rbp)
// CHECK-NEXT: movq %rax, [[IDX:-0x[0-9a-f]+]](%rbp)
// CHECK: movq [[IDX]](%rbp), %rsi
// CHECK-NEXT: callq
// CHECK-NEXT: R_X86_64_PLT32 {{.*}}Vec<u64>>::truncate
#[unsafe(no_mangle)]
pub fn sequence_non_rpo(
    mut state: Box<State>,
    f: fn(Box<State>) -> Result<Box<State>, Box<State>>,
) -> Result<Box<State>, Box<State>> {
    state = state.inc()?;
    let token_index = state.queue.len();
    let initial_pos = state.pos;
    match f(state.checkpoint()) {
        Ok(s) => Ok(s),
        Err(mut s) => {
            s.pos = initial_pos;
            s.queue.truncate(token_index);
            Err(s.restore())
        }
    }
}
