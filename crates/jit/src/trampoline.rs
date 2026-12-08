use nanorust_x86_64::inst::{AluOp, ShiftOp};
use nanorust_x86_64::{Cond, Encoder, Gpr, Inst, Mem, Scale, Width, Xmm};

pub const ENTRY_STUB_BYTES: usize = 16;
pub const LAZY_STUB_BYTES: usize = 16;
pub const PLT_STUB_BYTES: usize = 8;
pub const TIER_GATE_STUB_BYTES: usize = 32;

#[repr(C)]
pub struct CallFrame {
    pub target: usize,
    pub gprs: [u64; 6],
    pub xmms: [u128; 8],
    pub stack_ptr: *const u64,
    pub stack_words: usize,
    pub ret_gprs: [u64; 2],
    pub ret_xmms: [u128; 2],
}

const _: () = assert!(std::mem::offset_of!(CallFrame, target) == 0);
const _: () = assert!(std::mem::offset_of!(CallFrame, gprs) == 8);
const _: () = assert!(std::mem::offset_of!(CallFrame, xmms) == 64);
const _: () = assert!(std::mem::offset_of!(CallFrame, stack_ptr) == 192);
const _: () = assert!(std::mem::offset_of!(CallFrame, stack_words) == 200);
const _: () = assert!(std::mem::offset_of!(CallFrame, ret_gprs) == 208);
const _: () = assert!(std::mem::offset_of!(CallFrame, ret_xmms) == 224);

pub fn write_entry_stub(buf: &mut [u8], stub_addr: usize, heat_slot_addr: usize, fn_slot_addr: usize) {
    assert!(buf.len() >= ENTRY_STUB_BYTES);
    let heat_disp = i32::try_from(heat_slot_addr as i64 - (stub_addr as i64 + 8)).expect("heat slot in range");
    let fn_disp = i32::try_from(fn_slot_addr as i64 - (stub_addr as i64 + 14)).expect("fn slot in range");
    buf[0..4].copy_from_slice(&[0xf0, 0x48, 0xff, 0x05]);
    buf[4..8].copy_from_slice(&heat_disp.to_le_bytes());
    buf[8..10].copy_from_slice(&[0xff, 0x25]);
    buf[10..14].copy_from_slice(&fn_disp.to_le_bytes());
    buf[14..16].copy_from_slice(&[0xcc, 0xcc]);
}

pub fn write_lazy_stub(buf: &mut [u8], stub_addr: usize, func_id: u32, common_addr: usize) {
    assert!(buf.len() >= LAZY_STUB_BYTES);
    let disp = i32::try_from(common_addr as i64 - (stub_addr as i64 + 10)).expect("common trampoline in range");
    buf[0] = 0x68;
    buf[1..5].copy_from_slice(&func_id.to_le_bytes());
    buf[5] = 0xe9;
    buf[6..10].copy_from_slice(&disp.to_le_bytes());
    buf[10..16].fill(0xcc);
}

pub fn write_tier_gate_stub(
    buf: &mut [u8],
    stub_addr: usize,
    countdown_addr: usize,
    impl_slot_addr: usize,
    common_enqueue_addr: usize,
    func_id: u32,
) {
    assert!(buf.len() >= TIER_GATE_STUB_BYTES);
    let countdown_disp = i32::try_from(countdown_addr as i64 - (stub_addr as i64 + 8)).expect("countdown slot in range");
    let impl_disp = i32::try_from(impl_slot_addr as i64 - (stub_addr as i64 + 16)).expect("impl slot in range");
    let enqueue_disp = i32::try_from(common_enqueue_addr as i64 - (stub_addr as i64 + 26)).expect("enqueue trampoline in range");
    buf[0..4].copy_from_slice(&[0xf0, 0x48, 0xff, 0x0d]);
    buf[4..8].copy_from_slice(&countdown_disp.to_le_bytes());
    buf[8..10].copy_from_slice(&[0x74, 0x06]);
    buf[10..12].copy_from_slice(&[0xff, 0x25]);
    buf[12..16].copy_from_slice(&impl_disp.to_le_bytes());
    buf[16] = 0x68;
    buf[17..21].copy_from_slice(&func_id.to_le_bytes());
    buf[21] = 0xe9;
    buf[22..26].copy_from_slice(&enqueue_disp.to_le_bytes());
    buf[26..32].fill(0xcc);
}

pub fn write_plt_stub(buf: &mut [u8], plt_addr: usize, got_slot_addr: usize) {
    assert!(buf.len() >= PLT_STUB_BYTES);
    let disp = i32::try_from(got_slot_addr as i64 - (plt_addr as i64 + 6)).expect("got slot in range");
    buf[0..2].copy_from_slice(&[0xff, 0x25]);
    buf[2..6].copy_from_slice(&disp.to_le_bytes());
    buf[6..8].copy_from_slice(&[0xcc, 0xcc]);
}

struct LazyTemplate {
    bytes: Vec<u8>,
    engine_off: usize,
    resolve_off: usize,
}

fn find_u64_pattern(haystack: &[u8], needle: u64) -> usize {
    let bytes = needle.to_le_bytes();
    haystack
        .windows(8)
        .position(|window| window == bytes)
        .expect("trampoline sentinel present")
}

fn cached_lazy_template() -> &'static LazyTemplate {
    static TEMPLATE: std::sync::OnceLock<LazyTemplate> = std::sync::OnceLock::new();
    TEMPLATE.get_or_init(|| {
        const ENGINE_SENTINEL: usize = 0x1122_3344_5566_7788;
        const RESOLVE_SENTINEL: usize = 0x2233_4455_6677_8899;
        let bytes = build_common_lazy_trampoline(ENGINE_SENTINEL, RESOLVE_SENTINEL);
        let engine_off = find_u64_pattern(&bytes, ENGINE_SENTINEL as u64);
        let resolve_off = find_u64_pattern(&bytes, RESOLVE_SENTINEL as u64);
        LazyTemplate {
            bytes,
            engine_off,
            resolve_off,
        }
    })
}

pub fn common_lazy_trampoline_len() -> usize {
    cached_lazy_template().bytes.len()
}

pub fn write_common_lazy_trampoline(dst: &mut [u8], engine_ptr: usize, resolve_fn: usize) {
    let tpl = cached_lazy_template();
    dst[..tpl.bytes.len()].copy_from_slice(&tpl.bytes);
    dst[tpl.engine_off..tpl.engine_off + 8].copy_from_slice(&(engine_ptr as u64).to_le_bytes());
    dst[tpl.resolve_off..tpl.resolve_off + 8].copy_from_slice(&(resolve_fn as u64).to_le_bytes());
}

pub fn cached_invoke_trampoline() -> &'static [u8] {
    static INVOKE: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    INVOKE.get_or_init(build_invoke_trampoline).as_slice()
}

pub fn build_common_lazy_trampoline(engine_ptr: usize, resolve_fn: usize) -> Vec<u8> {
    let mut enc = Encoder::new();
    let saved = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9, Gpr::Rax, Gpr::R10];
    for reg in saved {
        enc.emit(&Inst::Push { src: reg });
    }
    enc.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rsi,
        src: Mem::base(Gpr::Rsp, (saved.len() * 8) as i32),
    });
    enc.emit(&Inst::AluRI {
        op: AluOp::Sub,
        width: Width::W64,
        dst: Gpr::Rsp,
        imm: 128,
    });
    for idx in 0..8u8 {
        enc.emit(&Inst::StoreVector {
            dst: Mem::base(Gpr::Rsp, i32::from(idx) * 16),
            src: Xmm::new(idx),
        });
    }
    enc.emit(&Inst::MovRI {
        width: Width::W64,
        dst: Gpr::Rdi,
        imm: engine_ptr as i64,
    });
    enc.emit(&Inst::MovRI {
        width: Width::W64,
        dst: Gpr::Rax,
        imm: resolve_fn as i64,
    });
    enc.emit(&Inst::CallR { target: Gpr::Rax });
    enc.emit(&Inst::MovRR {
        width: Width::W64,
        dst: Gpr::R11,
        src: Gpr::Rax,
    });
    for idx in (0..8u8).rev() {
        enc.emit(&Inst::LoadVector {
            dst: Xmm::new(idx),
            src: Mem::base(Gpr::Rsp, i32::from(idx) * 16),
        });
    }
    enc.emit(&Inst::AluRI {
        op: AluOp::Add,
        width: Width::W64,
        dst: Gpr::Rsp,
        imm: 128,
    });
    for reg in saved.into_iter().rev() {
        enc.emit(&Inst::Pop { dst: reg });
    }
    enc.emit(&Inst::AluRI {
        op: AluOp::Add,
        width: Width::W64,
        dst: Gpr::Rsp,
        imm: 8,
    });
    enc.emit(&Inst::JmpR { target: Gpr::R11 });
    enc.finish().expect("common lazy trampoline encodes");
    enc.bytes
}

pub fn build_invoke_trampoline() -> Vec<u8> {
    let mut enc = Encoder::new();
    let no_stack = enc.label();
    let copy_loop = enc.label();
    enc.emit(&Inst::Push { src: Gpr::Rbp });
    enc.emit(&Inst::MovRR {
        width: Width::W64,
        dst: Gpr::Rbp,
        src: Gpr::Rsp,
    });
    enc.emit(&Inst::Push { src: Gpr::Rbx });
    enc.emit(&Inst::Push { src: Gpr::R12 });
    enc.emit(&Inst::MovRR {
        width: Width::W64,
        dst: Gpr::Rbx,
        src: Gpr::Rdi,
    });
    enc.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rcx,
        src: Mem::base(Gpr::Rbx, std::mem::offset_of!(CallFrame, stack_words) as i32),
    });
    enc.emit(&Inst::TestRR {
        width: Width::W64,
        dst: Gpr::Rcx,
        src: Gpr::Rcx,
    });
    enc.emit(&Inst::Jcc {
        cond: Cond::E,
        target: no_stack,
    });
    enc.emit(&Inst::MovRR {
        width: Width::W64,
        dst: Gpr::Rax,
        src: Gpr::Rcx,
    });
    enc.emit(&Inst::ShiftRI {
        op: ShiftOp::Shl,
        width: Width::W64,
        dst: Gpr::Rax,
        amount: 3,
    });
    enc.emit(&Inst::AluRR {
        op: AluOp::Sub,
        width: Width::W64,
        dst: Gpr::Rsp,
        src: Gpr::Rax,
    });
    enc.emit(&Inst::MovRR {
        width: Width::W64,
        dst: Gpr::R12,
        src: Gpr::Rcx,
    });
    enc.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rdx,
        src: Mem::base(Gpr::Rbx, std::mem::offset_of!(CallFrame, stack_ptr) as i32),
    });
    enc.emit(&Inst::AluRR {
        op: AluOp::Xor,
        width: Width::W32,
        dst: Gpr::Rax,
        src: Gpr::Rax,
    });
    enc.bind(copy_loop);
    enc.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::R10,
        src: Mem::indexed(Gpr::Rdx, Gpr::Rax, Scale::S8, 0),
    });
    enc.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::indexed(Gpr::Rsp, Gpr::Rax, Scale::S8, 0),
        src: Gpr::R10,
    });
    enc.emit(&Inst::AluRI {
        op: AluOp::Add,
        width: Width::W64,
        dst: Gpr::Rax,
        imm: 1,
    });
    enc.emit(&Inst::AluRR {
        op: AluOp::Cmp,
        width: Width::W64,
        dst: Gpr::Rax,
        src: Gpr::R12,
    });
    enc.emit(&Inst::Jcc {
        cond: Cond::B,
        target: copy_loop,
    });
    enc.bind(no_stack);
    let xmms_off = std::mem::offset_of!(CallFrame, xmms) as i32;
    for idx in 0..8u8 {
        enc.emit(&Inst::LoadVector {
            dst: Xmm::new(idx),
            src: Mem::base(Gpr::Rbx, xmms_off + i32::from(idx) * 16),
        });
    }
    let gprs_off = std::mem::offset_of!(CallFrame, gprs) as i32;
    let arg_regs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
    for (idx, reg) in arg_regs.into_iter().enumerate() {
        enc.emit(&Inst::Load {
            width: Width::W64,
            dst: reg,
            src: Mem::base(Gpr::Rbx, gprs_off + (idx as i32) * 8),
        });
    }
    enc.emit(&Inst::AluRR {
        op: AluOp::Xor,
        width: Width::W32,
        dst: Gpr::Rax,
        src: Gpr::Rax,
    });
    enc.emit(&Inst::CallM {
        target: Mem::base(Gpr::Rbx, std::mem::offset_of!(CallFrame, target) as i32),
    });
    let ret_gprs_off = std::mem::offset_of!(CallFrame, ret_gprs) as i32;
    enc.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::base(Gpr::Rbx, ret_gprs_off),
        src: Gpr::Rax,
    });
    enc.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::base(Gpr::Rbx, ret_gprs_off + 8),
        src: Gpr::Rdx,
    });
    let ret_xmms_off = std::mem::offset_of!(CallFrame, ret_xmms) as i32;
    enc.emit(&Inst::StoreVector {
        dst: Mem::base(Gpr::Rbx, ret_xmms_off),
        src: Xmm::new(0),
    });
    enc.emit(&Inst::StoreVector {
        dst: Mem::base(Gpr::Rbx, ret_xmms_off + 16),
        src: Xmm::new(1),
    });
    enc.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::Rsp,
        src: Mem::base(Gpr::Rbp, -16),
    });
    enc.emit(&Inst::Pop { dst: Gpr::R12 });
    enc.emit(&Inst::Pop { dst: Gpr::Rbx });
    enc.emit(&Inst::Pop { dst: Gpr::Rbp });
    enc.emit(&Inst::Ret);
    enc.finish().expect("invoke trampoline encodes");
    enc.bytes
}
