use crate::inst::{
    AluOp, BitCountOp, BitImmOp, DoubleShiftOp, ExtendFrom, Inst, Label, LogicOp, Mem, ShiftOp, SseOp, Symbol, SymbolAccess, UnaryOp,
};
use crate::regs::{Cond, Gpr, Precision, Width};

pub const LABEL_UNBOUND: u32 = u32::MAX;
pub const CODE_BYTES_MAX: u32 = 1 << 30;
pub const JMP_LONG_BYTES: u32 = 5;
pub const JCC_LONG_BYTES: u32 = 6;
pub const BRANCH_SHORT_BYTES: u32 = 2;
pub const NOP_BYTES_MAX: u32 = 10;
const FILL_TRAP: u8 = 0xcc;
const FILL_NOP: u8 = 0x90;
const NOPS: [&[u8]; NOP_BYTES_MAX as usize + 1] = [
    &[],
    &[0x90],
    &[0x66, 0x90],
    &[0x0f, 0x1f, 0x00],
    &[0x0f, 0x1f, 0x40, 0x00],
    &[0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
    &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RelocKind {
    Pc32,
    Plt32,
    GotPcRel,
    GotPcRelX,
    RexGotPcRelX,
    TlsGd,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Reloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub symbol: Symbol,
    pub addend: i64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EncodeError {
    CodeTooLarge { bytes: u64, bytes_max: u32 },
}

#[derive(Clone, Copy, Debug)]
struct Fixup {
    at: u32,
    end: u32,
    label: Label,
    addend: i32,
}

#[derive(Clone, Copy, Debug)]
struct Branch {
    start: u32,
    cond: Option<Cond>,
    label: Label,
    short: bool,
    elided: bool,
}

#[derive(Clone, Copy, Debug)]
struct AlignPoint {
    at: u32,
    align_bytes: u32,
    max_pad: u32,
    fill: u8,
    pad_bytes: u32,
}

impl Branch {
    fn long_bytes(&self) -> u32 {
        match self.cond {
            None => JMP_LONG_BYTES,
            Some(_) => JCC_LONG_BYTES,
        }
    }

    fn shrink_bytes(&self) -> u32 {
        if self.elided {
            self.long_bytes()
        } else if self.short {
            self.long_bytes() - BRANCH_SHORT_BYTES
        } else {
            0
        }
    }
}

#[derive(Default)]
pub struct Encoder {
    pub bytes: Vec<u8>,
    pub relocs: Vec<Reloc>,
    labels: Vec<u32>,
    label_branch_idx: Vec<u32>,
    label_align_idx: Vec<u32>,
    fixups: Vec<Fixup>,
    branches: Vec<Branch>,
    removed_before: Vec<u32>,
    aligns: Vec<AlignPoint>,
    added_through: Vec<u32>,
    finished: bool,
    pub fast: bool,
    canary_rex_base: bool,
    scratch: Vec<u8>,
}

fn fits_i8(value: i64) -> bool {
    (i8::MIN as i64..=i8::MAX as i64).contains(&value)
}

fn fits_i32(value: i64) -> bool {
    (i32::MIN as i64..=i32::MAX as i64).contains(&value)
}

fn alu_code(op: AluOp) -> u8 {
    op as u8
}

fn shift_code(op: ShiftOp) -> u8 {
    match op {
        ShiftOp::Rol => 0,
        ShiftOp::Ror => 1,
        ShiftOp::Shl => 4,
        ShiftOp::Shr => 5,
        ShiftOp::Sar => 7,
    }
}

fn unary_code(op: UnaryOp) -> u8 {
    match op {
        UnaryOp::Not => 2,
        UnaryOp::Neg => 3,
        UnaryOp::Mul => 4,
        UnaryOp::Imul => 5,
        UnaryOp::Div => 6,
        UnaryOp::Idiv => 7,
    }
}

fn sse_code(op: SseOp) -> u8 {
    match op {
        SseOp::Add => 0x58,
        SseOp::Sub => 0x5c,
        SseOp::Mul => 0x59,
        SseOp::Div => 0x5e,
        SseOp::Min => 0x5d,
        SseOp::Max => 0x5f,
        SseOp::Sqrt => 0x51,
    }
}

fn scalar_prefix(precision: Precision) -> u8 {
    match precision {
        Precision::F32 => 0xf3,
        Precision::F64 => 0xf2,
    }
}

fn packed_prefix(precision: Precision) -> &'static [u8] {
    match precision {
        Precision::F32 => &[],
        Precision::F64 => &[0x66],
    }
}

fn width_prefix(width: Width) -> &'static [u8] {
    match width {
        Width::W16 => &[0x66],
        _ => &[],
    }
}

fn byte_opcode(width: Width, opcode: u8) -> u8 {
    match width {
        Width::W8 => opcode - 1,
        _ => opcode,
    }
}

fn assert_imm_fits(width: Width, imm: i64) {
    match width {
        Width::W8 => assert!((-128..=255).contains(&imm), "imm8 out of range"),
        Width::W16 => assert!((-32768..=65535).contains(&imm), "imm16 out of range"),
        Width::W32 => assert!(fits_i32(imm) || (0..=u32::MAX as i64).contains(&imm)),
        Width::W64 => assert!(fits_i32(imm), "imm32 out of range for a 64-bit operation"),
    }
}

impl Encoder {
    pub fn new() -> Encoder {
        Encoder {
            canary_rex_base: nanorust_sim_core::armed(nanorust_sim_core::Canary::X86EncodeRexBase),
            ..Encoder::default()
        }
    }

    pub fn reserve_bytes(&mut self, additional: usize) {
        if self.bytes.capacity() < additional {
            self.bytes.reserve(additional - self.bytes.len());
        }
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
        self.relocs.clear();
        self.labels.clear();
        self.label_branch_idx.clear();
        self.label_align_idx.clear();
        self.fixups.clear();
        self.branches.clear();
        self.removed_before.clear();
        self.aligns.clear();
        self.added_through.clear();
        self.finished = false;
        self.fast = false;
        self.canary_rex_base = nanorust_sim_core::armed(nanorust_sim_core::Canary::X86EncodeRexBase);
    }

    pub fn offset(&self) -> u32 {
        self.bytes.len() as u32
    }

    pub fn label(&mut self) -> Label {
        self.labels.push(LABEL_UNBOUND);
        self.label_branch_idx.push(0);
        self.label_align_idx.push(0);
        Label(self.labels.len() as u32 - 1)
    }

    pub fn labels_reserve(&mut self, count: u32) {
        let new_len = self.labels.len() + count as usize;
        self.labels.resize(new_len, LABEL_UNBOUND);
        self.label_branch_idx.resize(new_len, 0);
        self.label_align_idx.resize(new_len, 0);
    }

    pub fn pad_to(&mut self, align_bytes: u32) {
        self.align_point(align_bytes, u32::MAX, FILL_TRAP);
    }

    pub fn align_code(&mut self, align_bytes: u32) {
        self.align_point(align_bytes, u32::MAX, FILL_NOP);
    }

    pub fn align_code_max(&mut self, align_bytes: u32, max_pad: u32) {
        self.align_point(align_bytes, max_pad, FILL_NOP);
    }

    fn align_point(&mut self, align_bytes: u32, max_pad: u32, fill: u8) {
        assert!(!self.finished);
        assert!(align_bytes.is_power_of_two());
        if align_bytes <= 1 {
            return;
        }
        let at = self.offset();
        if self.fast {
            let rem = at & (align_bytes - 1);
            let pad = if rem == 0 { 0 } else { align_bytes - rem };
            if pad > 0 && pad <= max_pad {
                put_fill(&mut self.bytes, fill, pad);
            }
            return;
        }
        if let Some(last) = self.aligns.last_mut()
            && last.at == at
        {
            last.align_bytes = last.align_bytes.max(align_bytes);
            last.max_pad = last.max_pad.max(max_pad);
            return;
        }
        self.aligns.push(AlignPoint {
            at,
            align_bytes,
            max_pad,
            fill,
            pad_bytes: 0,
        });
    }

    pub fn put_data(&mut self, bytes: &[u8]) {
        assert!(!self.finished);
        self.put_slice(bytes);
    }

    pub fn put_label_delta(&mut self, target: Label, base: u32) {
        assert!(!self.finished);
        let at = self.offset();
        self.put_slice(&[0; 4]);
        self.fixups.push(Fixup {
            at,
            end: base,
            label: target,
            addend: 0,
        });
    }

    pub fn bind(&mut self, label: Label) {
        assert!(!self.finished);
        let idx = label.0 as usize;
        assert!(self.labels[idx] == LABEL_UNBOUND, "label bound twice");
        self.labels[idx] = self.bytes.len() as u32;
        self.label_branch_idx[idx] = self.branches.len() as u32;
        self.label_align_idx[idx] = self.aligns.len() as u32;
    }

    pub fn label_offset(&self, label: Label) -> u32 {
        assert!(self.finished);
        let offset = self.labels[label.0 as usize];
        assert!(offset != LABEL_UNBOUND);
        offset
    }

    pub fn final_offset(&self, offset: u32) -> u32 {
        assert!(self.finished);
        if self.fast {
            return offset;
        }
        self.moved(offset)
    }

    fn removed_until(&self, offset: u32) -> u32 {
        if self.branches.is_empty() {
            return 0;
        }
        let count = self.branches.partition_point(|branch| branch.start < offset);
        self.removed_before[count]
    }

    fn added_through(&self, offset: u32) -> u32 {
        if self.aligns.is_empty() {
            return 0;
        }
        let count = self.aligns.partition_point(|align| align.at <= offset);
        self.added_through[count]
    }

    fn moved(&self, offset: u32) -> u32 {
        offset - self.removed_until(offset) + self.added_through(offset)
    }

    fn put(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    fn put_slice(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    fn put_imm(&mut self, width: Width, imm: i64) {
        match width {
            Width::W8 => self.put(imm as u8),
            Width::W16 => self.put_slice(&(imm as u16).to_le_bytes()),
            Width::W32 | Width::W64 => self.put_slice(&(imm as u32).to_le_bytes()),
        }
    }

    #[inline]
    fn rex_byte(&self, w: bool, reg: u8, index: u8, base: u8, force: bool) -> u8 {
        let base = if base >= 8 && self.canary_rex_base { base & 7 } else { base };
        let rex = 0x40 | (u8::from(w) << 3) | ((reg >> 3) << 2) | ((index >> 3) << 1) | (base >> 3);
        if rex != 0x40 || force { rex } else { 0 }
    }

    #[inline]
    fn rex(&mut self, w: bool, reg: u8, index: u8, base: u8, force: bool) {
        let r = self.rex_byte(w, reg, index, base, force);
        if r != 0 {
            self.put(r);
        }
    }

    #[inline]
    fn modrm(&mut self, mode: u8, reg: u8, rm: u8) {
        self.put((mode << 6) | ((reg & 7) << 3) | (rm & 7));
    }

    #[inline]
    fn op_rr(&mut self, prefixes: &[u8], w: bool, opcode: &[u8], reg: u8, rm: u8, force: bool) {
        let mut buf = [0u8; 8];
        let mut len = 0usize;
        for &b in prefixes {
            buf[len] = b;
            len += 1;
        }
        let r = self.rex_byte(w, reg, 0, rm, force);
        if r != 0 {
            buf[len] = r;
            len += 1;
        }
        for &b in opcode {
            buf[len] = b;
            len += 1;
        }
        buf[len] = (3 << 6) | ((reg & 7) << 3) | (rm & 7);
        len += 1;
        self.bytes.extend_from_slice(&buf[..len]);
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn op_rm(&mut self, prefixes: &[u8], w: bool, opcode: &[u8], reg: u8, mem: &Mem, force: bool, trailing: u32) {
        if let Mem::Base { base, index, disp } = *mem {
            let mut buf = [0u8; 16];
            let mut len = 0usize;
            for &b in prefixes {
                buf[len] = b;
                len += 1;
            }
            let idx_num = index.map_or(0, |(i, _)| i.number());
            let r = self.rex_byte(w, reg, idx_num, base.number(), force);
            if r != 0 {
                buf[len] = r;
                len += 1;
            }
            for &b in opcode {
                buf[len] = b;
                len += 1;
            }
            let mode = if disp == 0 && base.low() != 5 {
                0
            } else if fits_i8(disp as i64) {
                1
            } else {
                2
            };
            match index {
                Some((idx, scale)) => {
                    assert!(idx != Gpr::Rsp, "rsp cannot be an index register");
                    buf[len] = (mode << 6) | ((reg & 7) << 3) | 4;
                    buf[len + 1] = (scale.bits() << 6) | (idx.low() << 3) | base.low();
                    len += 2;
                }
                None if base.low() == 4 => {
                    buf[len] = (mode << 6) | ((reg & 7) << 3) | 4;
                    buf[len + 1] = 0x24;
                    len += 2;
                }
                None => {
                    buf[len] = (mode << 6) | ((reg & 7) << 3) | base.low();
                    len += 1;
                }
            }
            match mode {
                0 => {}
                1 => {
                    buf[len] = disp as u8;
                    len += 1;
                }
                _ => {
                    buf[len..len + 4].copy_from_slice(&disp.to_le_bytes());
                    len += 4;
                }
            }
            self.bytes.extend_from_slice(&buf[..len]);
            return;
        }
        self.put_slice(prefixes);
        self.rex(w, reg, 0, 0, force);
        self.put_slice(opcode);
        self.mem_operand(reg, mem, trailing);
    }

    fn mem_operand(&mut self, reg: u8, mem: &Mem, trailing: u32) {
        match *mem {
            Mem::Base { base, index, disp } => {
                let mode = if disp == 0 && base.low() != 5 {
                    0
                } else if fits_i8(disp as i64) {
                    1
                } else {
                    2
                };
                match index {
                    Some((index, scale)) => {
                        assert!(index != Gpr::Rsp, "rsp cannot be an index register");
                        self.modrm(mode, reg, 4);
                        self.put((scale.bits() << 6) | (index.low() << 3) | base.low());
                    }
                    None if base.low() == 4 => {
                        self.modrm(mode, reg, 4);
                        self.put(0x24);
                    }
                    None => self.modrm(mode, reg, base.low()),
                }
                match mode {
                    0 => {}
                    1 => self.put(disp as u8),
                    _ => self.put_slice(&disp.to_le_bytes()),
                }
            }
            Mem::Symbol { symbol, addend, access } => {
                self.modrm(0, reg, 5);
                let offset = self.offset();
                self.put_slice(&[0; 4]);
                let kind = match access {
                    SymbolAccess::Direct => RelocKind::Pc32,
                    SymbolAccess::Got => RelocKind::GotPcRel,
                };
                self.relocs.push(Reloc {
                    offset,
                    kind,
                    symbol,
                    addend: addend as i64 - 4 - trailing as i64,
                });
            }
            Mem::Label { label, addend } => {
                self.modrm(0, reg, 5);
                let at = self.offset();
                self.put_slice(&[0; 4]);
                self.fixups.push(Fixup {
                    at,
                    end: at + 4 + trailing,
                    label,
                    addend,
                });
            }
        }
    }

    fn relax_got(&mut self, before: usize, kind: RelocKind) {
        if self.relocs.len() == before + 1 && self.relocs[before].kind == RelocKind::GotPcRel {
            self.relocs[before].kind = kind;
        }
    }

    pub fn emit(&mut self, inst: &Inst) {
        assert!(!self.finished);
        match *inst {
            Inst::AluRR { op, width, dst, src } => {
                let opcode = byte_opcode(width, alu_code(op) * 8 + 1);
                let force = width == Width::W8 && (dst.needs_rex_as_byte() || src.needs_rex_as_byte());
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[opcode],
                    src.number(),
                    dst.number(),
                    force,
                );
            }
            Inst::AluRI { op, width, dst, imm } => self.alu_ri(op, width, dst, imm),
            Inst::AluRM { op, width, dst, src } => {
                let opcode = byte_opcode(width, alu_code(op) * 8 + 3);
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], dst.number(), &src, force, 0);
            }
            Inst::AluMR { op, width, dst, src } => self.alu_mr(&[], op, width, &dst, src),
            Inst::LockAluMR { op, width, dst, src } => {
                assert!(op != AluOp::Cmp, "lock cmp is invalid");
                self.alu_mr(&[0xf0], op, width, &dst, src);
            }
            Inst::AluMI { op, width, dst, imm } => self.alu_mi(op, width, &dst, imm),
            Inst::TestRR { width, dst, src } => {
                let force = width == Width::W8 && (dst.needs_rex_as_byte() || src.needs_rex_as_byte());
                let opcode = byte_opcode(width, 0x85);
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[opcode],
                    src.number(),
                    dst.number(),
                    force,
                );
            }
            Inst::TestRI { width, dst, imm } => self.test_ri(width, dst, imm),
            Inst::TestMI { width, dst, imm } => self.test_mi(width, &dst, imm),
            Inst::TestMR { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0x85);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], src.number(), &dst, force, 0);
            }
            Inst::BtRI { width, dst, bit } => self.bt_ri(width, dst, bit),
            Inst::BtRR { width, dst, bit } => {
                assert!(width != Width::W8, "bt has no byte form");
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, 0xa3],
                    bit.number(),
                    dst.number(),
                    false,
                );
            }
            Inst::BitRI { op, width, dst, bit } => self.bit_ri(op, width, dst, bit),
            Inst::MovRR { width, dst, src } => {
                let force = width == Width::W8 && (dst.needs_rex_as_byte() || src.needs_rex_as_byte());
                let opcode = byte_opcode(width, 0x89);
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[opcode],
                    src.number(),
                    dst.number(),
                    force,
                );
            }
            Inst::MovRI { width, dst, imm } => self.mov_ri(width, dst, imm),
            Inst::Load { width, dst, src } => {
                let before = self.relocs.len();
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0x8b);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], dst.number(), &src, force, 0);
                match width {
                    Width::W64 => self.relax_got(before, RelocKind::RexGotPcRelX),
                    Width::W32 if dst.high() == 0 => self.relax_got(before, RelocKind::GotPcRelX),
                    _ => {}
                }
            }
            Inst::Store { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0x89);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], src.number(), &dst, force, 0);
            }
            Inst::StoreI { width, dst, imm } => {
                assert_imm_fits(width, imm as i64);
                let opcode = byte_opcode(width, 0xc7);
                let trailing = width.bytes().min(4);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], 0, &dst, false, trailing);
                self.put_imm(width, imm as i64);
            }
            Inst::MovzxRR { from, to, dst, src } => {
                let opcode = extend_opcode(from, to, false);
                let force = from == ExtendFrom::W8 && src.needs_rex_as_byte();
                self.op_rr(width_prefix(to), to == Width::W64, opcode, dst.number(), src.number(), force);
            }
            Inst::MovzxRM { from, to, dst, src } => {
                let opcode = extend_opcode(from, to, false);
                self.op_rm(width_prefix(to), to == Width::W64, opcode, dst.number(), &src, false, 0);
            }
            Inst::MovsxRR { from, to, dst, src } => {
                let opcode = extend_opcode(from, to, true);
                let force = from == ExtendFrom::W8 && src.needs_rex_as_byte();
                self.op_rr(width_prefix(to), to == Width::W64, opcode, dst.number(), src.number(), force);
            }
            Inst::MovsxRM { from, to, dst, src } => {
                let opcode = extend_opcode(from, to, true);
                self.op_rm(width_prefix(to), to == Width::W64, opcode, dst.number(), &src, false, 0);
            }
            Inst::Lea { width, dst, src } => {
                assert!(width != Width::W8, "lea has no byte form");
                self.op_rm(width_prefix(width), width == Width::W64, &[0x8d], dst.number(), &src, false, 0);
            }
            _ => self.emit_rest(inst),
        }
    }

    fn emit_rest(&mut self, inst: &Inst) {
        match *inst {
            Inst::ShiftRI { op, width, dst, amount } => {
                assert!((amount as u32) < width.bits(), "shift amount exceeds the width");
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                if amount == 1 {
                    let opcode = byte_opcode(width, 0xd1);
                    self.op_rr(
                        width_prefix(width),
                        width == Width::W64,
                        &[opcode],
                        shift_code(op),
                        dst.number(),
                        force,
                    );
                } else {
                    let opcode = byte_opcode(width, 0xc1);
                    self.op_rr(
                        width_prefix(width),
                        width == Width::W64,
                        &[opcode],
                        shift_code(op),
                        dst.number(),
                        force,
                    );
                    self.put(amount);
                }
            }
            Inst::ShiftRCl { op, width, dst } => {
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0xd3);
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[opcode],
                    shift_code(op),
                    dst.number(),
                    force,
                );
            }
            Inst::DoubleShiftRI {
                op,
                width,
                dst,
                src,
                amount,
            } => {
                assert!(width != Width::W8, "double shifts have no byte form");
                assert!((amount as u32) < width.bits());
                let opcode = match op {
                    DoubleShiftOp::Shld => 0xa4,
                    DoubleShiftOp::Shrd => 0xac,
                };
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, opcode],
                    src.number(),
                    dst.number(),
                    false,
                );
                self.put(amount);
            }
            Inst::DoubleShiftRCl { op, width, dst, src } => {
                assert!(width != Width::W8, "double shifts have no byte form");
                let opcode = match op {
                    DoubleShiftOp::Shld => 0xa5,
                    DoubleShiftOp::Shrd => 0xad,
                };
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, opcode],
                    src.number(),
                    dst.number(),
                    false,
                );
            }
            Inst::Unary { op, width, dst } => {
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0xf7);
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[opcode],
                    unary_code(op),
                    dst.number(),
                    force,
                );
            }
            Inst::Inc { width, dst } => {
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0xff);
                self.op_rr(width_prefix(width), width == Width::W64, &[opcode], 0, dst.number(), force);
            }
            Inst::Dec { width, dst } => {
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0xff);
                self.op_rr(width_prefix(width), width == Width::W64, &[opcode], 1, dst.number(), force);
            }
            Inst::IncM { width, dst } => {
                let opcode = byte_opcode(width, 0xff);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], 0, &dst, false, 0);
            }
            Inst::DecM { width, dst } => {
                let opcode = byte_opcode(width, 0xff);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], 1, &dst, false, 0);
            }
            Inst::ImulRR { width, dst, src } => {
                assert!(width != Width::W8, "two-operand imul has no byte form");
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, 0xaf],
                    dst.number(),
                    src.number(),
                    false,
                );
            }
            Inst::ImulRM { width, dst, src } => {
                assert!(width != Width::W8, "two-operand imul has no byte form");
                self.op_rm(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, 0xaf],
                    dst.number(),
                    &src,
                    false,
                    0,
                );
            }
            Inst::ImulRRI { width, dst, src, imm } => {
                assert!(width != Width::W8, "three-operand imul has no byte form");
                assert_imm_fits(width, imm as i64);
                if fits_i8(imm as i64) {
                    self.op_rr(width_prefix(width), width == Width::W64, &[0x6b], dst.number(), src.number(), false);
                    self.put(imm as u8);
                } else {
                    self.op_rr(width_prefix(width), width == Width::W64, &[0x69], dst.number(), src.number(), false);
                    self.put_imm(width, imm as i64);
                }
            }
            Inst::ImulRMI { width, dst, src, imm } => {
                assert!(width != Width::W8, "three-operand imul has no byte form");
                assert_imm_fits(width, imm as i64);
                if fits_i8(imm as i64) {
                    self.op_rm(width_prefix(width), width == Width::W64, &[0x6b], dst.number(), &src, false, 1);
                    self.put(imm as u8);
                } else {
                    let trailing = width.bytes().min(4);
                    self.op_rm(
                        width_prefix(width),
                        width == Width::W64,
                        &[0x69],
                        dst.number(),
                        &src,
                        false,
                        trailing,
                    );
                    self.put_imm(width, imm as i64);
                }
            }
            Inst::SignExtendAccumulator { width } => match width {
                Width::W8 => self.put_slice(&[0x66, 0x98]),
                Width::W16 => self.put_slice(&[0x66, 0x99]),
                Width::W32 => self.put(0x99),
                Width::W64 => self.put_slice(&[0x48, 0x99]),
            },
            Inst::Setcc { cond, dst } => {
                self.op_rr(&[], false, &[0x0f, 0x90 + cond.code()], 0, dst.number(), dst.needs_rex_as_byte());
            }
            Inst::CmovRR { cond, width, dst, src } => {
                assert!(width != Width::W8, "cmov has no byte form");
                self.op_rr(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, 0x40 + cond.code()],
                    dst.number(),
                    src.number(),
                    false,
                );
            }
            Inst::CmovRM { cond, width, dst, src } => {
                assert!(width != Width::W8, "cmov has no byte form");
                self.op_rm(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, 0x40 + cond.code()],
                    dst.number(),
                    &src,
                    false,
                    0,
                );
            }
            Inst::BitCount { op, width, dst, src } => {
                assert!(width != Width::W8, "bit counts have no byte form");
                let (rep, opcode): (&[u8], u8) = match op {
                    BitCountOp::Bsf => (&[], 0xbc),
                    BitCountOp::Bsr => (&[], 0xbd),
                    BitCountOp::Tzcnt => (&[0xf3], 0xbc),
                    BitCountOp::Lzcnt => (&[0xf3], 0xbd),
                    BitCountOp::Popcnt => (&[0xf3], 0xb8),
                };
                self.put_slice(width_prefix(width));
                self.op_rr(rep, width == Width::W64, &[0x0f, opcode], dst.number(), src.number(), false);
            }
            Inst::Bswap { width, dst } => {
                assert!(width == Width::W32 || width == Width::W64, "bswap is 32 or 64 bits");
                self.rex(width == Width::W64, 0, 0, dst.number(), false);
                self.put_slice(&[0x0f, 0xc8 + dst.low()]);
            }
            Inst::Push { src } => {
                self.rex(false, 0, 0, src.number(), false);
                self.put(0x50 + src.low());
            }
            Inst::Pop { dst } => {
                self.rex(false, 0, 0, dst.number(), false);
                self.put(0x58 + dst.low());
            }
            Inst::PushM { src } => self.op_rm(&[], false, &[0xff], 6, &src, false, 0),
            Inst::PopM { dst } => self.op_rm(&[], false, &[0x8f], 0, &dst, false, 0),
            Inst::XchgRR { width, dst, src } => {
                if dst == src {
                    return;
                }
                if (width == Width::W64 || width == Width::W32) && (dst == Gpr::Rax || src == Gpr::Rax) {
                    let other = if dst == Gpr::Rax { src } else { dst };
                    self.rex(width == Width::W64, 0, 0, other.number(), false);
                    self.put(0x90 + other.low());
                } else {
                    let force = width == Width::W8 && (dst.needs_rex_as_byte() || src.needs_rex_as_byte());
                    let opcode = byte_opcode(width, 0x87);
                    self.op_rr(
                        width_prefix(width),
                        width == Width::W64,
                        &[opcode],
                        src.number(),
                        dst.number(),
                        force,
                    );
                }
            }
            Inst::XchgMR { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                let opcode = byte_opcode(width, 0x87);
                self.op_rm(width_prefix(width), width == Width::W64, &[opcode], src.number(), &dst, force, 0);
            }
            Inst::LockXadd { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                self.put(0xf0);
                let opcode = byte_opcode(width, 0xc1);
                self.op_rm(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, opcode],
                    src.number(),
                    &dst,
                    force,
                    0,
                );
            }
            Inst::LockCmpxchg { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                self.put(0xf0);
                let opcode = byte_opcode(width, 0xb1);
                self.op_rm(
                    width_prefix(width),
                    width == Width::W64,
                    &[0x0f, opcode],
                    src.number(),
                    &dst,
                    force,
                    0,
                );
            }
            Inst::Mfence => self.put_slice(&[0x0f, 0xae, 0xf0]),
            _ => self.emit_control(inst),
        }
    }

    fn emit_control(&mut self, inst: &Inst) {
        match *inst {
            Inst::Jmp { target } => {
                self.branches.push(Branch {
                    start: self.offset(),
                    cond: None,
                    label: target,
                    short: false,
                    elided: false,
                });
                self.put_slice(&[0xe9, 0, 0, 0, 0]);
            }
            Inst::Jcc { cond, target } => {
                self.branches.push(Branch {
                    start: self.offset(),
                    cond: Some(cond),
                    label: target,
                    short: false,
                    elided: false,
                });
                self.put_slice(&[0x0f, 0x80 + cond.code(), 0, 0, 0, 0]);
            }
            Inst::JmpR { target } => self.op_rr(&[], false, &[0xff], 4, target.number(), false),
            Inst::JmpM { target } => {
                let before = self.relocs.len();
                self.op_rm(&[], false, &[0xff], 4, &target, false, 0);
                self.relax_got(before, RelocKind::GotPcRelX);
            }
            Inst::JmpSym { target } => {
                self.put(0xe9);
                let offset = self.offset();
                self.put_slice(&[0; 4]);
                self.relocs.push(Reloc {
                    offset,
                    kind: RelocKind::Plt32,
                    symbol: target,
                    addend: -4,
                });
            }
            Inst::Call { target } => {
                self.put(0xe8);
                let offset = self.offset();
                self.put_slice(&[0; 4]);
                self.relocs.push(Reloc {
                    offset,
                    kind: RelocKind::Plt32,
                    symbol: target,
                    addend: -4,
                });
            }
            Inst::CallR { target } => self.op_rr(&[], false, &[0xff], 2, target.number(), false),
            Inst::CallM { target } => {
                let before = self.relocs.len();
                self.op_rm(&[], false, &[0xff], 2, &target, false, 0);
                self.relax_got(before, RelocKind::GotPcRelX);
            }
            Inst::Ret => self.put(0xc3),
            Inst::Ud2 => self.put_slice(&[0x0f, 0x0b]),
            Inst::Int3 => self.put(0xcc),
            Inst::Nop => self.put(0x90),
            Inst::RepMovsb => self.put_slice(&[0xf3, 0xa4]),
            Inst::RepStosb => self.put_slice(&[0xf3, 0xaa]),
            Inst::Std => self.put(0xfd),
            Inst::Packed { op, dst, src } => {
                let (prefix, opcode) = op.encoding();
                self.op_rr(prefix, false, opcode, dst.number(), src.number(), false);
            }
            Inst::PackedRM { op, dst, src } => {
                let (prefix, opcode) = op.encoding();
                self.op_rm(prefix, false, opcode, dst.number(), &src, false, 0);
            }
            Inst::PackedImm { op, dst, src, imm } => {
                let (prefix, opcode) = op.encoding();
                self.op_rr(prefix, false, opcode, dst.number(), src.number(), false);
                self.put(imm);
            }
            Inst::PackedImmRM { op, dst, src, imm } => {
                let (prefix, opcode) = op.encoding();
                self.op_rm(prefix, false, opcode, dst.number(), &src, false, 1);
                self.put(imm);
            }
            Inst::PackedShiftImm { op, dst, imm } => {
                let (opcode, extension) = op.encoding();
                self.op_rr(&[0x66], false, &[0x0f, opcode], extension, dst.number(), false);
                self.put(imm);
            }
            Inst::Pextrw { dst, src, imm } => {
                self.op_rr(&[0x66], false, &[0x0f, 0xc5], dst.number(), src.number(), false);
                self.put(imm);
            }
            Inst::Pinsrw { dst, src, imm } => {
                self.op_rr(&[0x66], false, &[0x0f, 0xc4], dst.number(), src.number(), false);
                self.put(imm);
            }
            Inst::Pextr { width, dst, src, imm } => {
                let (rex_w, op) = match width {
                    Width::W8 => (false, 0x14),
                    Width::W32 => (false, 0x16),
                    Width::W64 => (true, 0x16),
                    Width::W16 => unreachable!("use Pextrw for 16-bit extract"),
                };
                self.op_rr(&[0x66], rex_w, &[0x0f, 0x3a, op], src.number(), dst.number(), false);
                self.put(imm);
            }
            Inst::Pinsr { width, dst, src, imm } => {
                let (rex_w, op) = match width {
                    Width::W8 => (false, 0x20),
                    Width::W32 => (false, 0x22),
                    Width::W64 => (true, 0x22),
                    Width::W16 => unreachable!("use Pinsrw for 16-bit insert"),
                };
                self.op_rr(&[0x66], rex_w, &[0x0f, 0x3a, op], dst.number(), src.number(), false);
                self.put(imm);
            }
            Inst::Movmsk { op, dst, src } => {
                let (prefix, opcode) = op.encoding();
                self.op_rr(prefix, false, &[0x0f, opcode], dst.number(), src.number(), false);
            }
            Inst::Crc32 { width, dst, src } => {
                let force = width == Width::W8 && src.needs_rex_as_byte();
                let opcode = if width == Width::W8 { 0xf0 } else { 0xf1 };
                self.put_slice(width_prefix(width));
                self.op_rr(
                    &[0xf2],
                    width == Width::W64,
                    &[0x0f, 0x38, opcode],
                    dst.number(),
                    src.number(),
                    force,
                );
            }
            Inst::LockCmpxchg16b { dst } => {
                self.put(0xf0);
                self.op_rm(&[], true, &[0x0f, 0xc7], 1, &dst, false, 0);
            }
            Inst::TlsGd { symbol, get_addr } => {
                self.put_slice(&[0x66, 0x48, 0x8d, 0x3d]);
                let offset = self.offset();
                self.put_slice(&[0; 4]);
                self.relocs.push(Reloc {
                    offset,
                    kind: RelocKind::TlsGd,
                    symbol,
                    addend: -4,
                });
                self.put_slice(&[0x66, 0x66, 0x48, 0xe8]);
                let offset = self.offset();
                self.put_slice(&[0; 4]);
                self.relocs.push(Reloc {
                    offset,
                    kind: RelocKind::Plt32,
                    symbol: get_addr,
                    addend: -4,
                });
            }
            Inst::Cld => self.put(0xfc),
            _ => self.emit_sse(inst),
        }
    }

    fn emit_sse(&mut self, inst: &Inst) {
        match *inst {
            Inst::SseRR { op, precision, dst, src } => {
                self.op_rr(
                    &[scalar_prefix(precision)],
                    false,
                    &[0x0f, sse_code(op)],
                    dst.number(),
                    src.number(),
                    false,
                );
            }
            Inst::SseRM { op, precision, dst, src } => {
                self.op_rm(
                    &[scalar_prefix(precision)],
                    false,
                    &[0x0f, sse_code(op)],
                    dst.number(),
                    &src,
                    false,
                    0,
                );
            }
            Inst::MovapsRR { dst, src } => self.op_rr(&[], false, &[0x0f, 0x28], dst.number(), src.number(), false),
            Inst::LoadScalar { precision, dst, src } => {
                self.op_rm(&[scalar_prefix(precision)], false, &[0x0f, 0x10], dst.number(), &src, false, 0);
            }
            Inst::StoreScalar { precision, dst, src } => {
                self.op_rm(&[scalar_prefix(precision)], false, &[0x0f, 0x11], src.number(), &dst, false, 0);
            }
            Inst::LoadVector { dst, src } => self.op_rm(&[], false, &[0x0f, 0x10], dst.number(), &src, false, 0),
            Inst::StoreVector { dst, src } => self.op_rm(&[], false, &[0x0f, 0x11], src.number(), &dst, false, 0),
            Inst::MovToXmm { width, dst, src } => {
                assert!(width == Width::W32 || width == Width::W64);
                self.op_rr(&[0x66], width == Width::W64, &[0x0f, 0x6e], dst.number(), src.number(), false);
            }
            Inst::MovFromXmm { width, dst, src } => {
                assert!(width == Width::W32 || width == Width::W64);
                self.op_rr(&[0x66], width == Width::W64, &[0x0f, 0x7e], src.number(), dst.number(), false);
            }
            Inst::Ucomi { precision, left, right } => {
                self.op_rr(packed_prefix(precision), false, &[0x0f, 0x2e], left.number(), right.number(), false);
            }
            Inst::UcomiRM { precision, left, right } => {
                self.op_rm(packed_prefix(precision), false, &[0x0f, 0x2e], left.number(), &right, false, 0);
            }
            Inst::CvtIntToFloat {
                width,
                precision,
                dst,
                src,
            } => {
                assert!(width == Width::W32 || width == Width::W64);
                self.op_rr(
                    &[scalar_prefix(precision)],
                    width == Width::W64,
                    &[0x0f, 0x2a],
                    dst.number(),
                    src.number(),
                    false,
                );
            }
            Inst::CvtFloatToInt {
                width,
                precision,
                dst,
                src,
            } => {
                assert!(width == Width::W32 || width == Width::W64);
                self.op_rr(
                    &[scalar_prefix(precision)],
                    width == Width::W64,
                    &[0x0f, 0x2c],
                    dst.number(),
                    src.number(),
                    false,
                );
            }
            Inst::CvtFloatToFloat { from, dst, src } => {
                self.op_rr(&[scalar_prefix(from)], false, &[0x0f, 0x5a], dst.number(), src.number(), false);
            }
            Inst::Logic { op, precision, dst, src } => {
                let opcode = match op {
                    LogicOp::And => 0x54,
                    LogicOp::Andn => 0x55,
                    LogicOp::Or => 0x56,
                    LogicOp::Xor => 0x57,
                };
                self.op_rr(packed_prefix(precision), false, &[0x0f, opcode], dst.number(), src.number(), false);
            }
            Inst::Pxor { dst, src } => {
                self.op_rr(&[0x66], false, &[0x0f, 0xef], dst.number(), src.number(), false);
            }
            Inst::Punpcklqdq { dst, src } => self.op_rr(&[0x66], false, &[0x0f, 0x6c], dst.number(), src.number(), false),
            Inst::Movhlps { dst, src } => self.op_rr(&[], false, &[0x0f, 0x12], dst.number(), src.number(), false),
            Inst::CmpScalar {
                predicate,
                precision,
                dst,
                src,
            } => {
                self.op_rr(&[scalar_prefix(precision)], false, &[0x0f, 0xc2], dst.number(), src.number(), false);
                self.put(predicate.code());
            }
            _ => unreachable!("instruction kind handled by an earlier group"),
        }
    }

    fn alu_ri(&mut self, op: AluOp, width: Width, dst: Gpr, imm: i32) {
        assert_imm_fits(width, imm as i64);
        let prefix = width_prefix(width);
        let w = width == Width::W64;
        if width == Width::W8 {
            if dst == Gpr::Rax {
                self.put(alu_code(op) * 8 + 4);
            } else {
                self.op_rr(prefix, w, &[0x80], alu_code(op), dst.number(), dst.needs_rex_as_byte());
            }
            self.put(imm as u8);
        } else if fits_i8(imm as i64) {
            self.op_rr(prefix, w, &[0x83], alu_code(op), dst.number(), false);
            self.put(imm as u8);
        } else if dst == Gpr::Rax {
            self.put_slice(prefix);
            self.rex(w, 0, 0, 0, false);
            self.put(alu_code(op) * 8 + 5);
            self.put_imm(width, imm as i64);
        } else {
            self.op_rr(prefix, w, &[0x81], alu_code(op), dst.number(), false);
            self.put_imm(width, imm as i64);
        }
    }

    fn alu_mr(&mut self, lock: &[u8], op: AluOp, width: Width, dst: &Mem, src: Gpr) {
        self.put_slice(lock);
        let opcode = byte_opcode(width, alu_code(op) * 8 + 1);
        let force = width == Width::W8 && src.needs_rex_as_byte();
        self.op_rm(width_prefix(width), width == Width::W64, &[opcode], src.number(), dst, force, 0);
    }

    fn alu_mi(&mut self, op: AluOp, width: Width, dst: &Mem, imm: i32) {
        assert_imm_fits(width, imm as i64);
        let prefix = width_prefix(width);
        let w = width == Width::W64;
        if width == Width::W8 {
            self.op_rm(prefix, w, &[0x80], alu_code(op), dst, false, 1);
            self.put(imm as u8);
        } else if fits_i8(imm as i64) {
            self.op_rm(prefix, w, &[0x83], alu_code(op), dst, false, 1);
            self.put(imm as u8);
        } else {
            let trailing = width.bytes().min(4);
            self.op_rm(prefix, w, &[0x81], alu_code(op), dst, false, trailing);
            self.put_imm(width, imm as i64);
        }
    }

    fn test_ri(&mut self, width: Width, dst: Gpr, imm: i32) {
        assert_imm_fits(width, imm as i64);
        let prefix = width_prefix(width);
        let w = width == Width::W64;
        if dst == Gpr::Rax {
            self.put_slice(prefix);
            self.rex(w, 0, 0, 0, false);
            self.put(byte_opcode(width, 0xa9));
        } else {
            let force = width == Width::W8 && dst.needs_rex_as_byte();
            self.op_rr(prefix, w, &[byte_opcode(width, 0xf7)], 0, dst.number(), force);
        }
        self.put_imm(width, imm as i64);
    }

    fn test_mi(&mut self, width: Width, dst: &Mem, imm: i32) {
        assert_imm_fits(width, imm as i64);
        let prefix = width_prefix(width);
        let w = width == Width::W64;
        let trailing = width.bytes().min(4);
        self.op_rm(prefix, w, &[byte_opcode(width, 0xf7)], 0, dst, false, trailing);
        self.put_imm(width, imm as i64);
    }

    fn bt_ri(&mut self, width: Width, dst: Gpr, bit: u8) {
        assert!(matches!(width, Width::W32 | Width::W64));
        self.op_rr(&[], width == Width::W64, &[0x0f, 0xba], 4, dst.number(), false);
        self.put(bit & if width == Width::W64 { 63 } else { 31 });
    }

    fn bit_ri(&mut self, op: BitImmOp, width: Width, dst: Gpr, bit: u8) {
        assert!(matches!(width, Width::W32 | Width::W64));
        let ext = match op {
            BitImmOp::Bts => 5,
            BitImmOp::Btr => 6,
            BitImmOp::Btc => 7,
        };
        self.op_rr(&[], width == Width::W64, &[0x0f, 0xba], ext, dst.number(), false);
        self.put(bit & if width == Width::W64 { 63 } else { 31 });
    }

    fn mov_ri(&mut self, width: Width, dst: Gpr, imm: i64) {
        match width {
            Width::W8 | Width::W16 | Width::W32 => {
                assert_imm_fits(width, imm);
                self.put_slice(width_prefix(width));
                let force = width == Width::W8 && dst.needs_rex_as_byte();
                self.rex(false, 0, 0, dst.number(), force);
                let base = if width == Width::W8 { 0xb0 } else { 0xb8 };
                self.put(base + dst.low());
                self.put_imm(width, imm);
            }
            Width::W64 => {
                if (0..=u32::MAX as i64).contains(&imm) {
                    self.rex(false, 0, 0, dst.number(), false);
                    self.put(0xb8 + dst.low());
                    self.put_slice(&(imm as u32).to_le_bytes());
                } else if fits_i32(imm) {
                    self.op_rr(&[], true, &[0xc7], 0, dst.number(), false);
                    self.put_slice(&(imm as i32).to_le_bytes());
                } else {
                    self.rex(true, 0, 0, dst.number(), false);
                    self.put(0xb8 + dst.low());
                    self.put_slice(&imm.to_le_bytes());
                }
            }
        }
    }

    pub fn finish(&mut self) -> Result<(), EncodeError> {
        self.finish_with_branch_opt(false)
    }

    pub fn finish_fast(&mut self) -> Result<(), EncodeError> {
        assert!(!self.finished);
        assert!(self.fast && self.aligns.is_empty());
        if self.bytes.len() > CODE_BYTES_MAX as usize {
            return Err(EncodeError::CodeTooLarge {
                bytes: self.bytes.len() as u64,
                bytes_max: CODE_BYTES_MAX,
            });
        }
        for index in 0..self.branches.len() {
            let branch = self.branches[index];
            let target = self.target_offset(branch.label) as i64;
            let end = branch.start + branch.long_bytes();
            let rel = target - end as i64;
            assert!(fits_i32(rel));
            let at = (end - 4) as usize;
            self.bytes[at..at + 4].copy_from_slice(&(rel as i32).to_le_bytes());
        }
        for index in 0..self.fixups.len() {
            let fixup = self.fixups[index];
            let target = self.target_offset(fixup.label) as i64;
            let rel = target + fixup.addend as i64 - fixup.end as i64;
            assert!(fits_i32(rel));
            let at = fixup.at as usize;
            self.bytes[at..at + 4].copy_from_slice(&(rel as i32).to_le_bytes());
        }
        self.finished = true;
        Ok(())
    }

    pub fn finish_optimized(&mut self) -> Result<(), EncodeError> {
        self.finish_with_branch_opt(true)
    }

    fn finish_with_branch_opt(&mut self, optimize_branches: bool) -> Result<(), EncodeError> {
        assert!(!self.finished);
        if self.bytes.len() as u64 > CODE_BYTES_MAX as u64 {
            return Err(EncodeError::CodeTooLarge {
                bytes: self.bytes.len() as u64,
                bytes_max: CODE_BYTES_MAX,
            });
        }
        if self.branches.is_empty() && self.aligns.is_empty() {
            self.finished = true;
            if !self.fixups.is_empty() {
                self.patch();
            }
            return Ok(());
        }
        self.relax(optimize_branches);
        self.finished = true;
        self.patch();
        Ok(())
    }

    fn compute_removed(&mut self) {
        self.removed_before.clear();
        let mut total = 0u32;
        self.removed_before.push(0);
        for branch in &self.branches {
            total += branch.shrink_bytes();
            self.removed_before.push(total);
        }
        self.added_through.clear();
        self.added_through.push(0);
        let mut added = 0u32;
        let mut branch_cursor = 0usize;
        let branch_len = self.branches.len();
        for index in 0..self.aligns.len() {
            let align = self.aligns[index];
            while branch_cursor < branch_len && self.branches[branch_cursor].start < align.at {
                branch_cursor += 1;
            }
            let at = align.at - self.removed_before[branch_cursor] + added;
            let raw_pad = at.next_multiple_of(align.align_bytes) - at;
            let pad_bytes = if raw_pad <= align.max_pad { raw_pad } else { 0 };
            self.aligns[index].pad_bytes = pad_bytes;
            added += pad_bytes;
            self.added_through.push(added);
        }
    }

    fn target_offset(&self, label: Label) -> u32 {
        let offset = self.labels[label.0 as usize];
        assert!(offset != LABEL_UNBOUND, "branch to an unbound label");
        offset
    }

    fn relax(&mut self, optimize_branches: bool) {
        if self.branches.is_empty() && self.aligns.is_empty() {
            self.removed_before.clear();
            self.removed_before.push(0);
            self.added_through.clear();
            self.added_through.push(0);
            return;
        }
        if optimize_branches {
            for index in 0..self.branches.len() {
                let mut lbl = self.branches[index].label;
                for _ in 0..8 {
                    let raw = self.labels[lbl.0 as usize];
                    if raw == LABEL_UNBOUND {
                        break;
                    }
                    let bi = self.label_branch_idx[lbl.0 as usize] as usize;
                    if bi < self.branches.len()
                        && bi != index
                        && self.branches[bi].start == raw
                        && self.branches[bi].cond.is_none()
                        && self.branches[bi].label != lbl
                    {
                        lbl = self.branches[bi].label;
                    } else {
                        break;
                    }
                }
                self.branches[index].label = lbl;
            }
        }
        for index in 0..self.branches.len() {
            let branch = self.branches[index];
            if optimize_branches && branch.cond.is_none() {
                let raw = self.labels[branch.label.0 as usize];
                if raw != LABEL_UNBOUND
                    && raw == branch.start + branch.long_bytes()
                    && !self.aligns.iter().any(|align| align.at == raw && align.fill != FILL_NOP)
                {
                    self.branches[index].elided = true;
                    continue;
                }
            }
            self.branches[index].short = true;
        }
        let align_len = self.aligns.len();
        let has_aligns = align_len > 0;
        if !has_aligns && self.bytes.len() <= 127 {
            self.compute_removed();
            if self.removed_before.last().copied().unwrap_or(0) != 0 {
                self.rebuild();
            }
            return;
        }
        loop {
            self.compute_removed();
            let mut changed = false;
            let mut align_cursor = 0usize;
            for index in 0..self.branches.len() {
                let branch = self.branches[index];
                if branch.elided || !branch.short {
                    continue;
                }
                while align_cursor < align_len && self.aligns[align_cursor].at <= branch.start {
                    align_cursor += 1;
                }
                let start = branch.start - self.removed_before[index] + self.added_through[align_cursor];
                let lbl = branch.label.0 as usize;
                let raw_target = self.labels[lbl];
                assert!(raw_target != LABEL_UNBOUND, "branch to an unbound label");
                let b_idx = self.label_branch_idx[lbl] as usize;
                let added_at = if has_aligns {
                    let mut a_idx = self.label_align_idx[lbl] as usize;
                    while a_idx < align_len && self.aligns[a_idx].at <= raw_target {
                        a_idx += 1;
                    }
                    self.added_through[a_idx]
                } else {
                    0
                };
                let target = raw_target - self.removed_before[b_idx] + added_at;
                let rel = target as i64 - (start + BRANCH_SHORT_BYTES) as i64;
                if !fits_i8(rel) {
                    self.branches[index].short = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if self.removed_before.last().copied().unwrap_or(0) == 0 && self.added_through.last().copied().unwrap_or(0) == 0 {
            return;
        }
        self.rebuild();
    }

    fn rebuild(&mut self) {
        let mut bytes = std::mem::take(&mut self.scratch);
        bytes.clear();
        let added = self.added_through.last().copied().unwrap_or(0) as usize;
        let need = self.bytes.len() + added;
        if bytes.capacity() < need {
            bytes.reserve(need - bytes.len());
        }
        let old = &self.bytes;
        let mut cursor = 0usize;
        let mut branch_index = 0usize;
        let mut align_index = 0usize;
        loop {
            let branch = self.branches.get(branch_index).copied();
            let align = self.aligns.get(align_index).copied();
            match (align, branch) {
                (Some(align), branch) if branch.is_none_or(|branch| align.at <= branch.start) => {
                    let at = align.at as usize;
                    bytes.extend_from_slice(&old[cursor..at]);
                    cursor = at;
                    put_fill(&mut bytes, align.fill, align.pad_bytes);
                    align_index += 1;
                }
                (_, Some(branch)) => {
                    let start = branch.start as usize;
                    bytes.extend_from_slice(&old[cursor..start]);
                    let long = branch.long_bytes() as usize;
                    if branch.elided {
                    } else if branch.short {
                        match branch.cond {
                            None => bytes.extend_from_slice(&[0xeb, 0]),
                            Some(cond) => bytes.extend_from_slice(&[0x70 + cond.code(), 0]),
                        }
                    } else {
                        bytes.extend_from_slice(&old[start..start + long]);
                    }
                    cursor = start + long;
                    branch_index += 1;
                }
                (Some(_), None) => unreachable!(),
                (None, None) => break,
            }
        }
        bytes.extend_from_slice(&old[cursor..]);
        assert!(bytes.len() == old.len() + added - self.removed_before.last().copied().unwrap_or(0) as usize);
        self.scratch = std::mem::replace(&mut self.bytes, bytes);
        let b_len = self.branches.len();
        let a_len = self.aligns.len();
        let has_aligns = a_len > 0;
        let mut b_cur = 0usize;
        let mut a_cur = 0usize;
        for index in 0..self.relocs.len() {
            let offset = self.relocs[index].offset;
            if b_cur > 0 && self.branches[b_cur - 1].start >= offset {
                b_cur = self.branches[..b_cur].partition_point(|b| b.start < offset);
            } else {
                while b_cur < b_len && self.branches[b_cur].start < offset {
                    b_cur += 1;
                }
            }
            let added_at = if has_aligns {
                if a_cur > 0 && self.aligns[a_cur - 1].at > offset {
                    a_cur = self.aligns[..a_cur].partition_point(|a| a.at <= offset);
                } else {
                    while a_cur < a_len && self.aligns[a_cur].at <= offset {
                        a_cur += 1;
                    }
                }
                self.added_through[a_cur]
            } else {
                0
            };
            self.relocs[index].offset = offset - self.removed_before[b_cur] + added_at;
        }
        for index in 0..self.fixups.len() {
            let fixup = self.fixups[index];
            self.fixups[index].at = self.moved(fixup.at);
            self.fixups[index].end = self.moved(fixup.end);
        }
        for index in 0..self.labels.len() {
            let offset = self.labels[index];
            if offset != LABEL_UNBOUND {
                let b_idx = self.label_branch_idx[index] as usize;
                let added_at = if has_aligns {
                    let mut a_idx = self.label_align_idx[index] as usize;
                    while a_idx < a_len && self.aligns[a_idx].at <= offset {
                        a_idx += 1;
                    }
                    self.added_through[a_idx]
                } else {
                    0
                };
                self.labels[index] = offset - self.removed_before[b_idx] + added_at;
            }
        }
    }

    fn patch(&mut self) {
        let align_len = self.aligns.len();
        let mut align_cursor = 0usize;
        for index in 0..self.branches.len() {
            let branch = self.branches[index];
            if branch.elided {
                continue;
            }
            while align_cursor < align_len && self.aligns[align_cursor].at <= branch.start {
                align_cursor += 1;
            }
            let start = branch.start - self.removed_before[index] + self.added_through[align_cursor];
            let target = self.target_offset(branch.label) as i64;
            if branch.short {
                let rel = target - (start + BRANCH_SHORT_BYTES) as i64;
                assert!(fits_i8(rel));
                self.bytes[start as usize + 1] = rel as i8 as u8;
            } else {
                let end = start + branch.long_bytes();
                let rel = target - end as i64;
                assert!(fits_i32(rel));
                let at = (end - 4) as usize;
                self.bytes[at..at + 4].copy_from_slice(&(rel as i32).to_le_bytes());
            }
        }
        for index in 0..self.fixups.len() {
            let fixup = self.fixups[index];
            let target = self.target_offset(fixup.label) as i64;
            let rel = target + fixup.addend as i64 - fixup.end as i64;
            assert!(fits_i32(rel));
            let at = fixup.at as usize;
            self.bytes[at..at + 4].copy_from_slice(&(rel as i32).to_le_bytes());
        }
    }
}

fn put_fill(bytes: &mut Vec<u8>, fill: u8, pad_bytes: u32) {
    if fill != FILL_NOP {
        bytes.extend(std::iter::repeat_n(fill, pad_bytes as usize));
        return;
    }
    let mut left = pad_bytes;
    while left > 0 {
        let take = left.min(NOP_BYTES_MAX);
        bytes.extend_from_slice(NOPS[take as usize]);
        left -= take;
    }
}

fn extend_opcode(from: ExtendFrom, to: Width, signed: bool) -> &'static [u8] {
    assert!(from.width() < to, "extension must widen");
    match (from, signed) {
        (ExtendFrom::W8, false) => &[0x0f, 0xb6],
        (ExtendFrom::W16, false) => &[0x0f, 0xb7],
        (ExtendFrom::W8, true) => &[0x0f, 0xbe],
        (ExtendFrom::W16, true) => &[0x0f, 0xbf],
        (ExtendFrom::W32, true) => {
            assert!(to == Width::W64);
            &[0x63]
        }
        (ExtendFrom::W32, false) => panic!("zero extension from 32 bits is a 32-bit mov"),
    }
}
