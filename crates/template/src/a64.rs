use crate::{Unsupported, unsupported};
use nanorust_aarch64::abi::{Abi, ArgLoc, classify_params, classify_returns};
use nanorust_aarch64::emit::{DWARF_FP, DWARF_LR};
use nanorust_aarch64::encode::{Encoder, Label, Sym};
use nanorust_aarch64::inst::{AddOp, Addr, BitfieldOp, CselOp, Inst, LogicImmOp, MemOp, PairClass, PairMode, PairOp, Shift};
use nanorust_aarch64::regs::{Cond, Reg, Size};
use nanorust_aarch64::{CodeReloc, CompiledCode, RelocTarget};
use nanorust_index::IndexVec;
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Callee, CastOp, FuncId, Inst as IrInst, InstData, IntCC, Linkage, Module, ParamKind, Signature,
    StackSlot, SymbolRef, Type, UnaryOp, Value, ValueDef, Visibility,
};
use nanorust_object::RelocKind;
use nanorust_object::unwind::Cfi;

type Result<T> = std::result::Result<T, Unsupported>;

pub const FRAME_BYTES_MAX: u64 = 32760;
const A: u8 = 9;
const B: u8 = 10;
const C: u8 = 11;
const CALL_TARGET: u8 = 16;

fn x(number: u8) -> Reg {
    Reg::x(number)
}

fn int_bits(ty: Type) -> Option<u32> {
    match ty {
        Type::I8 => Some(8),
        Type::I16 => Some(16),
        Type::I32 => Some(32),
        Type::I64 | Type::Ptr => Some(64),
        _ => None,
    }
}

fn bits_of(ty: Type) -> u32 {
    int_bits(ty).expect("checked integer type")
}

fn size_of(ty: Type) -> Size {
    if bits_of(ty) == 64 { Size::X } else { Size::W }
}

fn cond_of(cond: IntCC) -> Cond {
    match cond {
        IntCC::Eq => Cond::Eq,
        IntCC::Ne => Cond::Ne,
        IntCC::Slt => Cond::Lt,
        IntCC::Sle => Cond::Le,
        IntCC::Sgt => Cond::Gt,
        IntCC::Sge => Cond::Ge,
        IntCC::Ult => Cond::Lo,
        IntCC::Ule => Cond::Ls,
        IntCC::Ugt => Cond::Hi,
        IntCC::Uge => Cond::Hs,
    }
}

fn signed_cond(cond: IntCC) -> bool {
    matches!(cond, IntCC::Slt | IntCC::Sle | IntCC::Sgt | IntCC::Sge)
}

fn classify_ints(sig: &Signature, locs: &mut Vec<ArgLoc>, returns: bool) -> Result<()> {
    let classified = if returns {
        classify_returns(&sig.returns, locs)
    } else {
        classify_params(Abi::Aapcs64, &sig.params, None, locs).map(|_| ())
    };
    if classified.is_err() || locs.iter().any(|loc| !matches!(loc, ArgLoc::Int(_))) {
        return unsupported("value outside the integer argument registers");
    }
    Ok(())
}

fn signature_supported(sig: &Signature, locs: &mut Vec<ArgLoc>) -> Result<()> {
    if sig.variadic.is_some() || sig.call_conv != nanorust_ir::CallConv::C {
        return unsupported("variadic or non-C calling convention");
    }
    for param in sig.params.iter().chain(&sig.returns) {
        if int_bits(param.ty).is_none() || matches!(param.kind, ParamKind::ByVal { .. } | ParamKind::Vector) {
            return unsupported("parameter outside the integer registers");
        }
    }
    classify_ints(sig, locs, false)?;
    classify_ints(sig, locs, true)
}

thread_local! {
    static A64_COMPILER: std::cell::RefCell<Compiler> = std::cell::RefCell::new(Compiler::new());
}

pub fn compile_function(module: &Module, func: FuncId) -> Result<CompiledCode> {
    A64_COMPILER.with(|cell| cell.borrow_mut().compile_function(module, func))
}

pub fn compile_function_borrowed<R>(module: &Module, func: FuncId, f: impl FnOnce(&[u8], &[CodeReloc]) -> R) -> Result<R> {
    A64_COMPILER.with(|cell| {
        let mut compiler = cell.borrow_mut();
        compiler.compile_into(module, func)?;
        Ok(f(&compiler.encoder.bytes, &compiler.reloc_buf))
    })
}

#[derive(Default)]
pub struct Compiler {
    encoder: Encoder,
    slots: IndexVec<Value, u32>,
    stack_slots: IndexVec<StackSlot, u32>,
    labels: IndexVec<Block, Label>,
    symbols: IndexVec<Sym, RelocTarget>,
    locs: Vec<ArgLoc>,
    cfi: Vec<(u32, Cfi)>,
    reloc_buf: Vec<CodeReloc>,
    scratch: u32,
    frame: u32,
    cached_a: Option<Value>,
}

impl Compiler {
    pub fn new() -> Compiler {
        Compiler::default()
    }

    #[inline(always)]
    fn emit_word(&mut self, word: u32) {
        self.encoder.bytes.extend_from_slice(&word.to_le_bytes());
    }

    pub fn compile_into(&mut self, module: &Module, func: FuncId) -> Result<()> {
        let function = module.func(func);
        let Some(body) = &function.body else {
            return unsupported("function without a body");
        };
        if body.values.iter().any(|value| int_bits(value.ty).is_none()) {
            return unsupported("a value outside the integer registers");
        }
        let mut locs = std::mem::take(&mut self.locs);
        let checked = signature_supported(&function.sig, &mut locs);
        self.locs = locs;
        checked?;
        self.layout(body)?;
        self.encoder.reset();
        self.encoder.bytes.reserve(body.insts.len().saturating_mul(20) + 64);
        self.symbols.clear();
        self.cfi.clear();
        self.reloc_buf.clear();
        self.labels.clear();
        self.cached_a = None;
        for _ in 0..body.blocks.len() {
            let label = self.encoder.label();
            self.labels.push(label);
        }
        self.prologue()?;
        let mut locs = std::mem::take(&mut self.locs);
        classify_ints(&function.sig, &mut locs, false)?;
        for (param, loc) in body.block_params(body.entry()).iter().zip(&locs) {
            if let ArgLoc::Int(register) = *loc {
                self.store(x(register), *param)?;
            }
        }
        self.locs = locs;
        for block in &body.layout {
            self.encoder.bind(self.labels[*block]);
            self.cached_a = None;
            for inst in &body.blocks[*block].insts {
                self.inst(module, body, &function.sig, *inst)?;
            }
        }
        self.encoder.finish().map_err(|_| Unsupported { what: "encoding" })?;
        if !self.encoder.relocs.is_empty() {
            let symbols = &self.symbols;
            self.reloc_buf.reserve(self.encoder.relocs.len());
            for reloc in &self.encoder.relocs {
                self.reloc_buf.push(CodeReloc {
                    offset: reloc.offset,
                    kind: reloc.kind,
                    target: symbols[reloc.symbol],
                    addend: reloc.addend,
                });
            }
        }
        Ok(())
    }

    pub fn compile_into_borrowed<R>(
        &mut self,
        module: &Module,
        func: FuncId,
        f: impl FnOnce(&[u8], &[CodeReloc], &[(u32, Cfi)]) -> R,
    ) -> Result<R> {
        self.compile_into(module, func)?;
        Ok(f(&self.encoder.bytes, &self.reloc_buf, &self.cfi))
    }

    pub fn compile_function(&mut self, module: &Module, func: FuncId) -> Result<CompiledCode> {
        self.compile_into(module, func)?;
        Ok(CompiledCode {
            code: self.encoder.bytes.clone(),
            align: nanorust_aarch64::compile::FUNCTION_ALIGN_BYTES,
            relocs: self.reloc_buf.clone(),
            cfi: self.cfi.clone(),
            call_sites: Vec::new(),
            personality: None,
        })
    }

    fn layout(&mut self, body: &Body) -> Result<()> {
        let mut cursor = 0u64;
        self.slots.clear();
        for _ in &body.values {
            self.slots.push(cursor as u32);
            cursor += 8;
        }
        self.stack_slots.clear();
        for slot in &body.slots {
            let align = u64::from(slot.align.max(1));
            if align > 16 {
                return unsupported("stack slot aligned past 16 bytes");
            }
            cursor = cursor.next_multiple_of(align);
            self.stack_slots.push(cursor as u32);
            cursor += u64::from(slot.size);
        }
        cursor = cursor.next_multiple_of(8);
        self.scratch = cursor as u32;
        let params_max = body.layout.iter().map(|block| body.block_params(*block).len()).max().unwrap_or(0) as u64;
        cursor += 8 * params_max;
        let frame = cursor.next_multiple_of(16);
        if frame > FRAME_BYTES_MAX {
            return unsupported("frame too large for scaled offsets");
        }
        self.frame = frame as u32;
        Ok(())
    }

    fn put(&mut self, inst: Inst) -> Result<()> {
        self.encoder.emit(&inst).map_err(|_| Unsupported { what: "encoding" })
    }

    fn mark(&mut self, cfi: Cfi) {
        self.cfi.push((self.encoder.offset(), cfi));
    }

    fn symbol(&mut self, target: RelocTarget) -> Sym {
        if let Some((symbol, _)) = self.symbols.iter_enumerated().find(|(_, known)| **known == target) {
            return symbol;
        }
        self.symbols.push(target)
    }

    fn reloc(&mut self, inst: Inst, kind: RelocKind, target: RelocTarget, addend: i64) -> Result<()> {
        let symbol = self.symbol(target);
        self.encoder
            .emit_reloc(&inst, kind, symbol, addend)
            .map_err(|_| Unsupported { what: "encoding" })
    }

    fn add_imm(&mut self, op: AddOp, rd: Reg, rn: Reg, amount: u64) -> Result<()> {
        assert!(amount < 1 << 24, "template frames are small");
        let (high, low) = ((amount >> 12) as u16, (amount & 0xfff) as u16);
        let mut source = rn;
        if high != 0 {
            self.put(Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd,
                rn: source,
                imm12: high,
                shift12: true,
            })?;
            source = rd;
        }
        if low != 0 || high == 0 {
            self.put(Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd,
                rn: source,
                imm12: low,
                shift12: false,
            })?;
        }
        Ok(())
    }

    fn prologue(&mut self) -> Result<()> {
        self.put(Inst::Pair {
            op: PairOp::Stp,
            class: PairClass::X,
            rt: Reg::FP,
            rt2: Reg::LR,
            base: Reg::SP,
            offset: -16,
            mode: PairMode::PreIndex,
        })?;
        self.mark(Cfi::DefCfaOffset(16));
        self.mark(Cfi::Offset {
            register: DWARF_FP,
            cfa_offset: -16,
        });
        self.mark(Cfi::Offset {
            register: DWARF_LR,
            cfa_offset: -8,
        });
        self.put(Inst::AddImm {
            op: AddOp::Add,
            flags: false,
            size: Size::X,
            rd: Reg::FP,
            rn: Reg::SP,
            imm12: 0,
            shift12: false,
        })?;
        self.mark(Cfi::DefCfa {
            register: DWARF_FP,
            offset: 16,
        });
        if self.frame > 0 {
            self.add_imm(AddOp::Sub, Reg::SP, Reg::SP, u64::from(self.frame))?;
        }
        Ok(())
    }

    fn epilogue(&mut self) -> Result<()> {
        self.put(Inst::AddImm {
            op: AddOp::Add,
            flags: false,
            size: Size::X,
            rd: Reg::SP,
            rn: Reg::FP,
            imm12: 0,
            shift12: false,
        })?;
        self.put(Inst::Pair {
            op: PairOp::Ldp,
            class: PairClass::X,
            rt: Reg::FP,
            rt2: Reg::LR,
            base: Reg::SP,
            offset: 16,
            mode: PairMode::PostIndex,
        })?;
        self.put(Inst::Ret { rn: Reg::LR })
    }

    #[inline(always)]
    fn slot_mem(&mut self, op: MemOp, register: Reg, offset: u32) -> Result<()> {
        assert!(offset % 8 == 0 && u64::from(offset) <= FRAME_BYTES_MAX);
        let t = u32::from(register.number());
        match op {
            MemOp::LdrX => {
                self.emit_word(0xf940_03e0 | ((offset >> 3) << 10) | t);
                Ok(())
            }
            MemOp::StrX => {
                self.emit_word(0xf900_03e0 | ((offset >> 3) << 10) | t);
                Ok(())
            }
            _ => self.put(Inst::Mem {
                op,
                rt: register,
                addr: Addr::Scaled { base: Reg::SP, offset },
            }),
        }
    }

    #[inline(always)]
    fn store(&mut self, register: Reg, value: Value) -> Result<()> {
        if register.number() == A {
            self.cached_a = Some(value);
        }
        self.slot_mem(MemOp::StrX, register, self.slots[value])
    }

    #[inline]
    fn mov_imm(&mut self, register: Reg, imm: u64) -> Result<()> {
        let d = u32::from(register.number());
        if imm == 0 {
            self.emit_word(0xd280_0000 | d);
            return Ok(());
        }
        if imm <= 0xffff {
            self.emit_word(0xd280_0000 | ((imm as u32) << 5) | d);
            return Ok(());
        }
        if !imm < (1 << 16) {
            self.emit_word(0x9280_0000 | (((!imm) as u32) << 5) | d);
            return Ok(());
        }
        let mut first = true;
        for quarter in 0..4u32 {
            let piece = ((imm >> (16 * quarter)) & 0xffff) as u32;
            if piece == 0 {
                continue;
            }
            let base = if first { 0xd280_0000 } else { 0xf280_0000 };
            self.emit_word(base | (quarter << 21) | (piece << 5) | d);
            first = false;
        }
        Ok(())
    }

    fn symbol_is_local(module: &Module, target: SymbolRef) -> bool {
        let (linkage, visibility, defined) = match target {
            SymbolRef::Func(func) => {
                let function = module.func(func);
                (function.linkage, function.visibility, function.body.is_some())
            }
            SymbolRef::Data(data) => {
                let object = module.data(data);
                (object.linkage, object.visibility, object.init.is_some())
            }
        };
        defined && (linkage == Linkage::Local || visibility == Visibility::Hidden)
    }

    fn symbol_address(&mut self, module: &Module, register: Reg, target: SymbolRef, offset: i64) -> Result<()> {
        let reloc_target = RelocTarget::Symbol(target);
        if Self::symbol_is_local(module, target) && (-(1 << 20)..(1 << 20)).contains(&offset) {
            self.reloc(Inst::Adrp { rd: register, pages: 0 }, RelocKind::A64AdrPage21, reloc_target, offset)?;
            let add = Inst::AddImm {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: register,
                rn: register,
                imm12: 0,
                shift12: false,
            };
            return self.reloc(add, RelocKind::A64AddLo12, reloc_target, offset);
        }
        self.reloc(Inst::Adrp { rd: register, pages: 0 }, RelocKind::A64GotPage21, reloc_target, 0)?;
        let load = Inst::Mem {
            op: MemOp::LdrX,
            rt: register,
            addr: Addr::Scaled { base: register, offset: 0 },
        };
        self.reloc(load, RelocKind::A64GotLo12, reloc_target, 0)?;
        if offset != 0 {
            self.mov_imm(x(CALL_TARGET), offset as u64)?;
            self.put(Inst::AddShifted {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: register,
                rn: register,
                rm: x(CALL_TARGET),
                shift: Shift::Lsl,
                amount: 0,
            })?;
        }
        Ok(())
    }

    #[inline]
    fn load(&mut self, module: &Module, body: &Body, register: Reg, value: Value) -> Result<()> {
        let value = body.resolve(value);
        if register.number() == A {
            if self.cached_a == Some(value) {
                return Ok(());
            }
            self.cached_a = None;
        }
        let defined = match body.values[value].def {
            ValueDef::Result(inst, 0) => Some(body.insts[inst]),
            _ => None,
        };
        match defined {
            Some(InstData::Iconst { ty, imm }) => {
                let bits = bits_of(ty);
                let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                self.mov_imm(register, imm as u64 & mask)
            }
            Some(InstData::StackAddr { slot, offset }) => {
                let total = i64::from(self.stack_slots[slot]) + i64::from(offset);
                if total < 0 {
                    return unsupported("negative stack address");
                }
                if total <= 4095 {
                    self.emit_word(0x9100_03e0 | ((total as u32) << 10) | u32::from(register.number()));
                    return Ok(());
                }
                self.add_imm(AddOp::Add, register, Reg::SP, total as u64)
            }
            Some(InstData::FuncAddr { func }) => self.symbol_address(module, register, SymbolRef::Func(func), 0),
            Some(InstData::DataAddr { data, offset }) => self.symbol_address(module, register, SymbolRef::Data(data), i64::from(offset)),
            _ => self.slot_mem(MemOp::LdrX, register, self.slots[value]),
        }
    }

    fn extend(&mut self, register: Reg, ty: Type, signed: bool) -> Result<()> {
        let bits = bits_of(ty);
        if bits == 64 {
            return Ok(());
        }
        self.put(Inst::Bitfield {
            op: if signed { BitfieldOp::Sbfm } else { BitfieldOp::Ubfm },
            size: Size::X,
            rd: register,
            rn: register,
            immr: 0,
            imms: (bits - 1) as u8,
        })
    }

    fn mask_amount(&mut self, register: Reg, bits: u32) -> Result<()> {
        if bits >= 32 {
            return Ok(());
        }
        self.put(Inst::LogicalImm {
            op: LogicImmOp::And,
            size: Size::W,
            rd: register,
            rn: register,
            imm: u64::from(bits - 1),
        })
    }

    fn test_bool(&mut self, register: Reg) -> Result<()> {
        self.put(Inst::LogicalImm {
            op: LogicImmOp::Ands,
            size: Size::W,
            rd: Reg::ZR,
            rn: register,
            imm: 0xff,
        })
    }

    fn compare(&mut self, size: Size, rn: Reg, rm: Reg) -> Result<()> {
        self.put(Inst::AddShifted {
            op: AddOp::Sub,
            flags: true,
            size,
            rd: Reg::ZR,
            rn,
            rm,
            shift: Shift::Lsl,
            amount: 0,
        })
    }

    fn address(&mut self, base: Reg, offset: i32, bytes: u32) -> Result<Addr> {
        let offset = i64::from(offset);
        let bytes = i64::from(bytes);
        if offset >= 0 && offset % bytes == 0 && offset / bytes <= 4095 {
            return Ok(Addr::Scaled {
                base,
                offset: offset as u32,
            });
        }
        if (-256..256).contains(&offset) {
            return Ok(Addr::Unscaled {
                base,
                offset: offset as i16,
            });
        }
        self.mov_imm(x(CALL_TARGET), offset as u64)?;
        self.put(Inst::AddShifted {
            op: AddOp::Add,
            flags: false,
            size: Size::X,
            rd: base,
            rn: base,
            rm: x(CALL_TARGET),
            shift: Shift::Lsl,
            amount: 0,
        })?;
        Ok(Addr::Scaled { base, offset: 0 })
    }

    fn edge(&mut self, module: &Module, body: &Body, call: BlockCall) -> Result<()> {
        let target = body.block_call(call).block;
        let args = body.block_call_args(call);
        let params = body.block_params(target);
        let overlaps = args.iter().any(|arg| params.contains(&body.resolve(*arg)));
        if overlaps {
            for (index, arg) in args.iter().enumerate() {
                self.load(module, body, x(A), *arg)?;
                self.slot_mem(MemOp::StrX, x(A), self.scratch + 8 * index as u32)?;
            }
            for (index, param) in params.iter().enumerate() {
                self.cached_a = None;
                self.slot_mem(MemOp::LdrX, x(A), self.scratch + 8 * index as u32)?;
                self.store(x(A), *param)?;
            }
        } else {
            for (arg, param) in args.iter().zip(params) {
                self.load(module, body, x(A), *arg)?;
                self.store(x(A), *param)?;
            }
        }
        self.cached_a = None;
        Ok(())
    }

    fn jump(&mut self, module: &Module, body: &Body, call: BlockCall) -> Result<()> {
        self.edge(module, body, call)?;
        let label = self.labels[body.block_call(call).block];
        self.encoder
            .emit_to_label(&Inst::B { offset: 0 }, label)
            .map_err(|_| Unsupported { what: "encoding" })
    }

    fn branch_if(&mut self, cond: Cond, label: Label) -> Result<()> {
        self.encoder
            .emit_to_label(&Inst::BCond { cond, offset: 0 }, label)
            .map_err(|_| Unsupported { what: "encoding" })
    }

    fn call(&mut self, module: &Module, body: &Body, inst: IrInst, callee: Callee, args: &[Value]) -> Result<()> {
        let sig = match callee {
            Callee::Direct(func) => &module.func(func).sig,
            Callee::Indirect(sig) => module.sig(sig),
        };
        let skip = usize::from(matches!(callee, Callee::Indirect(_)));
        let mut locs = std::mem::take(&mut self.locs);
        if let Err(err) = signature_supported(sig, &mut locs) {
            self.locs = locs;
            return Err(err);
        }
        classify_ints(sig, &mut locs, false)?;
        for ((arg, param), loc) in args[skip..].iter().zip(&sig.params).zip(&locs) {
            let ArgLoc::Int(register) = *loc else {
                unreachable!("checked integer arguments");
            };
            self.load(module, body, x(register), *arg)?;
            match param.kind {
                ParamKind::Sext => self.extend(x(register), param.ty, true)?,
                ParamKind::Zext => self.extend(x(register), param.ty, false)?,
                _ => {}
            }
        }
        match callee {
            Callee::Direct(func) => self.reloc(
                Inst::Bl { offset: 0 },
                RelocKind::A64Call26,
                RelocTarget::Symbol(SymbolRef::Func(func)),
                0,
            )?,
            Callee::Indirect(_) => {
                self.load(module, body, x(CALL_TARGET), args[0])?;
                self.put(Inst::Blr { rn: x(CALL_TARGET) })?;
            }
        }
        classify_ints(sig, &mut locs, true)?;
        for (result, loc) in body.inst_results(inst).iter().zip(&locs) {
            if let ArgLoc::Int(register) = *loc {
                self.store(x(register), *result)?;
            }
        }
        self.locs = locs;
        self.cached_a = None;
        Ok(())
    }

    fn libcall(&mut self, module: &Module, body: &Body, name: &'static str, args: [Value; 3]) -> Result<()> {
        for (register, arg) in args.iter().enumerate() {
            self.load(module, body, x(register as u8), *arg)?;
        }
        self.cached_a = None;
        self.reloc(Inst::Bl { offset: 0 }, RelocKind::A64Call26, RelocTarget::Extern(name), 0)
    }

    fn inst(&mut self, module: &Module, body: &Body, sig: &Signature, inst: IrInst) -> Result<()> {
        let data = body.insts[inst];
        let result = body.inst_results(inst).first().copied();
        match data {
            InstData::Iconst { .. } | InstData::StackAddr { .. } | InstData::FuncAddr { .. } | InstData::DataAddr { .. } => Ok(()),
            InstData::Unary { op, arg } => {
                let ty = body.value_type(arg);
                let bits = bits_of(ty);
                let fits = match op {
                    UnaryOp::Ineg | UnaryOp::Bnot => true,
                    UnaryOp::Clz | UnaryOp::Ctz | UnaryOp::Bitrev => bits >= 32,
                    UnaryOp::Bswap => bits >= 16,
                    _ => false,
                };
                if !fits {
                    return unsupported("unary operation");
                }
                let size = size_of(ty);
                self.load(module, body, x(A), arg)?;
                self.cached_a = None;
                let sf = size.sf() << 31;
                match op {
                    UnaryOp::Ineg => self.emit_word(0x4b00_03e0 | sf | (u32::from(A) << 16) | u32::from(A)),
                    UnaryOp::Bnot => self.emit_word(0x2a20_03e0 | sf | (u32::from(A) << 16) | u32::from(A)),
                    UnaryOp::Clz => self.emit_word(0x5ac0_1000 | sf | (u32::from(A) << 5) | u32::from(A)),
                    UnaryOp::Bitrev => self.emit_word(0x5ac0_0000 | sf | (u32::from(A) << 5) | u32::from(A)),
                    UnaryOp::Ctz => {
                        self.emit_word(0x5ac0_0000 | sf | (u32::from(A) << 5) | u32::from(A));
                        self.emit_word(0x5ac0_1000 | sf | (u32::from(A) << 5) | u32::from(A));
                    }
                    UnaryOp::Bswap => {
                        let opc = match bits {
                            16 => 1u32,
                            32 => 2,
                            _ => 3,
                        };
                        self.emit_word(0x5ac0_0000 | sf | (opc << 10) | (u32::from(A) << 5) | u32::from(A));
                    }
                    _ => return unsupported("unary operation"),
                }
                self.store(x(A), result.expect("unary result"))
            }
            InstData::Binary { op, args } => {
                let ty = body.value_type(args[0]);
                let bits = bits_of(ty);
                let fits = match op {
                    BinaryOp::Rotl | BinaryOp::Rotr | BinaryOp::Umulhi | BinaryOp::Smulhi => bits >= 32,
                    _ => !op.is_float(),
                };
                if !fits {
                    return unsupported("binary operation");
                }
                let size = size_of(ty);
                let sf = size.sf() << 31;
                self.load(module, body, x(A), args[0])?;
                self.load(module, body, x(B), args[1])?;
                self.cached_a = None;
                let ab = (u32::from(B) << 16) | (u32::from(A) << 5) | u32::from(A);
                match op {
                    BinaryOp::Iadd => self.emit_word(0x0b00_0000 | sf | ab),
                    BinaryOp::Isub => self.emit_word(0x4b00_0000 | sf | ab),
                    BinaryOp::Imul => self.emit_word(0x1b00_7c00 | sf | ab),
                    BinaryOp::Band => self.emit_word(0x0a00_0000 | sf | ab),
                    BinaryOp::Bor => self.emit_word(0x2a00_0000 | sf | ab),
                    BinaryOp::Bxor => self.emit_word(0x4a00_0000 | sf | ab),
                    BinaryOp::Umulhi | BinaryOp::Smulhi if bits == 64 => {
                        let op31 = if op == BinaryOp::Umulhi { 6u32 } else { 2u32 };
                        self.emit_word(0x9b00_7c00 | (op31 << 21) | ab);
                    }
                    BinaryOp::Umulhi | BinaryOp::Smulhi => {
                        let op31 = if op == BinaryOp::Umulhi { 5u32 } else { 1u32 };
                        self.emit_word(0x9b00_7c00 | (op31 << 21) | ab);
                        self.emit_word(0xd360_fc00 | (u32::from(A) << 5) | u32::from(A));
                    }
                    BinaryOp::Udiv | BinaryOp::Urem | BinaryOp::Sdiv | BinaryOp::Srem => {
                        let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
                        self.extend(x(A), ty, signed)?;
                        self.extend(x(B), ty, signed)?;
                        let div_sf = if bits == 64 || (signed && bits < 32) { 1u32 << 31 } else { sf };
                        let div_op = if signed { 3u32 } else { 2u32 };
                        self.emit_word(0x1ac0_0000 | div_sf | (u32::from(B) << 16) | (div_op << 10) | (u32::from(A) << 5) | u32::from(C));
                        if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv) {
                            self.emit_word(0x8b00_03e0 | (u32::from(C) << 16) | u32::from(A));
                        } else {
                            self.emit_word(
                                0x1b00_8000 | div_sf | (u32::from(B) << 16) | (u32::from(A) << 10) | (u32::from(C) << 5) | u32::from(A),
                            );
                        }
                    }
                    BinaryOp::Ishl => {
                        self.mask_amount(x(B), bits)?;
                        self.emit_word(0x1ac0_2000 | sf | ab);
                    }
                    BinaryOp::Ushr | BinaryOp::Sshr => {
                        let signed = op == BinaryOp::Sshr;
                        self.extend(x(A), ty, signed)?;
                        self.mask_amount(x(B), bits)?;
                        let sh_sf = if bits < 32 { 1u32 << 31 } else { sf };
                        let sh_op = if signed { 10u32 } else { 9u32 };
                        self.emit_word(0x1ac0_0000 | sh_sf | (sh_op << 10) | ab);
                    }
                    BinaryOp::Rotr => self.emit_word(0x1ac0_2c00 | sf | ab),
                    BinaryOp::Rotl => {
                        self.emit_word(0x4b00_03e0 | sf | (u32::from(B) << 16) | u32::from(B));
                        self.emit_word(0x1ac0_2c00 | sf | ab);
                    }
                    _ => return unsupported("binary operation"),
                }
                self.store(x(A), result.expect("binary result"))
            }
            InstData::Icmp { cond, args } => {
                let ty = body.value_type(args[0]);
                self.load(module, body, x(A), args[0])?;
                self.load(module, body, x(B), args[1])?;
                self.cached_a = None;
                let signed = signed_cond(cond);
                let size = if bits_of(ty) < 32 { Size::X } else { size_of(ty) };
                if bits_of(ty) < 32 {
                    self.extend(x(A), ty, signed)?;
                    self.extend(x(B), ty, signed)?;
                }
                self.compare(size, x(A), x(B))?;
                self.put(Inst::CondSel {
                    op: CselOp::Csinc,
                    size: Size::X,
                    rd: x(A),
                    rn: Reg::ZR,
                    rm: Reg::ZR,
                    cond: cond_of(cond).invert(),
                })?;
                self.store(x(A), result.expect("icmp result"))
            }
            InstData::Select { args } => {
                self.load(module, body, x(C), args[0])?;
                self.load(module, body, x(A), args[1])?;
                self.load(module, body, x(B), args[2])?;
                self.cached_a = None;
                self.test_bool(x(C))?;
                self.put(Inst::CondSel {
                    op: CselOp::Csel,
                    size: Size::X,
                    rd: x(A),
                    rn: x(A),
                    rm: x(B),
                    cond: Cond::Ne,
                })?;
                self.store(x(A), result.expect("select result"))
            }
            InstData::Cast { op, arg, .. } => {
                if !matches!(op, CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Bitcast) {
                    return unsupported("float conversion");
                }
                let from = body.value_type(arg);
                self.load(module, body, x(A), arg)?;
                self.cached_a = None;
                match op {
                    CastOp::Zext => self.extend(x(A), from, false)?,
                    CastOp::Sext => self.extend(x(A), from, true)?,
                    _ => {}
                }
                self.store(x(A), result.expect("cast result"))
            }
            InstData::Load { ty, offset, addr, .. } => {
                self.load(module, body, x(A), addr)?;
                self.cached_a = None;
                let (op, bytes) = match bits_of(ty) {
                    8 => (MemOp::Ldrb, 1),
                    16 => (MemOp::Ldrh, 2),
                    32 => (MemOp::LdrW, 4),
                    _ => (MemOp::LdrX, 8),
                };
                let addr = self.address(x(A), offset, bytes)?;
                self.put(Inst::Mem { op, rt: x(A), addr })?;
                self.store(x(A), result.expect("load result"))
            }
            InstData::Store { offset, args, .. } => {
                let ty = body.value_type(args[0]);
                self.load(module, body, x(B), args[0])?;
                self.load(module, body, x(A), args[1])?;
                let (op, bytes) = match bits_of(ty) {
                    8 => (MemOp::Strb, 1),
                    16 => (MemOp::Strh, 2),
                    32 => (MemOp::StrW, 4),
                    _ => (MemOp::StrX, 8),
                };
                let addr = self.address(x(A), offset, bytes)?;
                self.put(Inst::Mem { op, rt: x(B), addr })
            }
            InstData::Call { callee, args } => self.call(module, body, inst, callee, body.list(args)),
            InstData::Memcpy { args } => self.libcall(module, body, "memcpy", args),
            InstData::Memmove { args } => self.libcall(module, body, "memmove", args),
            InstData::Memset { args } => self.libcall(module, body, "memset", args),
            InstData::Jump { dest } => self.jump(module, body, dest),
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                self.load(module, body, x(A), cond)?;
                self.test_bool(x(A))?;
                let otherwise = self.encoder.label();
                self.branch_if(Cond::Eq, otherwise)?;
                self.jump(module, body, then_dest)?;
                self.encoder.bind(otherwise);
                self.jump(module, body, else_dest)
            }
            InstData::Switch { arg, table } => {
                let ty = body.value_type(arg);
                let data = &body.jump_tables[table];
                for (value, dest) in &data.cases {
                    self.load(module, body, x(A), arg)?;
                    self.cached_a = None;
                    self.extend(x(A), ty, false)?;
                    let bits = bits_of(ty);
                    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                    self.mov_imm(x(B), *value as u64 & mask)?;
                    self.compare(Size::X, x(A), x(B))?;
                    let next = self.encoder.label();
                    self.branch_if(Cond::Ne, next)?;
                    self.jump(module, body, *dest)?;
                    self.encoder.bind(next);
                }
                self.jump(module, body, data.default)
            }
            InstData::Return { args } => {
                let mut locs = std::mem::take(&mut self.locs);
                classify_ints(sig, &mut locs, true)?;
                for ((value, ret), loc) in body.list(args).iter().zip(&sig.returns).zip(&locs) {
                    if let ArgLoc::Int(register) = *loc {
                        self.load(module, body, x(register), *value)?;
                        match ret.kind {
                            ParamKind::Sext => self.extend(x(register), ret.ty, true)?,
                            ParamKind::Zext => self.extend(x(register), ret.ty, false)?,
                            _ => {}
                        }
                    }
                }
                self.locs = locs;
                self.epilogue()
            }
            InstData::Unreachable | InstData::Trap => self.put(Inst::Brk { imm: 1 }),
            _ => unsupported("instruction outside the template tier"),
        }
    }
}
