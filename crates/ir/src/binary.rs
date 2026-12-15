use crate::entity::{Block, BlockCall, DataId, FuncId, Inst, JumpTable, SigId, StackSlot, Value};
use crate::function::{BlockCallData, BlockData, Body, JumpTableData, StackSlotData, ValueData, ValueDef};
use crate::inst::{AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, InstData, IntCC, MemFlags, OverflowOp, RmwOp, UnaryOp, ValueList};
use crate::kernel::Kernel;
use crate::module::{
    AbiParam, CallConv, Data, DataInit, Function, InlineHint, Linkage, Module, ParamKind, Reloc, Signature, SymbolRef, Visibility,
};
use crate::types::Type;
use crate::vector::{ArmOp, Lanes, VectorOp, VectorReduceOp, VectorShiftOp, X86Op};
use std::cell::RefCell;
use std::fmt;

type WorkerSlab = (Vec<u8>, Vec<(usize, usize, usize)>);
static ENCODE_WORKER_POOL: std::sync::Mutex<Vec<WorkerSlab>> = std::sync::Mutex::new(Vec::new());

fn take_worker_slab() -> WorkerSlab {
    if let Ok(mut pool) = ENCODE_WORKER_POOL.lock()
        && let Some(mut slab) = pool.pop()
    {
        slab.0.clear();
        slab.1.clear();
        return slab;
    }
    (Vec::with_capacity(4096), Vec::new())
}

fn return_worker_slab(mut slab: WorkerSlab) {
    slab.0.clear();
    slab.1.clear();
    if slab.0.capacity() > 4 * 1024 * 1024 {
        slab.0 = Vec::new();
    }
    if let Ok(mut pool) = ENCODE_WORKER_POOL.lock()
        && pool.len() < 8
    {
        pool.push(slab);
    }
}

thread_local! {
    static ENCODE_BODY_SCRATCH: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static ENCODE_LOCS_SCRATCH: RefCell<Vec<Option<(usize, usize, usize)>>> = const { RefCell::new(Vec::new()) };
    static DECODE_BODIES_SCRATCH: RefCell<Vec<Option<(usize, usize)>>> = const { RefCell::new(Vec::new()) };
}

pub const BINARY_MAGIC: &[u8; 8] = b"NRIRBIN1";
pub const BINARY_CHUNK_BODIES_MAX: usize = 256;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DecodeError {
    pub at: usize,
    pub what: &'static str,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "binary IR at byte {}: {}", self.at, self.what)
    }
}

impl std::error::Error for DecodeError {}

struct Writer {
    out: Vec<u8>,
    loses_flags: bool,
}

impl Writer {
    #[inline(always)]
    fn u8(&mut self, value: u8) {
        self.out.push(value);
    }

    #[inline(always)]
    unsafe fn write_uv_raw(mut p: *mut u8, mut value: u64) -> *mut u8 {
        unsafe {
            if value < 0x80 {
                *p = value as u8;
                return p.add(1);
            }
            if value < 0x4000 {
                *p = (value as u8) | 0x80;
                *p.add(1) = (value >> 7) as u8;
                return p.add(2);
            }
            if value < 0x20_0000 {
                *p = (value as u8) | 0x80;
                *p.add(1) = ((value >> 7) as u8) | 0x80;
                *p.add(2) = (value >> 14) as u8;
                return p.add(3);
            }
            loop {
                let byte = (value & 0x7f) as u8;
                value >>= 7;
                if value == 0 {
                    *p = byte;
                    return p.add(1);
                }
                *p = byte | 0x80;
                p = p.add(1);
            }
        }
    }

    #[inline(always)]
    unsafe fn write_u32_raw(p: *mut u8, value: u32) -> *mut u8 {
        unsafe {
            if value < 0x80 {
                *p = value as u8;
                return p.add(1);
            }
            if value < 0x4000 {
                *p = (value as u8) | 0x80;
                *p.add(1) = (value >> 7) as u8;
                return p.add(2);
            }
            if value < 0x20_0000 {
                *p = (value as u8) | 0x80;
                *p.add(1) = ((value >> 7) as u8) | 0x80;
                *p.add(2) = (value >> 14) as u8;
                return p.add(3);
            }
            Self::write_uv_raw(p, u64::from(value))
        }
    }

    #[inline(always)]
    fn uv(&mut self, value: u64) {
        if value < 0x80 {
            self.out.push(value as u8);
            return;
        }
        if value < 0x4000 {
            self.out.extend_from_slice(&[(value as u8) | 0x80, (value >> 7) as u8]);
            return;
        }
        if value < 0x20_0000 {
            self.out
                .extend_from_slice(&[(value as u8) | 0x80, ((value >> 7) as u8) | 0x80, (value >> 14) as u8]);
            return;
        }
        self.uv_slow(value);
    }

    #[cold]
    #[inline(never)]
    fn uv_slow(&mut self, mut value: u64) {
        let mut buf = [0u8; 10];
        let mut len = 0usize;
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                buf[len] = byte;
                len += 1;
                self.out.extend_from_slice(&buf[..len]);
                return;
            }
            buf[len] = byte | 0x80;
            len += 1;
        }
    }

    #[inline(always)]
    fn u32(&mut self, value: u32) {
        self.uv(u64::from(value));
    }

    #[inline(always)]
    fn iv(&mut self, value: i64) {
        self.uv(((value << 1) ^ (value >> 63)) as u64);
    }

    #[inline(always)]
    fn u128(&mut self, value: u128) {
        self.uv(value as u64);
        self.uv((value >> 64) as u64);
    }

    #[inline(always)]
    fn bool(&mut self, value: bool) {
        self.out.push(u8::from(value));
    }

    #[inline]
    fn bytes(&mut self, bytes: &[u8]) {
        self.uv(bytes.len() as u64);
        self.out.extend_from_slice(bytes);
    }

    fn str(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }

    fn values(&mut self, values: &[Value]) {
        self.uv(values.len() as u64);
        self.out.reserve(values.len() * 5);
        unsafe {
            let base = self.out.as_mut_ptr();
            let mut p = base.add(self.out.len());
            for value in values {
                p = Self::write_u32_raw(p, value.0);
            }
            self.out.set_len(p.offset_from(base) as usize);
        }
    }

    fn list(&mut self, list: ValueList) {
        self.u32(list.start);
        self.u32(list.len);
    }

    fn callee(&mut self, callee: Callee) {
        match callee {
            Callee::Direct(func) => {
                self.u8(0);
                self.u32(func.0);
            }
            Callee::Indirect(sig) => {
                self.u8(1);
                self.u32(sig.0);
            }
        }
    }

    #[inline(always)]
    fn flags(&mut self, flags: MemFlags) {
        self.u8(if self.loses_flags { 0 } else { flags.align_log2 });
        self.bool(flags.volatile);
    }

    fn param(&mut self, param: &AbiParam) {
        self.uv(param.ty as u64);
        match param.kind {
            ParamKind::Plain => self.u8(0),
            ParamKind::Zext => self.u8(1),
            ParamKind::Sext => self.u8(2),
            ParamKind::Sret => self.u8(3),
            ParamKind::NoAlias { bytes } => {
                self.u8(4);
                self.u32(bytes);
            }
            ParamKind::Vector => self.u8(5),
            ParamKind::ByVal { size, align } => {
                self.u8(6);
                self.u32(size);
                self.u32(align);
            }
        }
    }

    fn sig(&mut self, sig: &Signature) {
        self.uv(sig.call_conv as u64);
        self.uv(sig.params.len() as u64);
        for param in &sig.params {
            self.param(param);
        }
        self.uv(sig.returns.len() as u64);
        for param in &sig.returns {
            self.param(param);
        }
        match sig.variadic {
            None => self.u8(0),
            Some(count) => {
                self.u8(1);
                self.u32(count);
            }
        }
    }

    fn inst(&mut self, inst: &InstData) {
        match *inst {
            InstData::Iconst { ty, imm } => {
                self.u8(0);
                self.uv(ty as u64);
                self.u128(imm);
            }
            InstData::Fconst { ty, bits } => {
                self.u8(1);
                self.uv(ty as u64);
                self.uv(bits);
            }
            InstData::Unary { op, arg } => {
                self.u8(2);
                self.uv(op as u64);
                self.u32(arg.0);
            }
            InstData::Binary { op, args } => {
                self.u8(3);
                self.uv(op as u64);
                self.values(&args);
            }
            InstData::Overflow { op, args } => {
                self.u8(4);
                self.uv(op as u64);
                self.values(&args);
            }
            InstData::Icmp { cond, args } => {
                self.u8(5);
                self.uv(cond as u64);
                self.values(&args);
            }
            InstData::Fcmp { cond, args } => {
                self.u8(6);
                self.uv(cond as u64);
                self.values(&args);
            }
            InstData::Select { args } => {
                self.u8(7);
                self.values(&args);
            }
            InstData::Cast { op, to, arg } => {
                self.u8(8);
                self.uv(op as u64);
                self.uv(to as u64);
                self.u32(arg.0);
            }
            InstData::Load { ty, flags, offset, addr } => {
                self.u8(9);
                self.uv(ty as u64);
                self.flags(flags);
                self.iv(i64::from(offset));
                self.u32(addr.0);
            }
            InstData::Store { flags, offset, args } => {
                self.u8(10);
                self.flags(flags);
                self.iv(i64::from(offset));
                self.values(&args);
            }
            InstData::StackAddr { slot, offset } => {
                self.u8(11);
                self.u32(slot.0);
                self.iv(i64::from(offset));
            }
            InstData::FuncAddr { func } => {
                self.u8(12);
                self.u32(func.0);
            }
            InstData::DataAddr { data, offset } => {
                self.u8(13);
                self.u32(data.0);
                self.iv(i64::from(offset));
            }
            InstData::TlsAddr { data } => {
                self.u8(14);
                self.u32(data.0);
            }
            InstData::Call { callee, args } => {
                self.u8(15);
                self.callee(callee);
                self.list(args);
            }
            InstData::Memcpy { args } => {
                self.u8(16);
                self.values(&args);
            }
            InstData::Memmove { args } => {
                self.u8(17);
                self.values(&args);
            }
            InstData::Memset { args } => {
                self.u8(18);
                self.values(&args);
            }
            InstData::AtomicLoad { ty, order, addr } => {
                self.u8(19);
                self.uv(ty as u64);
                self.uv(order as u64);
                self.u32(addr.0);
            }
            InstData::AtomicStore { order, args } => {
                self.u8(20);
                self.uv(order as u64);
                self.values(&args);
            }
            InstData::AtomicRmw { ty, op, order, args } => {
                self.u8(21);
                self.uv(ty as u64);
                self.uv(op as u64);
                self.uv(order as u64);
                self.values(&args);
            }
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
            } => {
                self.u8(22);
                self.uv(ty as u64);
                self.uv(success as u64);
                self.uv(failure as u64);
                self.values(&args);
            }
            InstData::Fence { order } => {
                self.u8(23);
                self.uv(order as u64);
            }
            InstData::Jump { dest } => {
                self.u8(24);
                self.u32(dest.0);
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                self.u8(25);
                self.u32(cond.0);
                self.u32(then_dest.0);
                self.u32(else_dest.0);
            }
            InstData::Switch { arg, table } => {
                self.u8(26);
                self.u32(arg.0);
                self.u32(table.0);
            }
            InstData::Return { args } => {
                self.u8(27);
                self.list(args);
            }
            InstData::Unreachable => self.u8(28),
            InstData::Trap => self.u8(29),
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                self.u8(30);
                self.callee(callee);
                self.list(args);
                self.u32(normal.0);
                self.u32(cleanup.0);
            }
            InstData::Vector { op, lanes, args } => {
                self.u8(31);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.values(&args);
            }
            InstData::VectorShift { op, lanes, args } => {
                self.u8(32);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.values(&args);
            }
            InstData::Splat { lanes, arg } => {
                self.u8(33);
                self.uv(lanes as u64);
                self.u32(arg.0);
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                self.u8(34);
                self.uv(lanes as u64);
                self.u8(lane);
                self.u32(arg.0);
            }
            InstData::InsertLane { lanes, lane, args } => {
                self.u8(35);
                self.uv(lanes as u64);
                self.u8(lane);
                self.values(&args);
            }
            InstData::Shuffle { args, mask } => {
                self.u8(36);
                self.values(&args);
                self.u32(mask);
            }
            InstData::Movemask { lanes, arg } => {
                self.u8(37);
                self.uv(lanes as u64);
                self.u32(arg.0);
            }
            InstData::X86 { op, imm, args } => {
                self.u8(38);
                self.uv(op as u64);
                self.u8(imm);
                self.list(args);
            }
            InstData::Arm { op, args } => {
                self.u8(39);
                self.uv(op as u64);
                self.list(args);
            }
            InstData::TailCall { callee, args } => {
                self.u8(40);
                self.callee(callee);
                self.list(args);
            }
            InstData::Kernel { kernel, args } => {
                self.u8(41);
                self.uv(kernel as u64);
                self.list(args);
            }
            InstData::VectorReduce { op, lanes, arg } => {
                self.u8(42);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.u32(arg.0);
            }
        }
    }

    fn body(&mut self, body: &Body) {
        let est = body.insts.len() * 20 + body.values.len() * 10 + body.pool.len() * 4 + 256;
        self.out.reserve(est);
        self.uv(body.values.len() as u64);
        self.out.reserve(body.values.len() * 12);
        unsafe {
            let base = self.out.as_mut_ptr();
            let mut p = base.add(self.out.len());
            for value in &body.values {
                *p = value.ty as u8;
                p = p.add(1);
                match value.def {
                    ValueDef::Param(block, index) => {
                        *p = 0;
                        p = Self::write_u32_raw(p.add(1), block.0);
                        p = Self::write_u32_raw(p, index);
                    }
                    ValueDef::Result(inst, index) => {
                        *p = 1;
                        p = Self::write_u32_raw(p.add(1), inst.0);
                        p = Self::write_u32_raw(p, index);
                    }
                    ValueDef::Alias(target) => {
                        *p = 2;
                        p = Self::write_u32_raw(p.add(1), target.0);
                    }
                    ValueDef::Unused => {
                        *p = 3;
                        p = p.add(1);
                    }
                }
            }
            self.out.set_len(p.offset_from(base) as usize);
        }
        self.uv(body.insts.len() as u64);
        for inst in &body.insts {
            self.inst(inst);
        }
        self.uv(body.results.len() as u64);
        self.out.reserve(body.results.len() * 10);
        unsafe {
            let base = self.out.as_mut_ptr();
            let mut p = base.add(self.out.len());
            for list in &body.results {
                p = Self::write_u32_raw(p, list.start);
                p = Self::write_u32_raw(p, list.len);
            }
            self.out.set_len(p.offset_from(base) as usize);
        }
        self.uv(body.blocks.len() as u64);
        for block in &body.blocks {
            self.values(&block.params);
            self.uv(block.insts.len() as u64);
            self.out.reserve(block.insts.len() * 5 + 2);
            unsafe {
                let base = self.out.as_mut_ptr();
                let mut p = base.add(self.out.len());
                for inst in &block.insts {
                    p = Self::write_u32_raw(p, inst.0);
                }
                *p = u8::from(block.cold);
                *p.add(1) = u8::from(block.catch);
                self.out.set_len(p.add(2).offset_from(base) as usize);
            }
        }
        self.uv(body.layout.len() as u64);
        self.out.reserve(body.layout.len() * 5);
        unsafe {
            let base = self.out.as_mut_ptr();
            let mut p = base.add(self.out.len());
            for block in &body.layout {
                p = Self::write_u32_raw(p, block.0);
            }
            self.out.set_len(p.offset_from(base) as usize);
        }
        self.values(&body.pool);
        self.uv(body.block_calls.len() as u64);
        self.out.reserve(body.block_calls.len() * 15);
        unsafe {
            let base = self.out.as_mut_ptr();
            let mut p = base.add(self.out.len());
            for call in &body.block_calls {
                p = Self::write_u32_raw(p, call.block.0);
                p = Self::write_u32_raw(p, call.args.start);
                p = Self::write_u32_raw(p, call.args.len);
            }
            self.out.set_len(p.offset_from(base) as usize);
        }
        self.uv(body.jump_tables.len() as u64);
        for table in &body.jump_tables {
            self.uv(table.cases.len() as u64);
            for (value, call) in &table.cases {
                self.u128(*value);
                self.u32(call.0);
            }
            self.u32(table.default.0);
        }
        self.uv(body.slots.len() as u64);
        for slot in &body.slots {
            self.u32(slot.size);
            self.u32(slot.align);
        }
        self.uv(body.shuffles.len() as u64);
        for mask in &body.shuffles {
            self.out.extend_from_slice(mask);
        }
    }

    fn data(&mut self, data: &Data) {
        self.str(&data.name);
        self.uv(data.linkage as u64);
        self.uv(data.visibility as u64);
        self.u32(data.align);
        self.bool(data.mutable);
        self.bool(data.tls);
        match &data.section {
            None => self.u8(0),
            Some(section) => {
                self.u8(1);
                self.str(section);
            }
        }
        match &data.init {
            None => self.u8(0),
            Some(DataInit::Zeros(size)) => {
                self.u8(1);
                self.uv(*size);
            }
            Some(DataInit::Alias(target)) => {
                self.u8(3);
                self.u32(target.0);
            }
            Some(DataInit::Bytes { bytes, relocs }) => {
                self.u8(2);
                self.bytes(bytes);
                self.uv(relocs.len() as u64);
                for reloc in relocs {
                    self.u32(reloc.offset);
                    match reloc.target {
                        SymbolRef::Func(func) => {
                            self.u8(0);
                            self.u32(func.0);
                        }
                        SymbolRef::Data(data) => {
                            self.u8(1);
                            self.u32(data.0);
                        }
                    }
                    self.iv(reloc.addend);
                }
            }
        }
    }
}

fn estimate_data_bytes(module: &Module) -> usize {
    module
        .datas
        .iter()
        .map(|d| match &d.init {
            Some(DataInit::Bytes { bytes, relocs }) => d.name.len() + bytes.len() + relocs.len() * 8 + 16,
            _ => d.name.len() + 16,
        })
        .sum()
}

fn estimate_body_bytes(module: &Module) -> usize {
    module
        .funcs
        .iter()
        .filter_map(|f| f.body.as_ref())
        .map(|body| body.insts.len() * 20 + body.values.len() * 10 + body.pool.len() * 4 + 256)
        .sum()
}

fn write_module_header(writer: &mut Writer, module: &Module) {
    writer.out.extend_from_slice(BINARY_MAGIC);
    writer.uv(module.sigs.len() as u64);
    for sig in &module.sigs {
        writer.sig(sig);
    }
    writer.uv(module.datas.len() as u64);
    for data in &module.datas {
        writer.data(data);
    }
    writer.uv(module.funcs.len() as u64);
}

fn write_function_meta(writer: &mut Writer, function: &Function) {
    writer.str(&function.name);
    writer.sig(&function.sig);
    writer.uv(function.linkage as u64);
    writer.uv(function.visibility as u64);
    writer.uv(function.target_features);
    writer.uv(function.inline as u64);
    writer.bool(function.cold);
}

pub fn encode_module(module: &Module) -> Vec<u8> {
    encode_module_threads(module, 1)
}

pub fn encode_module_into(module: &Module, out: &mut Vec<u8>) {
    encode_module_threads_into(module, 1, out);
}

pub fn encode_module_threads(module: &Module, threads: usize) -> Vec<u8> {
    let mut out = Vec::new();
    encode_module_threads_into(module, threads, &mut out);
    out
}

pub fn encode_module_threads_into(module: &Module, threads: usize, out: &mut Vec<u8>) {
    assert!(threads >= 1);
    let loses_flags = nanorust_sim_core::armed(nanorust_sim_core::Canary::BinaryLosesMemflags);
    out.clear();
    let data_bytes = estimate_data_bytes(module);
    if threads == 1 || module.funcs.len() < 2 {
        let est = estimate_body_bytes(module) + data_bytes + module.funcs.len() * 80 + 64;
        if out.capacity() < est {
            out.reserve(est - out.len());
        }
        let mut writer = Writer {
            out: std::mem::take(out),
            loses_flags,
        };
        write_module_header(&mut writer, module);
        ENCODE_BODY_SCRATCH.with(|cell| {
            let mut buf = cell.borrow_mut();
            let mut scratch = Writer {
                out: std::mem::take(&mut *buf),
                loses_flags,
            };
            for function in &module.funcs {
                write_function_meta(&mut writer, function);
                match &function.body {
                    None => writer.u8(0),
                    Some(body) => {
                        scratch.out.clear();
                        scratch.body(body);
                        writer.u8(1);
                        writer.bytes(&scratch.out);
                    }
                }
            }
            *buf = scratch.out;
        });
        *out = writer.out;
        return;
    }
    let count = module.funcs.len();
    let chunk = count.div_ceil(threads * 8).clamp(1, BINARY_CHUNK_BODIES_MAX);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut slabs: Vec<WorkerSlab> = Vec::with_capacity(threads);
    ENCODE_LOCS_SCRATCH.with(|locs_cell| {
        let mut locs = locs_cell.borrow_mut();
        locs.clear();
        locs.resize(count, None);
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let (buf, mut ranges) = take_worker_slab();
                        let mut scratch = Writer { out: buf, loses_flags };
                        loop {
                            let start = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                            if start >= count {
                                break;
                            }
                            for (offset, function) in module.funcs.raw[start..(start + chunk).min(count)].iter().enumerate() {
                                let Some(body) = &function.body else {
                                    continue;
                                };
                                let begin = scratch.out.len();
                                scratch.body(body);
                                ranges.push((start + offset, begin, scratch.out.len()));
                            }
                        }
                        (scratch.out, ranges)
                    })
                })
                .collect();
            for worker in workers {
                let slab = worker.join().expect("binary IR worker panicked");
                let slab_id = slabs.len();
                for &(index, begin, end) in &slab.1 {
                    locs[index] = Some((slab_id, begin, end));
                }
                slabs.push(slab);
            }
        });
        let total: usize = slabs.iter().map(|(buf, _)| buf.len()).sum();
        let est = total + data_bytes + module.funcs.len() * 80 + 64;
        if out.capacity() < est {
            out.reserve(est - out.len());
        }
        let mut writer = Writer {
            out: std::mem::take(out),
            loses_flags,
        };
        write_module_header(&mut writer, module);
        for (index, function) in module.funcs.iter().enumerate() {
            write_function_meta(&mut writer, function);
            match locs[index] {
                None => writer.u8(0),
                Some((slab_id, begin, end)) => {
                    writer.u8(1);
                    writer.bytes(&slabs[slab_id].0[begin..end]);
                }
            }
        }
        *out = writer.out;
    });
    for slab in slabs {
        return_worker_slab(slab);
    }
}

fn map_bodies<T: Send>(count: usize, threads: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if threads == 1 || count < 2 {
        return (0..count).map(work).collect();
    }
    let chunk = count.div_ceil(threads * 8).clamp(1, BINARY_CHUNK_BODIES_MAX);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(usize, Vec<T>)> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let start = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                        if start >= count {
                            break;
                        }
                        let items: Vec<T> = (start..(start + chunk).min(count)).map(&work).collect();
                        done.push((start, items));
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            parts.extend(worker.join().expect("binary IR worker panicked"));
        }
    });
    parts.sort_by_key(|(start, _)| *start);
    parts.into_iter().flat_map(|(_, items)| items).collect()
}

struct Reader<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    #[cold]
    #[inline(never)]
    fn fail<T>(&self, what: &'static str) -> Result<T, DecodeError> {
        Err(DecodeError { at: self.at, what })
    }

    #[inline(always)]
    fn u8(&mut self) -> Result<u8, DecodeError> {
        let Some(&byte) = self.data.get(self.at) else {
            return self.fail("truncated");
        };
        self.at += 1;
        Ok(byte)
    }

    #[inline(always)]
    fn uv(&mut self) -> Result<u64, DecodeError> {
        let at = self.at;
        let len = self.data.len();
        if at + 3 <= len {
            let ptr = self.data.as_ptr();
            unsafe {
                let b0 = *ptr.add(at);
                if b0 < 0x80 {
                    self.at = at + 1;
                    return Ok(u64::from(b0));
                }
                let b1 = *ptr.add(at + 1);
                if b1 < 0x80 {
                    self.at = at + 2;
                    return Ok(u64::from(b0 & 0x7f) | (u64::from(b1) << 7));
                }
                let b2 = *ptr.add(at + 2);
                if b2 < 0x80 {
                    self.at = at + 3;
                    return Ok(u64::from(b0 & 0x7f) | (u64::from(b1 & 0x7f) << 7) | (u64::from(b2) << 14));
                }
            }
        }
        self.uv_slow()
    }

    #[cold]
    #[inline(never)]
    fn uv_slow(&mut self) -> Result<u64, DecodeError> {
        let first = self.u8()?;
        if first < 0x80 {
            return Ok(u64::from(first));
        }
        let mut value = u64::from(first & 0x7f);
        let mut shift = 7u32;
        loop {
            let byte = self.u8()?;
            if shift >= 64 || (shift == 63 && byte > 1) {
                return self.fail("varint overflow");
            }
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(value);
            }
            shift += 7;
        }
    }

    #[inline(always)]
    fn u32(&mut self) -> Result<u32, DecodeError> {
        let at = self.at;
        let len = self.data.len();
        if at + 3 <= len {
            let ptr = self.data.as_ptr();
            unsafe {
                let b0 = *ptr.add(at);
                if b0 < 0x80 {
                    self.at = at + 1;
                    return Ok(u32::from(b0));
                }
                let b1 = *ptr.add(at + 1);
                if b1 < 0x80 {
                    self.at = at + 2;
                    return Ok(u32::from(b0 & 0x7f) | (u32::from(b1) << 7));
                }
                let b2 = *ptr.add(at + 2);
                if b2 < 0x80 {
                    self.at = at + 3;
                    return Ok(u32::from(b0 & 0x7f) | (u32::from(b1 & 0x7f) << 7) | (u32::from(b2) << 14));
                }
            }
        }
        self.u32_slow()
    }

    #[cold]
    #[inline(never)]
    fn u32_slow(&mut self) -> Result<u32, DecodeError> {
        let value = self.uv_slow()?;
        u32::try_from(value).or_else(|_| self.fail("value exceeds u32"))
    }

    #[inline(always)]
    fn i32(&mut self) -> Result<i32, DecodeError> {
        let value = self.iv()?;
        i32::try_from(value).or_else(|_| self.fail("value exceeds i32"))
    }

    #[inline(always)]
    fn iv(&mut self) -> Result<i64, DecodeError> {
        let value = self.uv()?;
        Ok(((value >> 1) as i64) ^ -((value & 1) as i64))
    }

    fn u128(&mut self) -> Result<u128, DecodeError> {
        let low = self.uv()?;
        let high = self.uv()?;
        Ok(u128::from(low) | (u128::from(high) << 64))
    }

    fn bool(&mut self) -> Result<bool, DecodeError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => self.fail("bad bool"),
        }
    }

    fn len(&mut self) -> Result<usize, DecodeError> {
        let len = self.uv()?;
        if len > (self.data.len() - self.at) as u64 {
            return self.fail("length exceeds input");
        }
        Ok(len as usize)
    }

    fn bytes(&mut self) -> Result<&'a [u8], DecodeError> {
        let len = self.len()?;
        let bytes = &self.data[self.at..self.at + len];
        self.at += len;
        Ok(bytes)
    }

    fn string(&mut self) -> Result<String, DecodeError> {
        let bytes = self.bytes()?;
        match std::str::from_utf8(bytes) {
            Ok(text) => Ok(text.to_string()),
            Err(_) => self.fail("string is not UTF-8"),
        }
    }

    #[inline(always)]
    fn named<T: Copy>(&mut self, all: &[T]) -> Result<T, DecodeError> {
        let Some(&b) = self.data.get(self.at) else {
            return self.fail("truncated");
        };
        if b < 0x80 && (b as usize) < all.len() {
            self.at += 1;
            return Ok(all[b as usize]);
        }
        self.named_slow(all)
    }

    #[cold]
    #[inline(never)]
    fn named_slow<T: Copy>(&mut self, all: &[T]) -> Result<T, DecodeError> {
        let index = self.uv_slow()?;
        match all.get(index as usize) {
            Some(value) => Ok(*value),
            None => self.fail("bad enum index"),
        }
    }

    #[inline(always)]
    fn value(&mut self) -> Result<Value, DecodeError> {
        Ok(Value(self.u32()?))
    }

    #[inline(always)]
    fn fixed<const N: usize>(&mut self) -> Result<[Value; N], DecodeError> {
        if N < 0x80 {
            let b = self.u8()?;
            if b as usize != N {
                return self.fail("bad operand count");
            }
        } else {
            let len = self.len()?;
            if len != N {
                return self.fail("bad operand count");
            }
        }
        let mut values = [Value(0); N];
        for slot in values.iter_mut() {
            *slot = self.value()?;
        }
        Ok(values)
    }

    fn values(&mut self) -> Result<Vec<Value>, DecodeError> {
        let len = self.len()?;
        let mut values = Vec::with_capacity(len);
        for _ in 0..len {
            values.push(self.value()?);
        }
        Ok(values)
    }

    fn list(&mut self) -> Result<ValueList, DecodeError> {
        Ok(ValueList {
            start: self.u32()?,
            len: self.u32()?,
        })
    }

    fn callee(&mut self) -> Result<Callee, DecodeError> {
        match self.u8()? {
            0 => Ok(Callee::Direct(FuncId(self.u32()?))),
            1 => Ok(Callee::Indirect(SigId(self.u32()?))),
            _ => self.fail("bad callee"),
        }
    }

    fn flags(&mut self) -> Result<MemFlags, DecodeError> {
        Ok(MemFlags {
            align_log2: self.u8()?,
            volatile: self.bool()?,
        })
    }

    fn ty(&mut self) -> Result<Type, DecodeError> {
        self.named(Type::ALL)
    }

    fn param(&mut self) -> Result<AbiParam, DecodeError> {
        let ty = self.ty()?;
        let kind = match self.u8()? {
            0 => ParamKind::Plain,
            1 => ParamKind::Zext,
            2 => ParamKind::Sext,
            3 => ParamKind::Sret,
            4 => ParamKind::NoAlias { bytes: self.u32()? },
            5 => ParamKind::Vector,
            6 => ParamKind::ByVal {
                size: self.u32()?,
                align: self.u32()?,
            },
            _ => return self.fail("bad parameter kind"),
        };
        Ok(AbiParam { ty, kind })
    }

    fn sig(&mut self) -> Result<Signature, DecodeError> {
        let call_conv = self.named(CallConv::ALL)?;
        let count = self.len()?;
        let mut params = Vec::with_capacity(count);
        for _ in 0..count {
            params.push(self.param()?);
        }
        let count = self.len()?;
        let mut returns = Vec::with_capacity(count);
        for _ in 0..count {
            returns.push(self.param()?);
        }
        let variadic = match self.u8()? {
            0 => None,
            1 => Some(self.u32()?),
            _ => return self.fail("bad variadic flag"),
        };
        Ok(Signature {
            call_conv,
            params,
            returns,
            variadic,
        })
    }

    fn inst(&mut self) -> Result<InstData, DecodeError> {
        Ok(match self.u8()? {
            0 => InstData::Iconst {
                ty: self.ty()?,
                imm: self.u128()?,
            },
            1 => InstData::Fconst {
                ty: self.ty()?,
                bits: self.uv()?,
            },
            2 => InstData::Unary {
                op: self.named(UnaryOp::ALL)?,
                arg: self.value()?,
            },
            3 => InstData::Binary {
                op: self.named(BinaryOp::ALL)?,
                args: self.fixed()?,
            },
            4 => InstData::Overflow {
                op: self.named(OverflowOp::ALL)?,
                args: self.fixed()?,
            },
            5 => InstData::Icmp {
                cond: self.named(IntCC::ALL)?,
                args: self.fixed()?,
            },
            6 => InstData::Fcmp {
                cond: self.named(FloatCC::ALL)?,
                args: self.fixed()?,
            },
            7 => InstData::Select { args: self.fixed()? },
            8 => InstData::Cast {
                op: self.named(CastOp::ALL)?,
                to: self.ty()?,
                arg: self.value()?,
            },
            9 => InstData::Load {
                ty: self.ty()?,
                flags: self.flags()?,
                offset: self.i32()?,
                addr: self.value()?,
            },
            10 => InstData::Store {
                flags: self.flags()?,
                offset: self.i32()?,
                args: self.fixed()?,
            },
            11 => InstData::StackAddr {
                slot: StackSlot(self.u32()?),
                offset: self.i32()?,
            },
            12 => InstData::FuncAddr { func: FuncId(self.u32()?) },
            13 => InstData::DataAddr {
                data: DataId(self.u32()?),
                offset: self.i32()?,
            },
            14 => InstData::TlsAddr { data: DataId(self.u32()?) },
            15 => InstData::Call {
                callee: self.callee()?,
                args: self.list()?,
            },
            16 => InstData::Memcpy { args: self.fixed()? },
            17 => InstData::Memmove { args: self.fixed()? },
            18 => InstData::Memset { args: self.fixed()? },
            19 => InstData::AtomicLoad {
                ty: self.ty()?,
                order: self.named(AtomicOrdering::ALL)?,
                addr: self.value()?,
            },
            20 => InstData::AtomicStore {
                order: self.named(AtomicOrdering::ALL)?,
                args: self.fixed()?,
            },
            21 => InstData::AtomicRmw {
                ty: self.ty()?,
                op: self.named(RmwOp::ALL)?,
                order: self.named(AtomicOrdering::ALL)?,
                args: self.fixed()?,
            },
            22 => InstData::AtomicCas {
                ty: self.ty()?,
                success: self.named(AtomicOrdering::ALL)?,
                failure: self.named(AtomicOrdering::ALL)?,
                args: self.fixed()?,
            },
            23 => InstData::Fence {
                order: self.named(AtomicOrdering::ALL)?,
            },
            24 => InstData::Jump {
                dest: BlockCall(self.u32()?),
            },
            25 => InstData::Brif {
                cond: self.value()?,
                then_dest: BlockCall(self.u32()?),
                else_dest: BlockCall(self.u32()?),
            },
            26 => InstData::Switch {
                arg: self.value()?,
                table: JumpTable(self.u32()?),
            },
            27 => InstData::Return { args: self.list()? },
            28 => InstData::Unreachable,
            29 => InstData::Trap,
            30 => InstData::Invoke {
                callee: self.callee()?,
                args: self.list()?,
                normal: BlockCall(self.u32()?),
                cleanup: BlockCall(self.u32()?),
            },
            31 => InstData::Vector {
                op: self.named(VectorOp::ALL)?,
                lanes: self.named(Lanes::ALL)?,
                args: self.fixed()?,
            },
            32 => InstData::VectorShift {
                op: self.named(VectorShiftOp::ALL)?,
                lanes: self.named(Lanes::ALL)?,
                args: self.fixed()?,
            },
            33 => InstData::Splat {
                lanes: self.named(Lanes::ALL)?,
                arg: self.value()?,
            },
            34 => InstData::ExtractLane {
                lanes: self.named(Lanes::ALL)?,
                lane: self.u8()?,
                arg: self.value()?,
            },
            35 => InstData::InsertLane {
                lanes: self.named(Lanes::ALL)?,
                lane: self.u8()?,
                args: self.fixed()?,
            },
            36 => InstData::Shuffle {
                args: self.fixed()?,
                mask: self.u32()?,
            },
            37 => InstData::Movemask {
                lanes: self.named(Lanes::ALL)?,
                arg: self.value()?,
            },
            38 => InstData::X86 {
                op: self.named(X86Op::ALL)?,
                imm: self.u8()?,
                args: self.list()?,
            },
            39 => InstData::Arm {
                op: self.named(ArmOp::ALL)?,
                args: self.list()?,
            },
            40 => InstData::TailCall {
                callee: self.callee()?,
                args: self.list()?,
            },
            41 => InstData::Kernel {
                kernel: self.named(Kernel::ALL)?,
                args: self.list()?,
            },
            42 => InstData::VectorReduce {
                op: self.named(VectorReduceOp::ALL)?,
                lanes: self.named(Lanes::ALL)?,
                arg: self.value()?,
            },
            _ => return self.fail("bad instruction tag"),
        })
    }

    fn body(&mut self) -> Result<Body, DecodeError> {
        let mut body = Body::default();
        let count = self.len()?;
        body.values.reserve(count);
        for _ in 0..count {
            let ty = self.ty()?;
            let def = match self.u8()? {
                0 => ValueDef::Param(Block(self.u32()?), self.u32()?),
                1 => ValueDef::Result(Inst(self.u32()?), self.u32()?),
                2 => ValueDef::Alias(self.value()?),
                3 => ValueDef::Unused,
                _ => return self.fail("bad value definition"),
            };
            body.values.push(ValueData { ty, def });
        }
        let count = self.len()?;
        body.insts.reserve(count);
        for _ in 0..count {
            body.insts.push(self.inst()?);
        }
        let count = self.len()?;
        body.results.reserve(count);
        for _ in 0..count {
            body.results.push(self.list()?);
        }
        let count = self.len()?;
        body.blocks.reserve(count);
        for _ in 0..count {
            let params = self.values()?;
            let insts_count = self.len()?;
            let mut insts = Vec::with_capacity(insts_count);
            for _ in 0..insts_count {
                insts.push(Inst(self.u32()?));
            }
            body.blocks.push(BlockData {
                params,
                insts,
                cold: self.bool()?,
                catch: self.bool()?,
            });
        }
        let count = self.len()?;
        body.layout.reserve(count);
        for _ in 0..count {
            body.layout.push(Block(self.u32()?));
        }
        body.pool = self.values()?;
        let count = self.len()?;
        body.block_calls.reserve(count);
        for _ in 0..count {
            body.block_calls.push(BlockCallData {
                block: Block(self.u32()?),
                args: self.list()?,
            });
        }
        let count = self.len()?;
        body.jump_tables.reserve(count);
        for _ in 0..count {
            let cases_count = self.len()?;
            let mut cases = Vec::with_capacity(cases_count);
            for _ in 0..cases_count {
                cases.push((self.u128()?, BlockCall(self.u32()?)));
            }
            body.jump_tables.push(JumpTableData {
                cases,
                default: BlockCall(self.u32()?),
            });
        }
        let count = self.len()?;
        body.slots.reserve(count);
        for _ in 0..count {
            body.slots.push(StackSlotData {
                size: self.u32()?,
                align: self.u32()?,
            });
        }
        let count = self.len()?;
        body.shuffles.reserve(count);
        for _ in 0..count {
            if self.data.len() - self.at < 16 {
                return self.fail("truncated shuffle mask");
            }
            let mut mask = [0u8; 16];
            mask.copy_from_slice(&self.data[self.at..self.at + 16]);
            self.at += 16;
            body.shuffles.push(mask);
        }
        Ok(body)
    }

    fn data(&mut self) -> Result<Data, DecodeError> {
        let name = self.string()?;
        let linkage = self.named(Linkage::ALL)?;
        let visibility = self.named(Visibility::ALL)?;
        let align = self.u32()?;
        let mutable = self.bool()?;
        let tls = self.bool()?;
        let section = match self.u8()? {
            0 => None,
            1 => Some(self.string()?),
            _ => return self.fail("bad section flag"),
        };
        let init = match self.u8()? {
            0 => None,
            1 => Some(DataInit::Zeros(self.uv()?)),
            3 => Some(DataInit::Alias(DataId(self.u32()?))),
            2 => {
                let bytes = self.bytes()?.to_vec();
                let count = self.len()?;
                let mut relocs = Vec::with_capacity(count);
                for _ in 0..count {
                    let offset = self.u32()?;
                    let target = match self.u8()? {
                        0 => SymbolRef::Func(FuncId(self.u32()?)),
                        1 => SymbolRef::Data(DataId(self.u32()?)),
                        _ => return self.fail("bad relocation target"),
                    };
                    relocs.push(Reloc {
                        offset,
                        target,
                        addend: self.iv()?,
                    });
                }
                Some(DataInit::Bytes { bytes, relocs })
            }
            _ => return self.fail("bad data init"),
        };
        Ok(Data {
            name,
            linkage,
            visibility,
            align,
            mutable,
            tls,
            section,
            init,
        })
    }
}

pub fn decode_module(data: &[u8]) -> Result<Module, DecodeError> {
    decode_module_threads(data, 1)
}

pub fn decode_module_threads(data: &[u8], threads: usize) -> Result<Module, DecodeError> {
    assert!(threads >= 1);
    if data.len() < BINARY_MAGIC.len() || &data[..BINARY_MAGIC.len()] != BINARY_MAGIC {
        return Err(DecodeError {
            at: 0,
            what: "not binary IR",
        });
    }
    let mut reader = Reader {
        data,
        at: BINARY_MAGIC.len(),
    };
    let mut module = Module::new();
    let count = reader.len()?;
    module.sigs.reserve(count);
    for _ in 0..count {
        module.sigs.push(reader.sig()?);
    }
    let count = reader.len()?;
    module.datas.reserve(count);
    for _ in 0..count {
        module.datas.push(reader.data()?);
    }
    let count = reader.len()?;
    module.funcs.reserve(count);
    if threads == 1 || count < 2 {
        for _ in 0..count {
            let name = reader.string()?;
            let sig = reader.sig()?;
            let linkage = reader.named(Linkage::ALL)?;
            let visibility = reader.named(Visibility::ALL)?;
            let target_features = reader.uv()?;
            let inline = reader.named(InlineHint::ALL)?;
            let cold = reader.bool()?;
            let body = match reader.u8()? {
                0 => None,
                1 => {
                    let len = reader.len()?;
                    let start = reader.at;
                    reader.at += len;
                    let mut body_reader = Reader {
                        data: &data[..start + len],
                        at: start,
                    };
                    let decoded = body_reader.body()?;
                    if body_reader.at != start + len {
                        return body_reader.fail("body has trailing bytes");
                    }
                    Some(decoded)
                }
                _ => return reader.fail("bad body flag"),
            };
            module.funcs.push(Function {
                name,
                sig,
                linkage,
                visibility,
                target_features,
                inline,
                cold,
                body,
            });
        }
        if reader.at != data.len() {
            return reader.fail("trailing bytes");
        }
        return Ok(module);
    }
    DECODE_BODIES_SCRATCH.with(|cell| {
        let mut bodies = cell.borrow_mut();
        bodies.clear();
        bodies.reserve(count);
        for _ in 0..count {
            let name = reader.string()?;
            let sig = reader.sig()?;
            let linkage = reader.named(Linkage::ALL)?;
            let visibility = reader.named(Visibility::ALL)?;
            let target_features = reader.uv()?;
            let inline = reader.named(InlineHint::ALL)?;
            let cold = reader.bool()?;
            let body = match reader.u8()? {
                0 => None,
                1 => {
                    let len = reader.len()?;
                    let start = reader.at;
                    reader.at += len;
                    Some((start, len))
                }
                _ => return reader.fail("bad body flag"),
            };
            bodies.push(body);
            module.funcs.push(Function {
                name,
                sig,
                linkage,
                visibility,
                target_features,
                inline,
                cold,
                body: None,
            });
        }
        if reader.at != data.len() {
            return reader.fail("trailing bytes");
        }
        let bodies_slice = bodies.as_slice();
        let decoded: Vec<Result<Option<Body>, DecodeError>> = map_bodies(bodies_slice.len(), threads, |index| {
            let Some((start, len)) = bodies_slice[index] else {
                return Ok(None);
            };
            let mut body_reader = Reader {
                data: &data[..start + len],
                at: start,
            };
            let body = body_reader.body()?;
            if body_reader.at != start + len {
                return body_reader.fail("body has trailing bytes");
            }
            Ok(Some(body))
        });
        for (function, body) in module.funcs.iter_mut().zip(decoded) {
            function.body = body?;
        }
        Ok(module)
    })
}
