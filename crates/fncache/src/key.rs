use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{
    Block, BlockCall, Body, Callee, FuncId, InstData, Linkage, Module, SigId, Signature, SymbolRef, Value, ValueList, Visibility,
};
use nanorust_sim_core::{Canary, armed};
use std::hash::{Hash, Hasher};

pub const KEY_SCHEMA: u32 = 7;
pub const SALT_BYTES: usize = 32;
const SECRET: [u64; 5] = [
    0xa076_1d64_78bd_642f,
    0xe703_7ed1_a0b4_28db,
    0x8ebc_6af0_9c88_c6e3,
    0x5899_65cc_7537_4cc3,
    0x1d8e_4e27_c47d_124f,
];
const BLOCK_BYTES: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Key(pub [u64; 2]);

impl Key {
    pub fn hex(self) -> String {
        format!("{:016x}{:016x}", self.0[0], self.0[1])
    }

    pub fn to_bytes(self) -> [u8; 16] {
        let mut bytes = [0u8; 16];
        bytes[..8].copy_from_slice(&self.0[0].to_le_bytes());
        bytes[8..].copy_from_slice(&self.0[1].to_le_bytes());
        bytes
    }

    pub fn from_bytes(bytes: [u8; 16]) -> Key {
        let low = u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes"));
        let high = u64::from_le_bytes(bytes[8..].try_into().expect("eight bytes"));
        Key([low, high])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KeyContext {
    pub target: Target,
    pub opt: OptLevel,
    pub salt: [u8; SALT_BYTES],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decl<'a> {
    Func {
        sig: &'a Signature,
        linkage: Linkage,
        visibility: Visibility,
        defined: bool,
        cold: bool,
    },
    Data {
        linkage: Linkage,
        visibility: Visibility,
        defined: bool,
        tls: bool,
        mutable: bool,
        align: u32,
    },
}

impl<'a> Decl<'a> {
    pub fn of(module: &'a Module, target: SymbolRef) -> Decl<'a> {
        match target {
            SymbolRef::Func(func) => {
                let function = module.func(func);
                Decl::Func {
                    sig: &function.sig,
                    linkage: function.linkage,
                    visibility: function.visibility,
                    defined: function.body.is_some(),
                    cold: function.cold,
                }
            }
            SymbolRef::Data(data) => {
                let data = module.data(data);
                Decl::Data {
                    linkage: data.linkage,
                    visibility: data.visibility,
                    defined: data.init.is_some(),
                    tls: data.tls,
                    mutable: data.mutable,
                    align: data.align,
                }
            }
        }
    }

    fn hash(&self, sink: &mut StreamDigest) {
        match *self {
            Decl::Func {
                sig,
                linkage,
                visibility,
                defined,
                cold,
            } => {
                sink.u8(0);
                sig.hash(sink);
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                sink.u8(u8::from(local));
                sink.u8(u8::from(cold));
            }
            Decl::Data {
                linkage,
                visibility,
                defined,
                tls,
                mutable: _,
                align: _,
            } => {
                sink.u8(1);
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                sink.u8(u8::from(local));
                sink.u8(u8::from(tls));
            }
        }
    }
}

pub struct StreamDigest {
    lanes: [u64; 4],
    buf: [u8; BLOCK_BYTES],
    filled: usize,
    total: u64,
}

impl Default for StreamDigest {
    fn default() -> StreamDigest {
        StreamDigest::new()
    }
}

impl StreamDigest {
    pub fn new() -> StreamDigest {
        StreamDigest {
            lanes: [SECRET[0], SECRET[1] ^ SECRET[4], SECRET[2], SECRET[3] ^ SECRET[4]],
            buf: [0u8; BLOCK_BYTES],
            filled: 0,
            total: 0,
        }
    }

    #[inline(always)]
    pub fn u8(&mut self, value: u8) {
        self.total += 1;
        self.buf[self.filled] = value;
        self.filled += 1;
        if self.filled == BLOCK_BYTES {
            absorb(&mut self.lanes, &self.buf);
            self.filled = 0;
        }
    }

    #[inline(always)]
    pub fn u16(&mut self, value: u16) {
        let bytes = value.to_le_bytes();
        if self.filled + 2 <= BLOCK_BYTES {
            self.total += 2;
            self.buf[self.filled..self.filled + 2].copy_from_slice(&bytes);
            self.filled += 2;
            if self.filled == BLOCK_BYTES {
                absorb(&mut self.lanes, &self.buf);
                self.filled = 0;
            }
        } else {
            self.write(&bytes);
        }
    }

    #[inline(always)]
    pub fn u32(&mut self, value: u32) {
        let bytes = value.to_le_bytes();
        if self.filled + 4 <= BLOCK_BYTES {
            self.total += 4;
            self.buf[self.filled..self.filled + 4].copy_from_slice(&bytes);
            self.filled += 4;
            if self.filled == BLOCK_BYTES {
                absorb(&mut self.lanes, &self.buf);
                self.filled = 0;
            }
        } else {
            self.write(&bytes);
        }
    }

    #[inline(always)]
    pub fn u64(&mut self, value: u64) {
        let bytes = value.to_le_bytes();
        if self.filled + 8 <= BLOCK_BYTES {
            self.total += 8;
            self.buf[self.filled..self.filled + 8].copy_from_slice(&bytes);
            self.filled += 8;
            if self.filled == BLOCK_BYTES {
                absorb(&mut self.lanes, &self.buf);
                self.filled = 0;
            }
        } else {
            self.write(&bytes);
        }
    }

    #[inline(always)]
    pub fn u128(&mut self, value: u128) {
        self.u64(value as u64);
        self.u64((value >> 64) as u64);
    }

    pub fn finish_key(mut self) -> Key {
        self.buf[self.filled..].fill(0);
        absorb(&mut self.lanes, &self.buf);
        let length = self.total;
        let low = mix(self.lanes[0] ^ SECRET[0] ^ length, self.lanes[1] ^ SECRET[1]);
        let high = mix(self.lanes[2] ^ SECRET[2], self.lanes[3] ^ SECRET[3] ^ length.rotate_left(32));
        Key([mix(low ^ SECRET[4], high ^ SECRET[0]), mix(high ^ SECRET[1], low ^ SECRET[2])])
    }
}

impl Hasher for StreamDigest {
    fn finish(&self) -> u64 {
        self.total
    }

    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.u8(i);
    }

    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.u16(i);
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.u32(i);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.u64(i);
    }

    #[inline(always)]
    fn write_u128(&mut self, i: u128) {
        self.u128(i);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.u64(i as u64);
    }

    #[inline(always)]
    fn write_i8(&mut self, i: i8) {
        self.u8(i as u8);
    }

    #[inline(always)]
    fn write_i16(&mut self, i: i16) {
        self.u16(i as u16);
    }

    #[inline(always)]
    fn write_i32(&mut self, i: i32) {
        self.u32(i as u32);
    }

    #[inline(always)]
    fn write_i64(&mut self, i: i64) {
        self.u64(i as u64);
    }

    fn write(&mut self, mut bytes: &[u8]) {
        self.total += bytes.len() as u64;
        if self.filled > 0 {
            let take = (BLOCK_BYTES - self.filled).min(bytes.len());
            self.buf[self.filled..self.filled + take].copy_from_slice(&bytes[..take]);
            self.filled += take;
            bytes = &bytes[take..];
            if self.filled == BLOCK_BYTES {
                absorb(&mut self.lanes, &self.buf);
                self.filled = 0;
            }
        }
        let (blocks, rest) = bytes.as_chunks::<BLOCK_BYTES>();
        for block in blocks {
            absorb(&mut self.lanes, block);
        }
        if !rest.is_empty() {
            self.buf[..rest.len()].copy_from_slice(rest);
            self.filled = rest.len();
        }
    }
}

pub struct Keyer {
    refs: Vec<SymbolRef>,
    addr_taken: Vec<bool>,
    slots: Vec<u32>,
    stamps: Vec<u32>,
    stamp: u32,
    funcs: usize,
    block_slots: Vec<u32>,
    block_stamps: Vec<u32>,
    val_slots: Vec<u32>,
    val_stamps: Vec<u32>,
    body_stamp: u32,
}

impl Default for Keyer {
    fn default() -> Keyer {
        Keyer::new()
    }
}

impl Keyer {
    pub fn new() -> Keyer {
        Keyer {
            refs: Vec::with_capacity(32),
            addr_taken: Vec::with_capacity(32),
            slots: Vec::new(),
            stamps: Vec::new(),
            stamp: 0,
            funcs: 0,
            block_slots: Vec::with_capacity(64),
            block_stamps: Vec::with_capacity(64),
            val_slots: Vec::with_capacity(256),
            val_stamps: Vec::with_capacity(256),
            body_stamp: 0,
        }
    }

    pub fn refs(&self) -> &[SymbolRef] {
        &self.refs
    }

    pub fn addr_taken(&self) -> &[bool] {
        &self.addr_taken
    }

    pub fn ref_index(&self, target: SymbolRef) -> Option<u32> {
        let slot = self.slot(target);
        if slot < self.stamps.len() && self.stamps[slot] == self.stamp {
            Some(self.slots[slot])
        } else {
            None
        }
    }

    #[inline(always)]
    fn slot(&self, target: SymbolRef) -> usize {
        match target {
            SymbolRef::Func(func) => func.index(),
            SymbolRef::Data(data) => self.funcs + data.index(),
        }
    }

    #[inline(always)]
    fn reference(&mut self, target: SymbolRef) -> u32 {
        let slot = self.slot(target);
        if self.stamps[slot] == self.stamp {
            return self.slots[slot];
        }
        let index = u32::try_from(self.refs.len()).expect("references fit u32");
        self.stamps[slot] = self.stamp;
        self.slots[slot] = index;
        self.refs.push(target);
        self.addr_taken.push(false);
        index
    }

    fn begin(&mut self, func_count: usize, data_count: usize, body: &Body) {
        let symbols = func_count + data_count;
        self.funcs = func_count;
        if self.stamps.len() < symbols {
            self.stamps.resize(symbols, 0);
            self.slots.resize(symbols, 0);
        }
        if self.stamp == u32::MAX {
            self.stamps.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        self.refs.clear();
        self.addr_taken.clear();

        if self.body_stamp == u32::MAX {
            self.block_stamps.fill(0);
            self.val_stamps.fill(0);
            self.body_stamp = 1;
        } else {
            self.body_stamp += 1;
        }
        if self.block_slots.len() < body.blocks.len() {
            self.block_slots.resize(body.blocks.len(), 0);
            self.block_stamps.resize(body.blocks.len(), 0);
        }
        if self.val_slots.len() < body.values.len() {
            self.val_slots.resize(body.values.len(), 0);
            self.val_stamps.resize(body.values.len(), 0);
        }
    }

    #[inline(always)]
    fn reference_addr_taken(&mut self, target: SymbolRef) -> u32 {
        let index = self.reference(target);
        self.addr_taken[index as usize] = true;
        index
    }

    #[inline(always)]
    fn canon_val(&self, body: &Body, value: Value) -> u32 {
        let resolved = body.resolve(value);
        let idx = resolved.index();
        if idx < self.val_stamps.len() && self.val_stamps[idx] == self.body_stamp {
            self.val_slots[idx]
        } else {
            u32::MAX
        }
    }

    #[inline(always)]
    fn canon_block(&self, block: Block) -> u32 {
        let idx = block.index();
        if idx < self.block_stamps.len() && self.block_stamps[idx] == self.body_stamp {
            self.block_slots[idx]
        } else {
            u32::MAX
        }
    }

    #[inline(always)]
    fn hash_val(&self, body: &Body, value: Value, sink: &mut StreamDigest) {
        sink.u32(self.canon_val(body, value));
    }

    #[inline(always)]
    fn hash_val_list(&self, body: &Body, list: ValueList, sink: &mut StreamDigest) {
        let vals = body.list(list);
        sink.u32(vals.len() as u32);
        for &v in vals {
            sink.u32(self.canon_val(body, v));
        }
    }

    #[inline(always)]
    fn hash_block_call(&self, body: &Body, call: BlockCall, sink: &mut StreamDigest) {
        let data = body.block_call(call);
        sink.u32(self.canon_block(data.block));
        self.hash_val_list(body, data.args, sink);
    }

    fn hash_sig_id(&mut self, sigs: &[Signature], sig: SigId, sink: &mut StreamDigest) {
        sigs[sig.index()].hash(sink);
    }

    fn hash_callee(&mut self, sigs: &[Signature], callee: Callee, sink: &mut StreamDigest) {
        match callee {
            Callee::Direct(target) => {
                sink.u8(0);
                let index = self.reference(SymbolRef::Func(target));
                sink.u32(index);
            }
            Callee::Indirect(sig) => {
                sink.u8(1);
                self.hash_sig_id(sigs, sig, sink);
            }
        }
    }

    pub fn body_hash(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        self.body_hash_parts(&module.funcs, module.datas.len(), &module.sigs, func, context)
    }

    pub fn body_hash_parts(
        &mut self,
        funcs: &[nanorust_ir::Function],
        data_count: usize,
        sigs: &[Signature],
        func: FuncId,
        context: &KeyContext,
    ) -> Key {
        let function = &funcs[func.index()];
        let body = function.body.as_ref().expect("keyed functions have a body");
        self.begin(funcs.len(), data_count, body);

        let bstamp = self.body_stamp;
        let mut next_val = 0u32;
        for (block_ord, &block) in body.layout.iter().enumerate() {
            let bidx = block.index();
            self.block_stamps[bidx] = bstamp;
            self.block_slots[bidx] = block_ord as u32;
            let data = &body.blocks[bidx];
            for &param in &data.params {
                let pidx = param.index();
                self.val_stamps[pidx] = bstamp;
                self.val_slots[pidx] = next_val;
                next_val += 1;
            }
            for &inst in &data.insts {
                for &res in body.inst_results(inst) {
                    let ridx = res.index();
                    self.val_stamps[ridx] = bstamp;
                    self.val_slots[ridx] = next_val;
                    next_val += 1;
                }
            }
        }

        let ignore_imm = armed(Canary::FncacheIgnoresImmediates);
        let mut sink = StreamDigest::new();
        sink.u32(KEY_SCHEMA);
        context.target.hash(&mut sink);
        context.opt.hash(&mut sink);
        sink.write(&context.salt);
        function.sig.hash(&mut sink);
        sink.u64(function.target_features);
        sink.u8(u8::from(function.cold));
        sink.u8(u8::from(body.blocks.len() > 1));
        sink.u32(body.slots.len() as u32);
        for slot in &body.slots {
            sink.u32(slot.size);
            sink.u32(slot.align);
        }
        sink.u32(body.layout.len() as u32);

        for &block in &body.layout {
            let data = &body.blocks[block.index()];
            sink.u8((u8::from(data.cold)) | (u8::from(data.catch) << 1));
            sink.u32(data.params.len() as u32);
            for &param in &data.params {
                sink.u8(body.values[param.index()].ty as u8);
            }
            sink.u32(data.insts.len() as u32);
            for &inst in &data.insts {
                let results = body.inst_results(inst);
                sink.u32(results.len() as u32);
                for &res in results {
                    sink.u8(body.values[res.index()].ty as u8);
                }
                match body.insts[inst.index()] {
                    InstData::Iconst { ty, imm } => {
                        sink.u8(0);
                        sink.u8(ty as u8);
                        if ignore_imm {
                            sink.u128(0);
                        } else {
                            sink.u128(imm);
                        }
                    }
                    InstData::Fconst { ty, bits } => {
                        sink.u8(1);
                        sink.u8(ty as u8);
                        sink.u64(bits);
                    }
                    InstData::Unary { op, arg } => {
                        sink.u8(3);
                        sink.u8(op as u8);
                        self.hash_val(body, arg, &mut sink);
                    }
                    InstData::Binary { op, args } => {
                        sink.u8(4);
                        sink.u8(op as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Overflow { op, args } => {
                        sink.u8(5);
                        sink.u8(op as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Icmp { cond, args } => {
                        sink.u8(6);
                        sink.u8(cond as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Fcmp { cond, args } => {
                        sink.u8(7);
                        sink.u8(cond as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Select { args } => {
                        sink.u8(8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        self.hash_val(body, args[2], &mut sink);
                    }
                    InstData::Cast { op, to, arg } => {
                        sink.u8(9);
                        sink.u8(op as u8);
                        sink.u8(to as u8);
                        self.hash_val(body, arg, &mut sink);
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        sink.u8(10);
                        sink.u8(ty as u8);
                        sink.u8(flags.align_log2);
                        sink.u8(u8::from(flags.volatile));
                        sink.u32(offset as u32);
                        self.hash_val(body, addr, &mut sink);
                    }
                    InstData::Store { flags, offset, args } => {
                        sink.u8(11);
                        sink.u8(flags.align_log2);
                        sink.u8(u8::from(flags.volatile));
                        sink.u32(offset as u32);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Memcpy { args } => {
                        sink.u8(12);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        self.hash_val(body, args[2], &mut sink);
                    }
                    InstData::Memmove { args } => {
                        sink.u8(13);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        self.hash_val(body, args[2], &mut sink);
                    }
                    InstData::Memset { args } => {
                        sink.u8(14);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        self.hash_val(body, args[2], &mut sink);
                    }
                    InstData::StackAddr { slot, offset } => {
                        sink.u8(15);
                        sink.u32(slot.0);
                        sink.u32(offset as u32);
                    }
                    InstData::FuncAddr { func: target } => {
                        sink.u8(16);
                        let index = self.reference_addr_taken(SymbolRef::Func(target));
                        sink.u32(index);
                    }
                    InstData::DataAddr { data, offset } => {
                        sink.u8(17);
                        let index = self.reference(SymbolRef::Data(data));
                        sink.u32(index);
                        sink.u32(offset as u32);
                    }
                    InstData::TlsAddr { data } => {
                        sink.u8(18);
                        let index = self.reference(SymbolRef::Data(data));
                        sink.u32(index);
                    }
                    InstData::Call { callee, args } => {
                        sink.u8(19);
                        self.hash_callee(sigs, callee, &mut sink);
                        self.hash_val_list(body, args, &mut sink);
                    }
                    InstData::AtomicLoad { ty, order, addr } => {
                        sink.u8(20);
                        sink.u8(ty as u8);
                        sink.u8(order as u8);
                        self.hash_val(body, addr, &mut sink);
                    }
                    InstData::AtomicStore { order, args } => {
                        sink.u8(21);
                        sink.u8(order as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::AtomicRmw { ty, op, order, args } => {
                        sink.u8(22);
                        sink.u8(ty as u8);
                        sink.u8(op as u8);
                        sink.u8(order as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::AtomicCas {
                        ty,
                        success,
                        failure,
                        args,
                    } => {
                        sink.u8(23);
                        sink.u8(ty as u8);
                        sink.u8(success as u8);
                        sink.u8(failure as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        self.hash_val(body, args[2], &mut sink);
                    }
                    InstData::Fence { order } => {
                        sink.u8(24);
                        sink.u8(order as u8);
                    }
                    InstData::Jump { dest } => {
                        sink.u8(25);
                        self.hash_block_call(body, dest, &mut sink);
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        sink.u8(26);
                        self.hash_val(body, cond, &mut sink);
                        self.hash_block_call(body, then_dest, &mut sink);
                        self.hash_block_call(body, else_dest, &mut sink);
                    }
                    InstData::Switch { arg, table } => {
                        sink.u8(27);
                        self.hash_val(body, arg, &mut sink);
                        let jt = &body.jump_tables[table.index()];
                        self.hash_block_call(body, jt.default, &mut sink);
                        sink.u32(jt.cases.len() as u32);
                        for &(case_val, call) in &jt.cases {
                            sink.u128(case_val);
                            self.hash_block_call(body, call, &mut sink);
                        }
                    }
                    InstData::Return { args } => {
                        sink.u8(28);
                        self.hash_val_list(body, args, &mut sink);
                    }
                    InstData::Unreachable => {
                        sink.u8(29);
                    }
                    InstData::Trap => {
                        sink.u8(30);
                    }
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    } => {
                        sink.u8(31);
                        self.hash_callee(sigs, callee, &mut sink);
                        self.hash_val_list(body, args, &mut sink);
                        self.hash_block_call(body, normal, &mut sink);
                        self.hash_block_call(body, cleanup, &mut sink);
                    }
                    InstData::Vector { op, lanes, args } => {
                        sink.u8(32);
                        sink.u8(op as u8);
                        sink.u8(lanes as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::VectorShift { op, lanes, args } => {
                        sink.u8(33);
                        sink.u8(op as u8);
                        sink.u8(lanes as u8);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Splat { lanes, arg } => {
                        sink.u8(34);
                        sink.u8(lanes as u8);
                        self.hash_val(body, arg, &mut sink);
                    }
                    InstData::ExtractLane { lanes, lane, arg } => {
                        sink.u8(35);
                        sink.u8(lanes as u8);
                        sink.u8(lane);
                        self.hash_val(body, arg, &mut sink);
                    }
                    InstData::InsertLane { lanes, lane, args } => {
                        sink.u8(36);
                        sink.u8(lanes as u8);
                        sink.u8(lane);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                    }
                    InstData::Shuffle { args, mask } => {
                        sink.u8(37);
                        self.hash_val(body, args[0], &mut sink);
                        self.hash_val(body, args[1], &mut sink);
                        sink.write(&body.shuffles[mask as usize]);
                    }
                    InstData::Movemask { lanes, arg } => {
                        sink.u8(38);
                        sink.u8(lanes as u8);
                        self.hash_val(body, arg, &mut sink);
                    }
                    InstData::X86 { op, imm, args } => {
                        sink.u8(39);
                        sink.u8(op as u8);
                        sink.u8(imm);
                        self.hash_val_list(body, args, &mut sink);
                    }
                    InstData::Arm { op, args } => {
                        sink.u8(40);
                        sink.u8(op as u8);
                        self.hash_val_list(body, args, &mut sink);
                    }
                }
            }
        }
        sink.finish_key()
    }

    pub fn finish<'a>(&self, body_hash: Key, decls: impl ExactSizeIterator<Item = Decl<'a>>) -> Key {
        let mut sink = StreamDigest::new();
        sink.write(&body_hash.to_bytes());
        sink.u64(decls.len() as u64);
        if !armed(Canary::FncacheIgnoresCalleeDecl) {
            for decl in decls {
                decl.hash(&mut sink);
            }
        }
        sink.finish_key()
    }

    pub fn key(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        let body = self.body_hash(module, func, context);
        self.finish(
            body,
            self.refs.iter().zip(self.addr_taken.iter()).map(|(target, taken)| match *target {
                SymbolRef::Func(func) => {
                    let function = module.func(func);
                    Decl::Func {
                        sig: &function.sig,
                        linkage: function.linkage,
                        visibility: function.visibility,
                        defined: *taken && function.body.is_some(),
                        cold: function.cold,
                    }
                }
                SymbolRef::Data(data) => Decl::of(module, SymbolRef::Data(data)),
            }),
        )
    }
}

#[inline(always)]
fn mix(a: u64, b: u64) -> u64 {
    let product = u128::from(a) * u128::from(b);
    (product as u64) ^ ((product >> 64) as u64)
}

#[inline(always)]
fn word(block: &[u8; BLOCK_BYTES], at: usize) -> u64 {
    u64::from_le_bytes(block[at..at + 8].try_into().expect("eight bytes"))
}

#[inline(always)]
fn absorb(lanes: &mut [u64; 4], block: &[u8; BLOCK_BYTES]) {
    lanes[0] = mix(word(block, 0) ^ SECRET[1], word(block, 8) ^ lanes[0]);
    lanes[1] = mix(word(block, 16) ^ SECRET[2], word(block, 24) ^ lanes[1]);
    lanes[2] = mix(word(block, 0) ^ SECRET[3], word(block, 24) ^ lanes[2]);
    lanes[3] = mix(word(block, 16) ^ SECRET[4], word(block, 8) ^ lanes[3]);
}

pub fn digest(bytes: &[u8]) -> Key {
    let mut lanes = [SECRET[0], SECRET[1] ^ SECRET[4], SECRET[2], SECRET[3] ^ SECRET[4]];
    let (blocks, rest) = bytes.as_chunks::<BLOCK_BYTES>();
    for block in blocks {
        absorb(&mut lanes, block);
    }
    let mut tail = [0u8; BLOCK_BYTES];
    tail[..rest.len()].copy_from_slice(rest);
    absorb(&mut lanes, &tail);
    let length = bytes.len() as u64;
    let low = mix(lanes[0] ^ SECRET[0] ^ length, lanes[1] ^ SECRET[1]);
    let high = mix(lanes[2] ^ SECRET[2], lanes[3] ^ SECRET[3] ^ length.rotate_left(32));
    Key([mix(low ^ SECRET[4], high ^ SECRET[0]), mix(high ^ SECRET[1], low ^ SECRET[2])])
}
