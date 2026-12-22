use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{
    Block, BlockCall, Body, Callee, DataId, DataInit, FuncId, InstData, Linkage, Module, ParamKind, Signature, SymbolRef, Value, ValueDef,
    ValueList, Visibility,
};
use nanorust_sim_core::{Canary, armed};
use std::hash::{Hash, Hasher};

pub const KEY_SCHEMA: u32 = 9;
pub const SALT_BYTES: usize = 32;
const SECRET: [u64; 5] = [
    0xa076_1d64_78bd_642f,
    0xe703_7ed1_a0b4_28db,
    0x8ebc_6af0_9c88_c6e3,
    0x5899_65cc_7537_4cc3,
    0x1d8e_4e27_c47d_124f,
];
const BLOCK_BYTES: usize = 32;
const LOCATION_DATA_BYTES: usize = 24;
const LOCATION_FILE_LEN_MIN_BYTES: usize = 4;
const LOCATION_FILE_LEN_MAX_BYTES: usize = 4096;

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

    pub fn location_field_offsets(module: &Module, data_id: DataId) -> Option<(usize, usize)> {
        let data = module.datas.get(data_id)?;
        if data.mutable || data.tls || data.align < 4 {
            return None;
        }
        let Some(DataInit::Bytes { bytes, relocs }) = &data.init else {
            return None;
        };
        if bytes.len() != LOCATION_DATA_BYTES || relocs.len() != 1 {
            return None;
        }
        let reloc = &relocs[0];
        let (ptr_off, len_off, line_off, col_off) = match reloc.offset {
            0 => (0usize, 8usize, 16usize, 20usize),
            8 => (8usize, 16usize, 0usize, 4usize),
            _ => return None,
        };
        if bytes[ptr_off..ptr_off + 8] != [0u8; 8] {
            return None;
        }
        let SymbolRef::Data(file_id) = reloc.target else {
            return None;
        };
        let start = usize::try_from(reloc.addend).ok()?;
        let file_data = module.datas.get(file_id)?;
        if file_data.mutable || file_data.tls {
            return None;
        }
        let Some(DataInit::Bytes {
            bytes: file_bytes,
            relocs: file_relocs,
        }) = &file_data.init
        else {
            return None;
        };
        if !file_relocs.is_empty() {
            return None;
        }
        let file_len = u64::from_le_bytes(bytes[len_off..len_off + 8].try_into().ok()?) as usize;
        if !(LOCATION_FILE_LEN_MIN_BYTES..=LOCATION_FILE_LEN_MAX_BYTES).contains(&file_len) {
            return None;
        }
        let end = start.checked_add(file_len)?;
        let exact_or_nul = end == file_bytes.len() || (end + 1 == file_bytes.len() && file_bytes[end] == 0);
        if !exact_or_nul {
            return None;
        }
        let path_bytes = &file_bytes[start..end];
        if path_bytes.iter().any(|&b| b < 0x20 || b == 0x7f) {
            return None;
        }
        let path = std::str::from_utf8(path_bytes).ok()?;
        if !path.ends_with(".rs") {
            return None;
        }
        let (line, col) = Key::read_location_line_col(bytes, line_off, col_off)?;
        if line == 0 || col == 0 {
            return None;
        }
        Some((line_off, col_off))
    }

    pub fn read_location_line_col(bytes: &[u8], line_off: usize, col_off: usize) -> Option<(u32, u32)> {
        let line_slice = bytes.get(line_off..line_off.checked_add(4)?)?;
        let col_slice = bytes.get(col_off..col_off.checked_add(4)?)?;
        let line = u32::from_le_bytes([line_slice[0], line_slice[1], line_slice[2], line_slice[3]]);
        let col = u32::from_le_bytes([col_slice[0], col_slice[1], col_slice[2], col_slice[3]]);
        Some((line, col))
    }

    pub fn patch_location_bytes(bytes: &mut [u8], line_off: usize, col_off: usize, line: u32, col: u32) -> bool {
        let Some(line_end) = line_off.checked_add(4) else {
            return false;
        };
        let Some(col_end) = col_off.checked_add(4) else {
            return false;
        };
        if line_end > bytes.len() || col_end > bytes.len() {
            return false;
        }
        bytes[line_off..line_end].copy_from_slice(&line.to_le_bytes());
        bytes[col_off..col_end].copy_from_slice(&col.to_le_bytes());
        true
    }

    pub fn restore_location_rodata(canonical: &[u8], line_off: usize, col_off: usize, live_line: u32, live_col: u32) -> Option<Vec<u8>> {
        let mut restored = canonical.to_vec();
        if !Key::patch_location_bytes(&mut restored, line_off, col_off, live_line, live_col) {
            return None;
        }
        Some(restored)
    }

    pub fn hash_data_normalized(module: &Module, data_id: DataId) -> Option<(Key, Option<(usize, usize)>)> {
        let data = module.datas.get(data_id)?;
        if data.mutable || data.tls {
            return None;
        }
        let Some(DataInit::Bytes { bytes, .. }) = &data.init else {
            return None;
        };
        if let Some((line_off, col_off)) = Key::location_field_offsets(module, data_id) {
            let mut canonical = [0u8; 3 + LOCATION_DATA_BYTES];
            canonical[0] = b'L';
            canonical[1] = line_off as u8;
            canonical[2] = col_off as u8;
            canonical[3..].copy_from_slice(bytes);
            canonical[3 + line_off..3 + line_off + 4].fill(0);
            canonical[3 + col_off..3 + col_off + 4].fill(0);
            return Some((digest(&canonical), Some((line_off, col_off))));
        }
        Some((digest(bytes), None))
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

    #[inline]
    fn hash(&self, sink: &mut StreamDigest) {
        match *self {
            Decl::Func {
                sig,
                linkage,
                visibility,
                defined,
                cold,
            } => {
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                sink.push_u64((u64::from(local) << 8) | (u64::from(cold) << 16));
                hash_sig(sig, sink);
            }
            Decl::Data {
                linkage,
                visibility,
                defined,
                tls,
                mutable: _,
                align,
            } => {
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                sink.push_u64(1 | (u64::from(local) << 8) | (u64::from(tls) << 16) | (u64::from(align.min(16)) << 24));
            }
        }
    }
}

#[inline]
fn hash_sig(sig: &Signature, sink: &mut StreamDigest) {
    let variadic = sig.variadic.unwrap_or(u32::MAX);
    sink.push_u64(
        (sig.call_conv as u64) | ((sig.params.len() as u64) << 8) | ((sig.returns.len() as u64) << 20) | (u64::from(variadic) << 32),
    );
    for param in &sig.params {
        match param.kind {
            ParamKind::Plain => sink.push_u64(param.ty as u64),
            ParamKind::Zext => sink.push_u64((param.ty as u64) | (1 << 8)),
            ParamKind::Sext => sink.push_u64((param.ty as u64) | (2 << 8)),
            ParamKind::Sret => sink.push_u64((param.ty as u64) | (3 << 8)),
            ParamKind::NoAlias { bytes } => sink.push_u64((param.ty as u64) | (4 << 8) | (u64::from(bytes) << 16)),
            ParamKind::Vector => sink.push_u64((param.ty as u64) | (5 << 8)),
            ParamKind::ByVal { size, align } => {
                sink.push_u64((param.ty as u64) | (6 << 8) | (u64::from(size) << 16));
                sink.push_u64(u64::from(align));
            }
        }
    }
    for ret in &sig.returns {
        match ret.kind {
            ParamKind::Plain => sink.push_u64(ret.ty as u64),
            ParamKind::Zext => sink.push_u64((ret.ty as u64) | (1 << 8)),
            ParamKind::Sext => sink.push_u64((ret.ty as u64) | (2 << 8)),
            ParamKind::Sret => sink.push_u64((ret.ty as u64) | (3 << 8)),
            ParamKind::NoAlias { bytes } => sink.push_u64((ret.ty as u64) | (4 << 8) | (u64::from(bytes) << 16)),
            ParamKind::Vector => sink.push_u64((ret.ty as u64) | (5 << 8)),
            ParamKind::ByVal { size, align } => {
                sink.push_u64((ret.ty as u64) | (6 << 8) | (u64::from(size) << 16));
                sink.push_u64(u64::from(align));
            }
        }
    }
}

#[derive(Clone, Copy)]
pub struct StreamDigest {
    lanes: [u64; 4],
    words: [u64; 4],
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
            words: [0u64; 4],
            filled: 0,
            total: 0,
        }
    }

    #[inline(always)]
    pub fn push_u64(&mut self, value: u64) {
        self.total += 8;
        self.words[self.filled] = value;
        self.filled += 1;
        if self.filled == 4 {
            absorb_words(&mut self.lanes, &self.words);
            self.filled = 0;
        }
    }

    #[inline(always)]
    pub fn u8(&mut self, value: u8) {
        self.push_u64(u64::from(value));
    }

    #[inline(always)]
    pub fn u16(&mut self, value: u16) {
        self.push_u64(u64::from(value));
    }

    #[inline(always)]
    pub fn u32(&mut self, value: u32) {
        self.push_u64(u64::from(value));
    }

    #[inline(always)]
    pub fn u64(&mut self, value: u64) {
        self.push_u64(value);
    }

    #[inline(always)]
    pub fn u128(&mut self, value: u128) {
        self.push_u64(value as u64);
        self.push_u64((value >> 64) as u64);
    }

    pub fn finish_key(mut self) -> Key {
        if self.filled > 0 {
            self.words[self.filled..].fill(0);
            absorb_words(&mut self.lanes, &self.words);
        }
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
        self.push_u64(u64::from(i));
    }

    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.push_u64(u64::from(i));
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.push_u64(u64::from(i));
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.push_u64(i);
    }

    #[inline(always)]
    fn write_u128(&mut self, i: u128) {
        self.u128(i);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.push_u64(i as u64);
    }

    #[inline(always)]
    fn write_i8(&mut self, i: i8) {
        self.push_u64(u64::from(i as u8));
    }

    #[inline(always)]
    fn write_i16(&mut self, i: i16) {
        self.push_u64(u64::from(i as u16));
    }

    #[inline(always)]
    fn write_i32(&mut self, i: i32) {
        self.push_u64(u64::from(i as u32));
    }

    #[inline(always)]
    fn write_i64(&mut self, i: i64) {
        self.push_u64(i as u64);
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.push_u64(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rest.len()].copy_from_slice(rest);
            self.push_u64(u64::from_le_bytes(tail) ^ ((rest.len() as u64) << 56));
        }
    }
}

struct RefTable {
    refs: Vec<SymbolRef>,
    addr_taken: Vec<bool>,
    slots: Vec<u32>,
    stamps: Vec<u32>,
    stamp: u32,
    funcs: usize,
}

impl RefTable {
    fn new() -> RefTable {
        RefTable {
            refs: Vec::with_capacity(32),
            addr_taken: Vec::with_capacity(32),
            slots: Vec::new(),
            stamps: Vec::new(),
            stamp: 0,
            funcs: 0,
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

    #[inline(always)]
    fn reference_addr_taken(&mut self, target: SymbolRef) -> u32 {
        let index = self.reference(target);
        self.addr_taken[index as usize] = true;
        index
    }

    #[inline]
    fn hash_callee(&mut self, sigs: &[Signature], callee: Callee, sink: &mut StreamDigest) {
        match callee {
            Callee::Direct(target) => {
                let index = self.reference(SymbolRef::Func(target));
                sink.push_u64(u64::from(index) << 32);
            }
            Callee::Indirect(sig) => {
                sink.push_u64(1);
                hash_sig(&sigs[sig.index()], sink);
            }
        }
    }
}

#[inline(always)]
fn canon_val_raw(body: &Body, val_map: &[u64], body_stamp: u32, no_aliases: bool, value: Value) -> u32 {
    let idx = value.index();
    let resolved_idx = if no_aliases || !matches!(body.values[Value::new(idx)].def, ValueDef::Alias(_)) {
        idx
    } else {
        body.resolve(value).index()
    };
    let entry = val_map[resolved_idx];
    if (entry >> 32) as u32 == body_stamp {
        entry as u32
    } else {
        u32::MAX
    }
}

#[inline(always)]
fn canon_block_raw(block_map: &[u64], body_stamp: u32, block: Block) -> u32 {
    let entry = block_map[block.index()];
    if (entry >> 32) as u32 == body_stamp {
        entry as u32
    } else {
        u32::MAX
    }
}

#[inline(always)]
fn hash_val_list_raw(body: &Body, val_map: &[u64], body_stamp: u32, no_aliases: bool, list: ValueList, sink: &mut StreamDigest) {
    let vals = body.list(list);
    let len = vals.len();
    if len == 0 {
        sink.push_u64(0);
        return;
    }
    if len == 1 {
        sink.push_u64(1 | (u64::from(canon_val_raw(body, val_map, body_stamp, no_aliases, vals[0])) << 32));
        return;
    }
    sink.push_u64(len as u64);
    let mut i = 0usize;
    while i + 1 < len {
        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i]);
        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i + 1]);
        sink.push_u64(u64::from(a) | (u64::from(b) << 32));
        i += 2;
    }
    if i < len {
        sink.push_u64(u64::from(canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i])));
    }
}

#[inline(always)]
fn hash_block_call_raw(
    body: &Body,
    val_map: &[u64],
    block_map: &[u64],
    body_stamp: u32,
    no_aliases: bool,
    call: BlockCall,
    sink: &mut StreamDigest,
) {
    let data = body.block_call(call);
    let vals = body.list(data.args);
    let blk = canon_block_raw(block_map, body_stamp, data.block);
    sink.push_u64(u64::from(blk) | ((vals.len() as u64) << 32));
    let mut i = 0usize;
    while i + 1 < vals.len() {
        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i]);
        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i + 1]);
        sink.push_u64(u64::from(a) | (u64::from(b) << 32));
        i += 2;
    }
    if i < vals.len() {
        sink.push_u64(u64::from(canon_val_raw(body, val_map, body_stamp, no_aliases, vals[i])));
    }
}

static KEYER_POOL: std::sync::Mutex<Vec<Keyer>> = std::sync::Mutex::new(Vec::new());

pub fn with_pooled_keyer<R>(f: impl FnOnce(&mut Keyer) -> R) -> R {
    let mut keyer = KEYER_POOL.lock().ok().and_then(|mut pool| pool.pop()).unwrap_or_default();
    let out = f(&mut keyer);
    if let Ok(mut pool) = KEYER_POOL.lock()
        && pool.len() < 8
    {
        pool.push(keyer);
    }
    out
}

pub struct Keyer {
    refs: RefTable,
    block_map: Vec<u64>,
    val_map: Vec<u64>,
    body_stamp: u32,
    cached_context: Option<KeyContext>,
    cached_context_digest: StreamDigest,
}

impl Default for Keyer {
    fn default() -> Keyer {
        Keyer::new()
    }
}

impl Keyer {
    pub fn new() -> Keyer {
        Keyer {
            refs: RefTable::new(),
            block_map: Vec::with_capacity(64),
            val_map: Vec::with_capacity(256),
            body_stamp: 0,
            cached_context: None,
            cached_context_digest: StreamDigest::new(),
        }
    }

    #[inline]
    fn context_digest(&mut self, context: &KeyContext) -> StreamDigest {
        if self.cached_context.as_ref() == Some(context) {
            return self.cached_context_digest;
        }
        let mut sink = StreamDigest::new();
        sink.push_u64(u64::from(KEY_SCHEMA) | ((context.target as u64) << 32) | ((context.opt as u64) << 40));
        sink.write(&context.salt);
        self.cached_context = Some(*context);
        self.cached_context_digest = sink;
        sink
    }

    pub fn refs(&self) -> &[SymbolRef] {
        &self.refs.refs
    }

    pub fn addr_taken(&self) -> &[bool] {
        &self.refs.addr_taken
    }

    pub fn ref_index(&self, target: SymbolRef) -> Option<u32> {
        let slot = self.refs.slot(target);
        if slot < self.refs.stamps.len() && self.refs.stamps[slot] == self.refs.stamp {
            Some(self.refs.slots[slot])
        } else {
            None
        }
    }

    fn begin(&mut self, func_count: usize, data_count: usize, body: &Body) {
        let symbols = func_count + data_count;
        self.refs.funcs = func_count;
        if self.refs.stamps.len() < symbols {
            self.refs.stamps.resize(symbols, 0);
            self.refs.slots.resize(symbols, 0);
        }
        if self.refs.stamp == u32::MAX {
            self.refs.stamps.fill(0);
            self.refs.stamp = 1;
        } else {
            self.refs.stamp += 1;
        }
        self.refs.refs.clear();
        self.refs.addr_taken.clear();

        if self.body_stamp == u32::MAX {
            self.block_map.fill(0);
            self.val_map.fill(0);
            self.body_stamp = 1;
        } else {
            self.body_stamp += 1;
        }
        if self.block_map.len() < body.blocks.len() {
            self.block_map.resize(body.blocks.len(), 0);
        }
        if self.val_map.len() < body.values.len() {
            self.val_map.resize(body.values.len(), 0);
        }
    }

    pub fn body_hash(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        self.body_hash_parts(&module.funcs.raw, module.datas.len(), &module.sigs.raw, func, context)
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

        let bstamp_hi = u64::from(self.body_stamp) << 32;
        let mut next_val = 0u32;
        for (block_ord, &block) in body.layout.iter().enumerate() {
            let bidx = block.index();
            self.block_map[bidx] = bstamp_hi | (block_ord as u64);
            let data = &body.blocks[Block::new(bidx)];
            for &param in &data.params {
                self.val_map[param.index()] = bstamp_hi | u64::from(next_val);
                next_val += 1;
            }
            for &inst in &data.insts {
                for &res in body.inst_results(inst) {
                    self.val_map[res.index()] = bstamp_hi | u64::from(next_val);
                    next_val += 1;
                }
            }
        }
        let no_aliases = next_val as usize == body.values.len();
        let body_stamp = self.body_stamp;

        let ignore_imm = armed(Canary::FncacheIgnoresImmediates);
        let mut sink = self.context_digest(context);
        let val_map = &self.val_map[..];
        let block_map = &self.block_map[..];
        let refs = &mut self.refs;
        hash_sig(&function.sig, &mut sink);
        sink.push_u64(function.target_features);
        sink.push_u64(
            u64::from(function.cold)
                | (u64::from(body.blocks.len() > 1) << 1)
                | ((body.slots.len() as u64) << 8)
                | ((body.layout.len() as u64) << 32),
        );
        for slot in &body.slots {
            sink.push_u64(u64::from(slot.size) | (u64::from(slot.align) << 32));
        }

        for &block in &body.layout {
            let data = &body.blocks[block];
            sink.push_u64(
                u64::from(data.cold) | (u64::from(data.catch) << 1) | ((data.params.len() as u64) << 8) | ((data.insts.len() as u64) << 32),
            );
            let mut pi = 0usize;
            while pi < data.params.len() {
                let mut packed = 0u64;
                let end = (pi + 8).min(data.params.len());
                for j in pi..end {
                    packed |= u64::from(body.values[data.params[j]].ty as u8) << ((j - pi) * 8);
                }
                sink.push_u64(packed);
                pi = end;
            }
            for &inst in &data.insts {
                let results = body.inst_results(inst);
                let res_hdr: u64 = match results.len() {
                    0 => 0,
                    1 => 1 | (u64::from(body.values[results[0]].ty as u8) << 2),
                    n => {
                        sink.push_u64(2 | ((n as u64) << 2));
                        for &res in results {
                            sink.push_u64(u64::from(body.values[res].ty as u8));
                        }
                        3
                    }
                };
                match body.insts[inst] {
                    InstData::Iconst { ty, imm } => {
                        let hi = if ignore_imm { 0 } else { (imm >> 64) as u64 };
                        let lo = if ignore_imm { 0 } else { imm as u64 };
                        let has_hi = u64::from(hi != 0);
                        sink.push_u64(res_hdr | ((ty as u64) << 16) | (has_hi << 24));
                        sink.push_u64(lo);
                        if hi != 0 {
                            sink.push_u64(hi);
                        }
                    }
                    InstData::Fconst { ty, bits } => {
                        sink.push_u64(res_hdr | (1 << 8) | ((ty as u64) << 16));
                        sink.push_u64(bits);
                    }
                    InstData::Unary { op, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (3 << 8) | ((op as u64) << 16) | (u64::from(a) << 32));
                    }
                    InstData::Binary { op, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (4 << 8) | ((op as u64) << 16) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Overflow { op, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (5 << 8) | ((op as u64) << 16) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Icmp { cond, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (6 << 8) | ((cond as u64) << 16) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Fcmp { cond, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (7 << 8) | ((cond as u64) << 16) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Select { args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, args[2]);
                        sink.push_u64(res_hdr | (8 << 8) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b) | (u64::from(c) << 32));
                    }
                    InstData::Cast { op, to, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (9 << 8) | ((op as u64) << 16) | ((to as u64) << 24) | (u64::from(a) << 32));
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, addr);
                        let fbits = u64::from(flags.align_log2) | (u64::from(flags.volatile) << 7);
                        sink.push_u64(res_hdr | (10 << 8) | ((ty as u64) << 16) | (fbits << 24) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(offset as u32));
                    }
                    InstData::Store { flags, offset, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let fbits = u64::from(flags.align_log2) | (u64::from(flags.volatile) << 7);
                        sink.push_u64(res_hdr | (11 << 8) | (fbits << 16) | (u64::from(offset as u32) << 32));
                        sink.push_u64(u64::from(a) | (u64::from(b) << 32));
                    }
                    InstData::Memcpy { args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, args[2]);
                        sink.push_u64(res_hdr | (12 << 8) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b) | (u64::from(c) << 32));
                    }
                    InstData::Memmove { args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, args[2]);
                        sink.push_u64(res_hdr | (13 << 8) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b) | (u64::from(c) << 32));
                    }
                    InstData::Memset { args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, args[2]);
                        sink.push_u64(res_hdr | (14 << 8) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b) | (u64::from(c) << 32));
                    }
                    InstData::StackAddr { slot, offset } => {
                        sink.push_u64(res_hdr | (15 << 8) | (u64::from(slot.0) << 32));
                        sink.push_u64(u64::from(offset as u32));
                    }
                    InstData::FuncAddr { func: target } => {
                        let index = refs.reference_addr_taken(SymbolRef::Func(target));
                        sink.push_u64(res_hdr | (16 << 8) | (u64::from(index) << 32));
                    }
                    InstData::DataAddr { data, offset } => {
                        let index = refs.reference(SymbolRef::Data(data));
                        sink.push_u64(res_hdr | (17 << 8) | (u64::from(index) << 32));
                        sink.push_u64(u64::from(offset as u32));
                    }
                    InstData::TlsAddr { data } => {
                        let index = refs.reference(SymbolRef::Data(data));
                        sink.push_u64(res_hdr | (18 << 8) | (u64::from(index) << 32));
                    }
                    InstData::Call { callee, args } => {
                        sink.push_u64(res_hdr | (19 << 8));
                        refs.hash_callee(sigs, callee, &mut sink);
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::AtomicLoad { ty, order, addr } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, addr);
                        sink.push_u64(res_hdr | (20 << 8) | ((ty as u64) << 16) | ((order as u64) << 24) | (u64::from(a) << 32));
                    }
                    InstData::AtomicStore { order, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (21 << 8) | ((order as u64) << 16) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::AtomicRmw { ty, op, order, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (22 << 8) | ((ty as u64) << 16) | ((op as u64) << 21) | ((order as u64) << 27));
                        sink.push_u64(u64::from(a) | (u64::from(b) << 32));
                    }
                    InstData::AtomicCas {
                        ty,
                        success,
                        failure,
                        args,
                    } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, args[2]);
                        sink.push_u64(
                            res_hdr
                                | (23 << 8)
                                | ((ty as u64) << 16)
                                | ((success as u64) << 22)
                                | ((failure as u64) << 26)
                                | (u64::from(a) << 32),
                        );
                        sink.push_u64(u64::from(b) | (u64::from(c) << 32));
                    }
                    InstData::Fence { order } => {
                        sink.push_u64(res_hdr | (24 << 8) | ((order as u64) << 16));
                    }
                    InstData::Jump { dest } => {
                        sink.push_u64(res_hdr | (25 << 8));
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, dest, &mut sink);
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        let c = canon_val_raw(body, val_map, body_stamp, no_aliases, cond);
                        sink.push_u64(res_hdr | (26 << 8) | (u64::from(c) << 32));
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, then_dest, &mut sink);
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, else_dest, &mut sink);
                    }
                    InstData::Switch { arg, table } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        let jt = &body.jump_tables[table];
                        sink.push_u64(res_hdr | (27 << 8) | (u64::from(a) << 32));
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, jt.default, &mut sink);
                        sink.push_u64(jt.cases.len() as u64);
                        for &(case_val, call) in &jt.cases {
                            sink.u128(case_val);
                            hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, call, &mut sink);
                        }
                    }
                    InstData::Return { args } => {
                        sink.push_u64(res_hdr | (28 << 8));
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::Unreachable => {
                        sink.push_u64(res_hdr | (29 << 8));
                    }
                    InstData::Trap => {
                        sink.push_u64(res_hdr | (30 << 8));
                    }
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    } => {
                        sink.push_u64(res_hdr | (31 << 8));
                        refs.hash_callee(sigs, callee, &mut sink);
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, normal, &mut sink);
                        hash_block_call_raw(body, val_map, block_map, body_stamp, no_aliases, cleanup, &mut sink);
                    }
                    InstData::Vector { op, lanes, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (32 << 8) | ((op as u64) << 16) | ((lanes as u64) << 24) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::VectorShift { op, lanes, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (33 << 8) | ((op as u64) << 16) | ((lanes as u64) << 24) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Splat { lanes, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (34 << 8) | ((lanes as u64) << 16) | (u64::from(a) << 32));
                    }
                    InstData::ExtractLane { lanes, lane, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (35 << 8) | ((lanes as u64) << 16) | (u64::from(lane) << 24) | (u64::from(a) << 32));
                    }
                    InstData::InsertLane { lanes, lane, args } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (36 << 8) | ((lanes as u64) << 16) | (u64::from(lane) << 24) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                    }
                    InstData::Shuffle { args, mask } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, args[0]);
                        let b = canon_val_raw(body, val_map, body_stamp, no_aliases, args[1]);
                        sink.push_u64(res_hdr | (37 << 8) | (u64::from(a) << 32));
                        sink.push_u64(u64::from(b));
                        sink.write(&body.shuffles[mask as usize]);
                    }
                    InstData::Movemask { lanes, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (38 << 8) | ((lanes as u64) << 16) | (u64::from(a) << 32));
                    }
                    InstData::X86 { op, imm, args } => {
                        sink.push_u64(res_hdr | (39 << 8) | ((op as u64) << 16) | (u64::from(imm) << 24));
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::Arm { op, args } => {
                        sink.push_u64(res_hdr | (40 << 8) | ((op as u64) << 16));
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::TailCall { callee, args } => {
                        sink.push_u64(res_hdr | (41 << 8));
                        refs.hash_callee(sigs, callee, &mut sink);
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::Kernel { kernel, args } => {
                        sink.push_u64(res_hdr | (42 << 8) | ((kernel as u64) << 16));
                        hash_val_list_raw(body, val_map, body_stamp, no_aliases, args, &mut sink);
                    }
                    InstData::VectorReduce { op, lanes, arg } => {
                        let a = canon_val_raw(body, val_map, body_stamp, no_aliases, arg);
                        sink.push_u64(res_hdr | (43 << 8) | ((op as u64) << 16) | ((lanes as u64) << 24) | (u64::from(a) << 32));
                    }
                }
            }
        }
        sink.finish_key()
    }

    pub fn finish<'a>(&self, body_hash: Key, decls: impl ExactSizeIterator<Item = Decl<'a>>) -> Key {
        let mut sink = StreamDigest::new();
        sink.push_u64(body_hash.0[0]);
        sink.push_u64(body_hash.0[1]);
        sink.push_u64(decls.len() as u64);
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
            self.refs
                .refs
                .iter()
                .zip(self.refs.addr_taken.iter())
                .map(|(target, taken)| match *target {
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
fn absorb_words(lanes: &mut [u64; 4], words: &[u64; 4]) {
    lanes[0] = mix(words[0] ^ SECRET[1], words[1] ^ lanes[0]);
    lanes[1] = mix(words[2] ^ SECRET[2], words[3] ^ lanes[1]);
    lanes[2] = mix(words[0] ^ SECRET[3], words[3] ^ lanes[2]);
    lanes[3] = mix(words[2] ^ SECRET[4], words[1] ^ lanes[3]);
}

#[inline(always)]
fn absorb(lanes: &mut [u64; 4], block: &[u8; BLOCK_BYTES]) {
    absorb_words(lanes, &[word(block, 0), word(block, 8), word(block, 16), word(block, 24)]);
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
