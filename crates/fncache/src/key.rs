use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{Callee, DataId, FuncId, InstData, Linkage, Module, SigId, Signature, SymbolRef, Visibility};
use nanorust_sim_core::{Canary, armed};
use std::hash::{Hash, Hasher};

pub const KEY_SCHEMA: u32 = 5;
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

    fn hash(&self, sink: &mut impl Hasher) {
        match *self {
            Decl::Func {
                sig,
                linkage,
                visibility,
                defined,
            } => {
                0u8.hash(sink);
                sig.hash(sink);
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                local.hash(sink);
            }
            Decl::Data {
                linkage,
                visibility,
                defined,
                tls,
                mutable: _,
                align: _,
            } => {
                1u8.hash(sink);
                let local = defined && (linkage == Linkage::Local || visibility == Visibility::Hidden);
                local.hash(sink);
                tls.hash(sink);
            }
        }
    }
}

struct StreamDigest {
    lanes: [u64; 4],
    buf: [u8; BLOCK_BYTES],
    filled: usize,
    total: u64,
}

impl StreamDigest {
    fn new() -> StreamDigest {
        StreamDigest {
            lanes: [SECRET[0], SECRET[1] ^ SECRET[4], SECRET[2], SECRET[3] ^ SECRET[4]],
            buf: [0u8; BLOCK_BYTES],
            filled: 0,
            total: 0,
        }
    }

    fn finish_key(mut self) -> Key {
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
}

impl Default for Keyer {
    fn default() -> Keyer {
        Keyer::new()
    }
}

impl Keyer {
    pub fn new() -> Keyer {
        Keyer {
            refs: Vec::new(),
            addr_taken: Vec::new(),
            slots: Vec::new(),
            stamps: Vec::new(),
            stamp: 0,
            funcs: 0,
        }
    }

    pub fn refs(&self) -> &[SymbolRef] {
        &self.refs
    }

    pub fn ref_index(&self, target: SymbolRef) -> Option<u32> {
        let slot = self.slot(target);
        if slot < self.stamps.len() && self.stamps[slot] == self.stamp {
            Some(self.slots[slot])
        } else {
            None
        }
    }

    fn slot(&self, target: SymbolRef) -> usize {
        match target {
            SymbolRef::Func(func) => func.index(),
            SymbolRef::Data(data) => self.funcs + data.index(),
        }
    }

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

    fn begin(&mut self, module: &Module) {
        let symbols = module.funcs.len() + module.datas.len();
        if self.funcs != module.funcs.len() || self.stamps.len() < symbols || self.stamp == u32::MAX {
            self.funcs = module.funcs.len();
            self.stamps.clear();
            self.stamps.resize(symbols, 0);
            self.slots.clear();
            self.slots.resize(symbols, 0);
            self.stamp = 0;
        }
        self.stamp += 1;
        self.refs.clear();
        self.addr_taken.clear();
    }

    pub fn key(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        let body = self.body_hash(module, func, context);
        let refs = std::mem::take(&mut self.refs);
        let addr_taken = std::mem::take(&mut self.addr_taken);
        let key = self.finish(
            body,
            refs.iter().zip(addr_taken.iter()).map(|(target, taken)| match *target {
                SymbolRef::Func(func) => {
                    let function = module.func(func);
                    Decl::Func {
                        sig: &function.sig,
                        linkage: function.linkage,
                        visibility: function.visibility,
                        defined: *taken && function.body.is_some(),
                    }
                }
                SymbolRef::Data(data) => Decl::of(module, SymbolRef::Data(data)),
            }),
        );
        self.refs = refs;
        self.addr_taken = addr_taken;
        key
    }

    pub fn body_hash(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        self.begin(module);
        let function = module.func(func);
        let body = function.body.as_ref().expect("keyed functions have a body");
        let mut sink = StreamDigest::new();
        KEY_SCHEMA.hash(&mut sink);
        context.target.hash(&mut sink);
        context.opt.hash(&mut sink);
        sink.write(&context.salt);
        function.sig.hash(&mut sink);
        function.target_features.hash(&mut sink);
        function.inline.hash(&mut sink);
        function.cold.hash(&mut sink);
        body.values.hash(&mut sink);
        body.results.hash(&mut sink);
        body.blocks.hash(&mut sink);
        body.layout.hash(&mut sink);
        body.pool.hash(&mut sink);
        body.block_calls.hash(&mut sink);
        body.jump_tables.hash(&mut sink);
        body.slots.hash(&mut sink);
        body.shuffles.hash(&mut sink);
        body.insts.len().hash(&mut sink);
        let ignore_immediates = armed(Canary::FncacheIgnoresImmediates);
        let ignore_decl = armed(Canary::FncacheIgnoresCalleeDecl);
        for inst in &body.insts {
            if !ignore_decl
                && let InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } = *inst
            {
                module.func(func).cold.hash(&mut sink);
            }
            let (canonical, indirect) = self.canonical(*inst);
            let canonical = match canonical {
                InstData::Iconst { ty, .. } if ignore_immediates => InstData::Iconst { ty, imm: 0 },
                other => other,
            };
            canonical.hash(&mut sink);
            if let Some(sig) = indirect {
                module.sig(sig).hash(&mut sink);
            }
        }
        sink.finish_key()
    }

    pub fn finish<'a>(&mut self, body: Key, decls: impl ExactSizeIterator<Item = Decl<'a>>) -> Key {
        let mut sink = StreamDigest::new();
        sink.write(&body.to_bytes());
        decls.len().hash(&mut sink);
        if !armed(Canary::FncacheIgnoresCalleeDecl) {
            for decl in decls {
                decl.hash(&mut sink);
            }
        }
        sink.finish_key()
    }

    fn canonical(&mut self, inst: InstData) -> (InstData, Option<SigId>) {
        match inst {
            InstData::FuncAddr { func } => {
                let index = self.reference(SymbolRef::Func(func));
                self.addr_taken[index as usize] = true;
                (InstData::FuncAddr { func: FuncId(index) }, None)
            }
            InstData::DataAddr { data, offset } => (
                InstData::DataAddr {
                    data: DataId(self.reference(SymbolRef::Data(data))),
                    offset,
                },
                None,
            ),
            InstData::TlsAddr { data } => (
                InstData::TlsAddr {
                    data: DataId(self.reference(SymbolRef::Data(data))),
                },
                None,
            ),
            InstData::Call { callee, args } => {
                let (callee, indirect) = self.callee(callee);
                (InstData::Call { callee, args }, indirect)
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                let (callee, indirect) = self.callee(callee);
                (
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    },
                    indirect,
                )
            }
            other => (other, None),
        }
    }

    fn callee(&mut self, callee: Callee) -> (Callee, Option<SigId>) {
        match callee {
            Callee::Direct(func) => (Callee::Direct(FuncId(self.reference(SymbolRef::Func(func)))), None),
            Callee::Indirect(sig) => (Callee::Indirect(SigId(0)), Some(sig)),
        }
    }
}

fn mix(a: u64, b: u64) -> u64 {
    let product = u128::from(a) * u128::from(b);
    (product as u64) ^ ((product >> 64) as u64)
}

fn word(block: &[u8; BLOCK_BYTES], at: usize) -> u64 {
    u64::from_le_bytes(block[at..at + 8].try_into().expect("eight bytes"))
}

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
