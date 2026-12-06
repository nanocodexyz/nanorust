use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{Callee, DataId, FuncId, InstData, Module, SigId, SymbolRef};
use nanorust_sim_core::{Canary, armed};
use std::hash::{DefaultHasher, Hash, Hasher};

pub const KEY_SCHEMA: u32 = 1;
pub const SALT_BYTES: usize = 32;
const LANE_SEED: u64 = 0x6e61_6e6f_7275_7374;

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

struct Sink<'a>(&'a mut Vec<u8>);

impl Hasher for Sink<'_> {
    fn finish(&self) -> u64 {
        self.0.len() as u64
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

pub struct Keyer {
    bytes: Vec<u8>,
    refs: Vec<SymbolRef>,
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
            bytes: Vec::new(),
            refs: Vec::new(),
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
        self.bytes.clear();
    }

    pub fn key(&mut self, module: &Module, func: FuncId, context: &KeyContext) -> Key {
        self.begin(module);
        let function = module.func(func);
        let body = function.body.as_ref().expect("keyed functions have a body");
        let mut bytes = std::mem::take(&mut self.bytes);
        {
            let mut sink = Sink(&mut bytes);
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
        }
        for inst in &body.insts {
            let (canonical, indirect) = self.canonical(*inst);
            let mut sink = Sink(&mut bytes);
            canonical.hash(&mut sink);
            if let Some(sig) = indirect {
                module.sig(sig).hash(&mut sink);
            }
        }
        {
            let mut sink = Sink(&mut bytes);
            self.refs.len().hash(&mut sink);
            if !armed(Canary::FncacheIgnoresCalleeDecl) {
                for target in &self.refs {
                    match *target {
                        SymbolRef::Func(callee) => {
                            let callee = module.func(callee);
                            0u8.hash(&mut sink);
                            callee.sig.hash(&mut sink);
                            callee.linkage.hash(&mut sink);
                            callee.visibility.hash(&mut sink);
                            callee.body.is_some().hash(&mut sink);
                        }
                        SymbolRef::Data(data) => {
                            let data = module.data(data);
                            1u8.hash(&mut sink);
                            data.linkage.hash(&mut sink);
                            data.visibility.hash(&mut sink);
                            data.init.is_some().hash(&mut sink);
                            data.tls.hash(&mut sink);
                            data.mutable.hash(&mut sink);
                            data.align.hash(&mut sink);
                        }
                    }
                }
            }
        }
        let key = digest(&bytes);
        self.bytes = bytes;
        key
    }

    fn canonical(&mut self, inst: InstData) -> (InstData, Option<SigId>) {
        match inst {
            InstData::FuncAddr { func } => (
                InstData::FuncAddr {
                    func: FuncId(self.reference(SymbolRef::Func(func))),
                },
                None,
            ),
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

fn digest(bytes: &[u8]) -> Key {
    let mut low = DefaultHasher::new();
    low.write(bytes);
    let mut high = DefaultHasher::new();
    high.write_u64(LANE_SEED);
    high.write(bytes);
    Key([low.finish(), high.finish()])
}
