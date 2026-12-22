use crate::entity::{DataId, FuncId, SigId};
use crate::function::Body;
use crate::types::{Type, named_enum};
use nanorust_index::IndexVec;

named_enum!(CallConv {
    C = "c",
    PreserveMost = "preserve_most",
    PreserveNone = "preserve_none",
});

named_enum!(InlineHint {
    None = "inline_none",
    Hint = "inline",
    Always = "inline_always",
    Never = "inline_never",
});

named_enum!(Linkage {
    Import = "import",
    Export = "export",
    Local = "local",
    Weak = "weak",
});

named_enum!(Visibility {
    Default = "default",
    Hidden = "hidden",
    Protected = "protected",
});

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ParamKind {
    Plain,
    Zext,
    Sext,
    Sret,
    NoAlias { bytes: u32 },
    Vector,
    ByVal { size: u32, align: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct AbiParam {
    pub ty: Type,
    pub kind: ParamKind,
}

impl AbiParam {
    pub fn new(ty: Type) -> AbiParam {
        AbiParam {
            ty,
            kind: ParamKind::Plain,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Signature {
    pub call_conv: CallConv,
    pub params: Vec<AbiParam>,
    pub returns: Vec<AbiParam>,
    pub variadic: Option<u32>,
}

impl Signature {
    pub fn new(params: &[Type], returns: &[Type]) -> Signature {
        Signature {
            call_conv: CallConv::C,
            params: params.iter().map(|ty| AbiParam::new(*ty)).collect(),
            returns: returns.iter().map(|ty| AbiParam::new(*ty)).collect(),
            variadic: None,
        }
    }

    pub fn param_types(&self) -> Vec<Type> {
        self.params.iter().map(|param| param.ty).collect()
    }

    pub fn return_types(&self) -> Vec<Type> {
        self.returns.iter().map(|param| param.ty).collect()
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Function {
    pub name: String,
    pub sig: Signature,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub target_features: u64,
    pub inline: InlineHint,
    pub cold: bool,
    pub body: Option<Body>,
}

pub mod features {
    pub const SSE3: u64 = 1 << 0;
    pub const SSSE3: u64 = 1 << 1;
    pub const SSE41: u64 = 1 << 2;
    pub const SSE42: u64 = 1 << 3;
    pub const POPCNT: u64 = 1 << 4;
    pub const AVX: u64 = 1 << 5;
    pub const AVX2: u64 = 1 << 6;
    pub const BMI1: u64 = 1 << 7;
    pub const BMI2: u64 = 1 << 8;
    pub const LZCNT: u64 = 1 << 9;
    pub const SHA: u64 = 1 << 10;
    pub const AES: u64 = 1 << 11;
    pub const PCLMULQDQ: u64 = 1 << 12;
    pub const FMA: u64 = 1 << 13;
    pub const CX16: u64 = 1 << 14;
    pub const NO_CX16: u64 = 1 << 15;
    pub const NEON: u64 = 1 << 32;
    pub const LSE: u64 = 1 << 33;
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SymbolRef {
    Func(FuncId),
    Data(DataId),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Reloc {
    pub offset: u32,
    pub target: SymbolRef,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DataInit {
    Zeros(u64),
    Bytes { bytes: Vec<u8>, relocs: Vec<Reloc> },
    Alias(DataId),
}

impl DataInit {
    pub fn size(&self) -> u64 {
        match self {
            DataInit::Zeros(size) => *size,
            DataInit::Bytes { bytes, .. } => bytes.len() as u64,
            DataInit::Alias(_) => 0,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Data {
    pub name: String,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub align: u32,
    pub mutable: bool,
    pub tls: bool,
    pub section: Option<String>,
    pub init: Option<DataInit>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Module {
    pub sigs: IndexVec<SigId, Signature>,
    pub funcs: IndexVec<FuncId, Function>,
    pub datas: IndexVec<DataId, Data>,
}

impl Module {
    pub fn new() -> Module {
        Module::default()
    }

    pub fn add_sig(&mut self, sig: Signature) -> SigId {
        if let Some((id, _)) = self.sigs.iter_enumerated().find(|(_, existing)| **existing == sig) {
            return id;
        }
        self.sigs.push(sig)
    }

    pub fn declare_func(&mut self, name: &str, sig: Signature, linkage: Linkage, visibility: Visibility) -> FuncId {
        self.funcs.push(Function {
            name: name.to_string(),
            sig,
            linkage,
            visibility,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: None,
        })
    }

    pub fn declare_data(&mut self, data: Data) -> DataId {
        self.datas.push(data)
    }

    #[inline(always)]
    pub fn func(&self, id: FuncId) -> &Function {
        &self.funcs[id]
    }

    #[inline(always)]
    pub fn data(&self, id: DataId) -> &Data {
        &self.datas[id]
    }

    #[inline(always)]
    pub fn sig(&self, id: SigId) -> &Signature {
        &self.sigs[id]
    }

    pub fn func_by_name(&self, name: &str) -> Option<FuncId> {
        self.funcs.iter_enumerated().find(|(_, func)| func.name == name).map(|(id, _)| id)
    }

    pub fn data_by_name(&self, name: &str) -> Option<DataId> {
        self.datas.iter_enumerated().find(|(_, data)| data.name == name).map(|(id, _)| id)
    }

    pub fn resolve_data_alias(&self, mut id: DataId) -> DataId {
        for _ in 0..self.datas.len() {
            match self.datas.get(id).and_then(|data| data.init.as_ref()) {
                Some(DataInit::Alias(target)) if *target != id && target.index() < self.datas.len() => id = *target,
                _ => break,
            }
        }
        id
    }
}
