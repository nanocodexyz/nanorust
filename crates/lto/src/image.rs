use crate::codec::{Reader, Writer};
use nanorust_backend::{OptLevel, Precompiled, Target};
use nanorust_fncache::{Key, KeyContext, Keyer, SALT_BYTES};
use nanorust_ir::{Data, FuncId, InlineHint, Linkage, Module, Signature, SymbolRef, Visibility};
use std::collections::{BTreeMap, HashMap};

pub const IMAGE_MAGIC: &[u8; 8] = b"NRLTOIMG";
pub const IMAGE_VERSION: u32 = 1;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ShellFunc {
    pub name: String,
    pub sig: u32,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub target_features: u64,
    pub inline: InlineHint,
    pub cold: bool,
    pub has_body: bool,
    pub body_hash: Key,
    pub refs_start: u32,
    pub refs_end: u32,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Image {
    pub target: Target,
    pub opt: OptLevel,
    pub salt: [u8; SALT_BYTES],
    pub sigs: Vec<Signature>,
    pub funcs: Vec<ShellFunc>,
    pub refs: Vec<SymbolRef>,
    pub datas: Vec<Data>,
    pub precompiled: BTreeMap<String, Precompiled>,
}

impl Image {
    pub fn refs_of(&self, func: usize) -> &[SymbolRef] {
        let function = &self.funcs[func];
        &self.refs[function.refs_start as usize..function.refs_end as usize]
    }
}

pub fn summarize(module: &Module, context: &KeyContext, precompiled: &BTreeMap<String, Precompiled>) -> Image {
    let mut keyer = Keyer::new();
    let mut sigs: Vec<Signature> = Vec::new();
    let mut sig_ids: HashMap<&Signature, u32> = HashMap::new();
    let mut funcs = Vec::with_capacity(module.funcs.len());
    let mut refs: Vec<SymbolRef> = Vec::new();
    for (index, function) in module.funcs.iter().enumerate() {
        let sig = *sig_ids.entry(&function.sig).or_insert_with(|| {
            sigs.push(function.sig.clone());
            (sigs.len() - 1) as u32
        });
        let refs_start = refs.len() as u32;
        let body_hash = if function.body.is_some() {
            let hash = keyer.body_hash(module, FuncId::new(index), context);
            refs.extend_from_slice(keyer.refs());
            hash
        } else {
            Key([0, 0])
        };
        funcs.push(ShellFunc {
            name: function.name.clone(),
            sig,
            linkage: function.linkage,
            visibility: function.visibility,
            target_features: function.target_features,
            inline: function.inline,
            cold: function.cold,
            has_body: function.body.is_some(),
            body_hash,
            refs_start,
            refs_end: refs.len() as u32,
        });
    }
    Image {
        target: context.target,
        opt: context.opt,
        salt: context.salt,
        sigs,
        funcs,
        refs,
        datas: module.datas.clone(),
        precompiled: precompiled.clone(),
    }
}

pub fn encode_image(image: &Image) -> Vec<u8> {
    let mut out = Writer { bytes: Vec::new() };
    out.bytes.extend_from_slice(IMAGE_MAGIC);
    out.u32(IMAGE_VERSION);
    out.index_of(&Target::ALL, image.target);
    out.u8(match image.opt {
        OptLevel::None => 0,
        OptLevel::Speed => 1,
        OptLevel::Template => 2,
    });
    out.bytes.extend_from_slice(&image.salt);
    out.u32(image.sigs.len() as u32);
    for sig in &image.sigs {
        out.signature(sig);
    }
    out.u32(image.refs.len() as u32);
    for target in &image.refs {
        out.symbol(*target);
    }
    out.u32(image.funcs.len() as u32);
    for function in &image.funcs {
        out.bytes(function.name.as_bytes());
        out.u32(function.sig);
        out.index_of(Linkage::ALL, function.linkage);
        out.index_of(Visibility::ALL, function.visibility);
        out.u64(function.target_features);
        out.index_of(InlineHint::ALL, function.inline);
        out.u8(u8::from(function.cold));
        out.u8(u8::from(function.has_body));
        out.key(function.body_hash);
        out.u32(function.refs_start);
        out.u32(function.refs_end);
    }
    out.u32(image.datas.len() as u32);
    for data in &image.datas {
        out.data(data);
    }
    out.u32(image.precompiled.len() as u32);
    for (name, helper) in &image.precompiled {
        out.precompiled(name, helper);
    }
    out.bytes
}

pub fn decode_image(bytes: &[u8]) -> Result<Image, String> {
    let mut reader = Reader { data: bytes, at: 0 };
    if reader.take(IMAGE_MAGIC.len())? != IMAGE_MAGIC {
        return Err("not an LTO image".to_string());
    }
    let version = reader.u32()?;
    if version != IMAGE_VERSION {
        return Err(format!("LTO image version {version}"));
    }
    let target = reader.of(&Target::ALL)?;
    let opt = match reader.u8()? {
        0 => OptLevel::None,
        1 => OptLevel::Speed,
        2 => OptLevel::Template,
        other => return Err(format!("opt level {other}")),
    };
    let salt: [u8; SALT_BYTES] = reader.take(SALT_BYTES)?.try_into().expect("salt bytes");
    let count = reader.count(4)?;
    let mut sigs = Vec::with_capacity(count);
    for _ in 0..count {
        sigs.push(reader.signature()?);
    }
    let count = reader.count(4)?;
    let mut refs = Vec::with_capacity(count);
    for _ in 0..count {
        refs.push(reader.symbol()?);
    }
    let count = reader.count(48)?;
    let mut funcs = Vec::with_capacity(count);
    for _ in 0..count {
        let function = ShellFunc {
            name: reader.string()?,
            sig: reader.u32()?,
            linkage: reader.of(Linkage::ALL)?,
            visibility: reader.of(Visibility::ALL)?,
            target_features: reader.u64()?,
            inline: reader.inline()?,
            cold: reader.flag()?,
            has_body: reader.flag()?,
            body_hash: reader.key()?,
            refs_start: reader.u32()?,
            refs_end: reader.u32()?,
        };
        if function.sig as usize >= sigs.len() || function.refs_start > function.refs_end || function.refs_end as usize > refs.len() {
            return Err(format!("LTO image function {} out of range", function.name));
        }
        funcs.push(function);
    }
    let count = reader.count(8)?;
    let mut datas = Vec::with_capacity(count);
    for _ in 0..count {
        datas.push(reader.data()?);
    }
    let in_range = |target: &SymbolRef| match target {
        SymbolRef::Func(func) => func.index() < funcs.len(),
        SymbolRef::Data(data) => data.index() < datas.len(),
    };
    let relocs_in_range = datas.iter().all(|data| match &data.init {
        Some(nanorust_ir::DataInit::Bytes { relocs, .. }) => relocs.iter().all(|reloc| in_range(&reloc.target)),
        _ => true,
    });
    if !refs.iter().all(in_range) || !relocs_in_range {
        return Err("LTO image reference out of range".to_string());
    }
    let count = reader.count(8)?;
    let mut precompiled = BTreeMap::new();
    for _ in 0..count {
        let (name, helper) = reader.precompiled()?;
        precompiled.insert(name, helper);
    }
    if reader.at != bytes.len() {
        return Err("trailing bytes after LTO image".to_string());
    }
    Ok(Image {
        target,
        opt,
        salt,
        sigs,
        funcs,
        refs,
        datas,
        precompiled,
    })
}
