use nanorust_backend::{ObjectRelocKind, Precompiled, PrecompiledReloc};
use nanorust_fncache::Key;
use nanorust_ir::{
    AbiParam, CallConv, Data, DataId, DataInit, FuncId, InlineHint, Linkage, ParamKind, Reloc, Signature, SymbolRef, Type, Visibility,
};

pub const FIELD_BYTES_MAX: usize = 1 << 32;
const DATA_TAG: u32 = 1 << 31;

pub struct Writer {
    pub bytes: Vec<u8>,
}

impl Writer {
    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn i64(&mut self, value: i64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub fn bytes(&mut self, value: &[u8]) {
        self.u64(value.len() as u64);
        self.bytes.extend_from_slice(value);
    }

    pub fn key(&mut self, key: Key) {
        self.bytes.extend_from_slice(&key.to_bytes());
    }

    pub fn symbol(&mut self, target: SymbolRef) {
        self.u32(match target {
            SymbolRef::Func(func) => func.0,
            SymbolRef::Data(data) => {
                assert!(data.0 < DATA_TAG);
                data.0 | DATA_TAG
            }
        });
    }

    pub fn index_of<T: PartialEq + Copy>(&mut self, all: &[T], value: T) {
        let index = all
            .iter()
            .position(|candidate| *candidate == value)
            .expect("value is in its ALL list");
        self.u8(u8::try_from(index).expect("enum fits a byte"));
    }

    pub fn signature(&mut self, sig: &Signature) {
        self.index_of(CallConv::ALL, sig.call_conv);
        for params in [&sig.params, &sig.returns] {
            self.u32(params.len() as u32);
            for param in params.iter() {
                self.index_of(Type::ALL, param.ty);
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
        }
        match sig.variadic {
            None => self.u8(0),
            Some(fixed) => {
                self.u8(1);
                self.u32(fixed);
            }
        }
    }

    pub fn data(&mut self, data: &Data) {
        self.bytes(data.name.as_bytes());
        self.index_of(Linkage::ALL, data.linkage);
        self.index_of(Visibility::ALL, data.visibility);
        self.u32(data.align);
        self.u8(u8::from(data.mutable));
        self.u8(u8::from(data.tls));
        match &data.section {
            None => self.u8(0),
            Some(section) => {
                self.u8(1);
                self.bytes(section.as_bytes());
            }
        }
        match &data.init {
            None => self.u8(0),
            Some(DataInit::Zeros(size)) => {
                self.u8(1);
                self.u64(*size);
            }
            Some(DataInit::Bytes { bytes, relocs }) => {
                self.u8(2);
                self.bytes(bytes);
                self.u32(relocs.len() as u32);
                for reloc in relocs {
                    self.u32(reloc.offset);
                    self.symbol(reloc.target);
                    self.i64(reloc.addend);
                }
            }
        }
    }

    pub fn precompiled(&mut self, name: &str, helper: &Precompiled) {
        self.bytes(name.as_bytes());
        self.bytes(&helper.code);
        self.index_of(Linkage::ALL, helper.linkage);
        self.index_of(Visibility::ALL, helper.visibility);
        self.u32(helper.relocs.len() as u32);
        for reloc in &helper.relocs {
            self.u64(reloc.offset);
            self.bytes(reloc.symbol.as_bytes());
            self.i64(reloc.addend);
            self.index_of(&ObjectRelocKind::ALL, reloc.kind);
        }
    }
}

pub struct Reader<'a> {
    pub data: &'a [u8],
    pub at: usize,
}

pub type Read<T> = Result<T, String>;

impl<'a> Reader<'a> {
    pub fn take(&mut self, count: usize) -> Read<&'a [u8]> {
        let end = self
            .at
            .checked_add(count)
            .filter(|end| *end <= self.data.len())
            .ok_or("truncated LTO image")?;
        let bytes = &self.data[self.at..end];
        self.at = end;
        Ok(bytes)
    }

    pub fn u8(&mut self) -> Read<u8> {
        Ok(self.take(1)?[0])
    }

    pub fn flag(&mut self) -> Read<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(format!("flag byte {other}")),
        }
    }

    pub fn u32(&mut self) -> Read<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("four bytes")))
    }

    pub fn u64(&mut self) -> Read<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("eight bytes")))
    }

    pub fn i64(&mut self) -> Read<i64> {
        Ok(i64::from_le_bytes(self.take(8)?.try_into().expect("eight bytes")))
    }

    pub fn count(&mut self, unit_bytes: usize) -> Read<usize> {
        let count = self.u32()? as usize;
        if count.saturating_mul(unit_bytes) > self.data.len() - self.at {
            return Err("LTO image count past its end".to_string());
        }
        Ok(count)
    }

    pub fn bytes(&mut self) -> Read<&'a [u8]> {
        let len = self.u64()? as usize;
        if len > FIELD_BYTES_MAX {
            return Err("LTO image field too large".to_string());
        }
        self.take(len)
    }

    pub fn string(&mut self) -> Read<String> {
        String::from_utf8(self.bytes()?.to_vec()).map_err(|_| "LTO image string is not UTF-8".to_string())
    }

    pub fn key(&mut self) -> Read<Key> {
        Ok(Key::from_bytes(self.take(16)?.try_into().expect("sixteen bytes")))
    }

    pub fn symbol(&mut self) -> Read<SymbolRef> {
        let raw = self.u32()?;
        Ok(if raw & DATA_TAG != 0 {
            SymbolRef::Data(DataId(raw & !DATA_TAG))
        } else {
            SymbolRef::Func(FuncId(raw))
        })
    }

    pub fn of<T: Copy>(&mut self, all: &[T]) -> Read<T> {
        let index = usize::from(self.u8()?);
        all.get(index).copied().ok_or_else(|| format!("enum index {index}"))
    }

    pub fn signature(&mut self) -> Read<Signature> {
        let call_conv = self.of(CallConv::ALL)?;
        let mut lists: [Vec<AbiParam>; 2] = [Vec::new(), Vec::new()];
        for list in lists.iter_mut() {
            let count = self.count(2)?;
            list.reserve(count);
            for _ in 0..count {
                let ty = self.of(Type::ALL)?;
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
                    other => return Err(format!("parameter kind {other}")),
                };
                list.push(AbiParam { ty, kind });
            }
        }
        let variadic = if self.flag()? { Some(self.u32()?) } else { None };
        let [params, returns] = lists;
        Ok(Signature {
            call_conv,
            params,
            returns,
            variadic,
        })
    }

    pub fn data(&mut self) -> Read<Data> {
        let name = self.string()?;
        let linkage = self.of(Linkage::ALL)?;
        let visibility = self.of(Visibility::ALL)?;
        let align = self.u32()?;
        let mutable = self.flag()?;
        let tls = self.flag()?;
        let section = if self.flag()? { Some(self.string()?) } else { None };
        let init = match self.u8()? {
            0 => None,
            1 => Some(DataInit::Zeros(self.u64()?)),
            2 => {
                let bytes = self.bytes()?.to_vec();
                let count = self.count(16)?;
                let mut relocs = Vec::with_capacity(count);
                for _ in 0..count {
                    relocs.push(Reloc {
                        offset: self.u32()?,
                        target: self.symbol()?,
                        addend: self.i64()?,
                    });
                }
                Some(DataInit::Bytes { bytes, relocs })
            }
            other => return Err(format!("data init tag {other}")),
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

    pub fn precompiled(&mut self) -> Read<(String, Precompiled)> {
        let name = self.string()?;
        let code = self.bytes()?.to_vec();
        let linkage = self.of(Linkage::ALL)?;
        let visibility = self.of(Visibility::ALL)?;
        let count = self.count(8)?;
        let mut relocs = Vec::with_capacity(count);
        for _ in 0..count {
            relocs.push(PrecompiledReloc {
                offset: self.u64()?,
                symbol: self.string()?,
                addend: self.i64()?,
                kind: self.of(&ObjectRelocKind::ALL)?,
            });
        }
        Ok((
            name,
            Precompiled {
                code,
                relocs,
                linkage,
                visibility,
            },
        ))
    }

    pub fn inline(&mut self) -> Read<InlineHint> {
        self.of(InlineHint::ALL)
    }
}
