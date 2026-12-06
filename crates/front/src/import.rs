use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Encoding, Layout, Mono, NONE, Pass, Prim, Repr, Scalar, World};
use nanorust_export::Record;
use nanorust_export::schema::{self, TAG_REGION, TAG_TY, untag};
use nanorust_export::section::S;
use nanorust_ir::{AbiParam, CallConv, ParamKind, Signature, Type};
use std::collections::HashMap;

#[derive(Default, Debug)]
pub struct ImportStats {
    pub defs_matched: u32,
    pub layouts: u32,
    pub monos: u32,
    pub signatures_differ: u32,
}

pub struct Import<'r, 'w> {
    pub rec: &'r Record<'r>,
    pub world: &'w mut World,
    pub def_map: HashMap<u32, u32>,
    pub ty_map: HashMap<u32, Ty>,
    pub layout_map: HashMap<u32, u32>,
}

pub fn local_path(world: &World, def: u32, krate: &str) -> String {
    let mut parts = Vec::new();
    let mut cursor = def;
    while cursor != NONE && cursor != 0 {
        parts.push(world.name(cursor).to_string());
        cursor = world.def_parent[cursor as usize];
    }
    parts.push(krate.to_string());
    parts.reverse();
    parts.join("::")
}

fn int_kind(code: u32, signed: bool) -> Option<K> {
    Some(match (code, signed) {
        (schema::INT_ISIZE, true) => K::Isize,
        (schema::INT_I8, true) => K::I8,
        (schema::INT_I16, true) => K::I16,
        (schema::INT_I32, true) => K::I32,
        (schema::INT_I64, true) => K::I64,
        (schema::INT_I128, true) => K::I128,
        (schema::INT_ISIZE, false) => K::Usize,
        (schema::INT_I8, false) => K::U8,
        (schema::INT_I16, false) => K::U16,
        (schema::INT_I32, false) => K::U32,
        (schema::INT_I64, false) => K::U64,
        (schema::INT_I128, false) => K::U128,
        _ => return None,
    })
}

fn param_type(text: &str) -> Option<AbiParam> {
    let mut words = text.split(' ');
    let ty = Type::from_name(words.next()?)?;
    let kind = match words.next() {
        None => ParamKind::Plain,
        Some("zext") => ParamKind::Zext,
        Some("sext") => ParamKind::Sext,
        Some("sret") => ParamKind::Sret,
        Some("noalias") => ParamKind::NoAlias { bytes: 0 },
        Some("vector") => ParamKind::Vector,
        Some(other) if other.starts_with("noalias(") => ParamKind::NoAlias {
            bytes: other.trim_start_matches("noalias(").trim_end_matches(')').parse().ok()?,
        },
        Some(other) if other.starts_with("byval(") => {
            let size: u32 = other.trim_start_matches("byval(").trim_end_matches(',').parse().ok()?;
            let align: u32 = words.next()?.trim_end_matches(')').parse().ok()?;
            ParamKind::ByVal { size, align }
        }
        _ => return None,
    };
    Some(AbiParam { ty, kind })
}

pub fn parse_sig(text: &str) -> Option<Signature> {
    let (conv, rest) = text.split_once(' ')?;
    let call_conv = CallConv::from_name(conv)?;
    let (params, returns) = rest.split_once(" -> ")?;
    let list = |text: &str| -> Option<(Vec<AbiParam>, Option<u32>)> {
        let inner = text.strip_prefix('(')?.strip_suffix(')')?;
        let mut out = Vec::new();
        let mut variadic = None;
        if inner.is_empty() {
            return Some((out, None));
        }
        let mut pending = String::new();
        for piece in inner.split(", ") {
            if !pending.is_empty() {
                pending.push_str(", ");
                pending.push_str(piece);
                if piece.ends_with(')') {
                    out.push(param_type(&pending)?);
                    pending.clear();
                }
                continue;
            }
            if piece == "..." {
                variadic = Some(out.len() as u32);
                continue;
            }
            if piece.contains("byval(") && !piece.ends_with(')') {
                pending = piece.to_string();
                continue;
            }
            out.push(param_type(piece)?);
        }
        Some((out, variadic))
    };
    let (params, variadic) = list(params)?;
    let (returns, _) = list(returns)?;
    Some(Signature {
        call_conv,
        params,
        returns,
        variadic,
    })
}

impl<'r, 'w> Import<'r, 'w> {
    pub fn new(rec: &'r Record<'r>, world: &'w mut World) -> Import<'r, 'w> {
        Import {
            rec,
            world,
            def_map: HashMap::new(),
            ty_map: HashMap::new(),
            layout_map: HashMap::new(),
        }
    }

    pub fn match_local_defs(&mut self, stats: &mut ImportStats) {
        let krate = self.rec.krate().to_string();
        let mut by_path: HashMap<String, u32> = HashMap::new();
        for def in 0..self.rec.defs() as u32 {
            if self.rec.def_flags(def) & schema::DEF_FOREIGN != 0 {
                continue;
            }
            by_path.insert(self.rec.def_path_string(def), def);
        }
        for def in 1..self.world.def_kind.len() as u32 {
            if self.world.kind(def) == DefKind::Foreign {
                continue;
            }
            let path = local_path(self.world, def, &krate);
            if let Some(found) = by_path.get(&path) {
                self.def_map.insert(*found, def);
                self.world.def_hash.insert(def, self.rec.def_hash(*found));
                stats.defs_matched += 1;
            }
        }
    }

    fn args(&mut self, list: u32) -> Option<Vec<Ty>> {
        let mut out = Vec::new();
        for item in self.rec.list(list) {
            let (tag, id) = untag(item);
            match tag {
                TAG_TY => out.push(self.ty(id)?),
                TAG_REGION => return None,
                _ => return None,
            }
        }
        Some(out)
    }

    pub fn ty(&mut self, id: u32) -> Option<Ty> {
        if let Some(ty) = self.ty_map.get(&id) {
            return Some(*ty);
        }
        let [a, b, _c] = self.rec.ty_ops(id);
        let list = self.rec.ty_list(id);
        let ty = match self.rec.ty_kind(id) {
            schema::Ty::Bool => Tys::BOOL,
            schema::Ty::Char => Tys::CHAR,
            schema::Ty::Int => Tys::prim(int_kind(a, true)?),
            schema::Ty::Uint => Tys::prim(int_kind(a, false)?),
            schema::Ty::Float => match a {
                schema::FLOAT_F32 => Tys::prim(K::F32),
                schema::FLOAT_F64 => Tys::F64,
                _ => return None,
            },
            schema::Ty::Str => Tys::STR,
            schema::Ty::Never => Tys::NEVER,
            schema::Ty::Tuple => {
                let elems = self.args(list)?;
                self.world.tys.tuple(&elems)
            }
            schema::Ty::Ref => {
                let inner = self.ty(a)?;
                self.world.tys.reference(inner, b != 0)
            }
            schema::Ty::RawPtr => {
                let inner = self.ty(a)?;
                self.world.tys.ptr(inner, b != 0)
            }
            schema::Ty::Slice => {
                let inner = self.ty(a)?;
                self.world.tys.slice(inner)
            }
            schema::Ty::Array => {
                let inner = self.ty(a)?;
                if self.rec.u8(S::ConstKind, b as usize) != schema::Const::Leaf as u8 {
                    return None;
                }
                let len = u32::try_from(self.rec.u128(S::ConstValue, b as usize)).ok()?;
                self.world.tys.array(inner, len)
            }
            schema::Ty::Adt => {
                let def = *self.def_map.get(&a)?;
                let args = self.args(list)?;
                self.world.tys.adt(def, &args)
            }
            schema::Ty::FnDef => {
                let def = *self.def_map.get(&a)?;
                let args = self.args(list)?;
                self.world.tys.fn_def(def, &args)
            }
            schema::Ty::FnPtr => {
                let parts = self.args(list)?;
                self.world.tys.fn_ptr(&parts, 0)
            }
            schema::Ty::Param => self.world.tys.param(a),
            _ => return None,
        };
        self.ty_map.insert(id, ty);
        Some(ty)
    }

    fn scalar(&self, id: u32) -> Option<Scalar> {
        if id == NONE {
            return None;
        }
        let code = self.rec.u8(S::ScPrim, id as usize);
        let flags = self.rec.u8(S::ScFlags, id as usize);
        if flags & schema::SCALAR_UNION != 0 {
            return None;
        }
        let (prim, signed) = if code & schema::PRIM_POINTER != 0 {
            (Prim::Ptr, false)
        } else if code & schema::PRIM_FLOAT != 0 {
            match code & 0x3f {
                1 => (Prim::F32, false),
                2 => (Prim::F64, false),
                _ => return None,
            }
        } else {
            let prim = match code & 0x1f {
                0 => Prim::I8,
                1 => Prim::I16,
                2 => Prim::I32,
                3 => Prim::I64,
                4 => Prim::I128,
                _ => return None,
            };
            (prim, code & schema::PRIM_SIGNED != 0)
        };
        Some(Scalar {
            prim,
            signed,
            valid_lo: self.rec.u128(S::ScStart, id as usize),
            valid_hi: self.rec.u128(S::ScEnd, id as usize),
        })
    }

    pub fn layout(&mut self, id: u32) -> Option<u32> {
        if let Some(found) = self.layout_map.get(&id) {
            return Some(*found);
        }
        let row = id as usize;
        let rec = self.rec;
        let size = rec.u64(S::LaySize, row);
        let align = 1u32 << rec.u8(S::LayAlign, row);
        let repr_code = rec.u8(S::LayRepr, row);
        let uninhabited = repr_code & 0x80 != 0;
        let repr = match repr_code & 0x7f {
            schema::REPR_SCALAR => Repr::Scalar(self.scalar(rec.u32(S::LayScA, row))?),
            schema::REPR_SCALAR_PAIR => Repr::Pair(self.scalar(rec.u32(S::LayScA, row))?, self.scalar(rec.u32(S::LayScB, row))?),
            schema::REPR_MEMORY_SIZED => Repr::Memory,
            schema::REPR_MEMORY => Repr::Unsized,
            _ => return None,
        };
        let repr = if uninhabited && size == 0 { Repr::Uninhabited } else { repr };
        let mut offsets = Vec::new();
        let fields_kind = rec.u8(S::LayFields, row);
        if fields_kind == schema::FIELDS_ARBITRARY {
            for at in rec.csr(S::LayFieldStart, row) {
                offsets.push(rec.u64(S::FieldOffset, at));
            }
        }
        let variants_kind = rec.u8(S::LayVariants, row);
        let mut variants = Vec::new();
        let mut tag = None;
        let mut variant = NONE;
        match variants_kind {
            schema::VARIANTS_SINGLE => variant = rec.u32(S::LayVariantIndex, row),
            schema::VARIANTS_DIRECT | schema::VARIANTS_NICHE => {
                let scalar = self.scalar(rec.u32(S::LayTag, row))?;
                let tag_field = rec.u32(S::LayTagField, row) as usize;
                let offset = *offsets.get(tag_field)?;
                let encoding = if variants_kind == schema::VARIANTS_DIRECT {
                    Encoding::Direct
                } else {
                    Encoding::Niche {
                        untagged: rec.u32(S::LayUntagged, row),
                        lo: rec.u32(S::LayNicheLo, row),
                        hi: rec.u32(S::LayNicheHi, row),
                        start: rec.u128(S::LayNicheStart, row),
                    }
                };
                tag = Some((scalar, offset, encoding));
                for at in rec.csr(S::LayVariantStart, row) {
                    let variant_row = rec.u32(S::VariantLayout, at);
                    variants.push(self.layout(variant_row)?);
                }
            }
            _ => {}
        }
        let layout = Layout {
            size,
            align,
            repr,
            offsets,
            variant,
            tag,
            variants,
        };
        let my = self.world.layouts.len() as u32;
        self.world.layouts.push(layout);
        self.layout_map.insert(id, my);
        Some(my)
    }

    pub fn layouts(&mut self, stats: &mut ImportStats) {
        for row in 0..self.rec.rows(S::LayTy) {
            let ty_id = self.rec.u32(S::LayTy, row);
            if ty_id == NONE {
                continue;
            }
            let Some(ty) = self.ty(ty_id) else { continue };
            let Some(layout) = self.layout(row as u32) else { continue };
            self.world.layout_of.insert(ty, layout);
            stats.layouts += 1;
        }
    }

    pub fn monos(&mut self, stats: &mut ImportStats) {
        for row in 0..self.rec.rows(S::MonoDef) {
            if self.rec.u8(S::MonoKind, row) != schema::MONO_ITEM {
                continue;
            }
            let def = self.rec.u32(S::MonoDef, row);
            let Some(&my) = self.def_map.get(&def) else { continue };
            let list = self.rec.u32(S::MonoList, row);
            let Some(args) = self.args(list) else { continue };
            let Some(sig) = parse_sig(self.rec.str(self.rec.u32(S::MonoSig, row))) else {
                continue;
            };
            let abi = self.rec.u32(S::MonoAbi, row) as usize;
            let mut passes = Vec::new();
            let mut casts = Vec::new();
            for at in self.rec.csr(S::AbiArgStart, abi) {
                let mut parts = Vec::new();
                for part in self.rec.csr(S::ArgCastStart, at) {
                    let code = self.rec.u8(S::CastType, part) as usize;
                    let Some(ty) = Type::ALL.get(code) else { continue };
                    parts.push((self.rec.u64(S::CastOffset, part), *ty));
                }
                casts.push(parts);
                passes.push(match self.rec.u8(S::ArgMode, at) {
                    schema::PASS_IGNORE => Pass::Ignore,
                    schema::PASS_DIRECT => Pass::Direct,
                    schema::PASS_PAIR => Pass::Pair,
                    schema::PASS_CAST => Pass::Cast,
                    schema::PASS_INDIRECT => Pass::Indirect,
                    schema::PASS_INDIRECT_ON_STACK => Pass::IndirectOnStack,
                    _ => Pass::Unsupported,
                });
            }
            if passes.is_empty() {
                continue;
            }
            let ret = passes.remove(0);
            let ret_cast = casts.remove(0);
            let args_tuple = self.world.tys.tuple(&args);
            let symbol = self.rec.str(self.rec.u32(S::MonoSymbol, row)).to_string();
            let mono = Mono {
                symbol,
                sig,
                args: passes,
                ret,
                local: true,
                arg_casts: casts,
                ret_cast,
            };
            self.world.add_mono(my, args_tuple, mono);
            stats.monos += 1;
        }
    }

    pub fn signatures(&mut self, stats: &mut ImportStats) {
        let pairs: Vec<(u32, u32)> = self.def_map.iter().map(|(rec, my)| (*rec, *my)).collect();
        for (rec_def, my) in pairs {
            if !matches!(self.world.kind(my), DefKind::Fn | DefKind::AssocFn) {
                continue;
            }
            let ty_id = self.rec.def_type(rec_def);
            if ty_id == NONE {
                continue;
            }
            let theirs = self.ty(ty_id);
            let ours = self.world.def_ty[my as usize];
            if theirs != Some(ours) {
                stats.signatures_differ += 1;
                self.world.def_ty[my as usize] = Ty::NONE;
            }
        }
    }
}

pub fn import_local(world: &mut World, bytes: &[u8]) -> Result<ImportStats, String> {
    let rec = Record::parse(bytes).map_err(|error| format!("{error:?}"))?;
    let mut stats = ImportStats::default();
    let mut import = Import::new(&rec, world);
    import.match_local_defs(&mut stats);
    import.signatures(&mut stats);
    import.layouts(&mut stats);
    import.monos(&mut stats);
    world.exported = true;
    Ok(stats)
}
