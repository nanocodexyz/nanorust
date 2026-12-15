use super::{Lower, Place, V};
use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, NONE, Repr};
use crate::{Error, R, unsupported};
use nanorust_ir::{
    BinaryOp, Block, CastOp, FloatCC, FuncId, IntCC, Lanes, Linkage, MemFlags, Signature, Type, Value, VectorOp, Visibility,
};

pub(super) type ZipOffsets = (u64, u64, u64, u64, Ty, Ty);

pub(super) struct ArrayIntoIterOffsets {
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) data_off: u64,
    pub(super) len: u64,
    pub(super) elem_ty: Ty,
}

pub(super) struct VecIntoIterOffsets {
    pub(super) buf_off: u64,
    pub(super) cap_off: u64,
    pub(super) ptr_off: u64,
    pub(super) end_off: u64,
    pub(super) elem_ty: Ty,
}

pub(super) struct OptionIntoIterOffsets {
    pub(super) opt_off: u64,
    pub(super) opt_ty: Ty,
    pub(super) elem_ty: Ty,
}

pub(super) struct FlattenIterOffsets {
    pub(super) iter_off: u64,
    pub(super) fuse_opt_ty: Ty,
    pub(super) outer_ty: Ty,
    pub(super) front_off: u64,
    pub(super) back_off: u64,
    pub(super) inner_opt_ty: Ty,
    pub(super) inner_ty: Ty,
}

pub(super) struct ChainIterOffsets {
    pub(super) a_off: u64,
    pub(super) a_opt_ty: Ty,
    pub(super) a_ty: Ty,
    pub(super) b_off: u64,
    pub(super) b_opt_ty: Ty,
    pub(super) b_ty: Ty,
}

pub(super) struct SkipIterOffsets {
    pub(super) iter_off: u64,
    pub(super) n_off: u64,
    pub(super) inner_ty: Ty,
}

pub(super) struct RevIterOffsets {
    pub(super) iter_off: u64,
    pub(super) inner_ty: Ty,
}

pub(super) struct FromFnIterOffsets {
    pub(super) fn_off: u64,
    pub(super) fn_ty: Ty,
}

enum StrPat {
    Bytes(Value, Value),
    CharSlice(Value, Value),
    CharPred(Place, Ty),
}

pub(super) struct DropState {
    pub(super) pad: Option<Block>,
    pub(super) depth: u8,
    pub(super) visiting: Vec<Ty>,
    pub(super) budget: u32,
}

impl DropState {
    pub(super) fn new(pad: Option<Block>) -> Self {
        Self {
            pad,
            depth: 0,
            visiting: Vec::new(),
            budget: 1024,
        }
    }
}

impl<'a> Lower<'a> {
    pub(crate) fn has_sysroot_nrx(&self) -> bool {
        self.world
            .ext
            .recs
            .iter()
            .any(|rec| matches!(rec.krate(), "core" | "alloc" | "std"))
    }

    pub(super) fn is_truly_unsized(&mut self, ty: Ty) -> R<bool> {
        let k = self.world.tys.kind(ty);
        if matches!(k, K::Str | K::Slice | K::Dyn | K::Foreign) {
            return Ok(true);
        }
        let lay = self.lay(ty)?;
        if lay.repr != Repr::Unsized || lay.size > 0 {
            return Ok(false);
        }
        if k == K::Adt {
            let def = self.world.tys.a(ty);
            if matches!(self.world.name(def), "Path" | "OsStr" | "CStr" | "Slice") {
                return Ok(true);
            }
            if self.world.load_adt(def)
                && self.world.kind(def) == DefKind::Struct
                && let Some(last) = self.world.def_fields[def as usize].last().map(|f| f.ty)
            {
                let args = self.world.tys.args_small(ty);
                let last_ty = if args.is_empty() { last } else { self.world.subst_ty(last, &args) };
                if last_ty != ty {
                    return self.is_truly_unsized(last_ty);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn sysroot_runtime_symbol(&self, name: &str) -> Option<(String, Signature)> {
        let (direct_suffix, rdl_suffix, sig) = match name {
            "__rust_alloc" => (
                "12___rust_alloc",
                Some("12___rust_alloc"),
                Signature::new(&[Type::I64, Type::I64], &[Type::Ptr]),
            ),
            "__rust_dealloc" => (
                "14___rust_dealloc",
                Some("14___rust_dealloc"),
                Signature::new(&[Type::Ptr, Type::I64, Type::I64], &[]),
            ),
            "__rust_realloc" => (
                "14___rust_realloc",
                Some("14___rust_realloc"),
                Signature::new(&[Type::Ptr, Type::I64, Type::I64, Type::I64], &[Type::Ptr]),
            ),
            "__rust_alloc_zeroed" => (
                "19___rust_alloc_zeroed",
                Some("19___rust_alloc_zeroed"),
                Signature::new(&[Type::I64, Type::I64], &[Type::Ptr]),
            ),
            "__std_catch_unwind_cleanup" => (
                "9panicking12catch_unwind7cleanup",
                None,
                Signature::new(&[Type::Ptr], &[Type::Ptr, Type::Ptr]),
            ),
            _ => return None,
        };
        let mut rdl_prefix: Option<String> = None;
        for rec in &self.world.ext.recs {
            let krate = rec.krate();
            if krate != "alloc" && krate != "std" {
                continue;
            }
            let rows = rec.rows(nanorust_export::S::MonoSymbol);
            for row in 0..rows {
                let sym = rec.str(rec.u32(nanorust_export::S::MonoSymbol, row));
                if sym.ends_with(direct_suffix) {
                    return Some((sym.to_string(), sig));
                }
                if rdl_prefix.is_none()
                    && let Some(prefix) = sym.strip_suffix("11___rdl_alloc")
                {
                    rdl_prefix = Some(prefix.to_string());
                }
            }
        }
        if let (Some(prefix), Some(suffix)) = (rdl_prefix, rdl_suffix) {
            return Some((format!("{prefix}{suffix}"), sig));
        }
        if !self.world.exported && !self.has_sysroot_nrx() {
            let standalone_sym = match name {
                "__rust_alloc" => Some("__nanorust_alloc"),
                "__rust_dealloc" => Some("__nanorust_dealloc"),
                "__rust_realloc" => Some("__nanorust_realloc"),
                "__rust_alloc_zeroed" => Some("__nanorust_alloc_zeroed"),
                _ => None,
            };
            if let Some(sym) = standalone_sym {
                return Some((sym.to_string(), sig));
            }
        }
        None
    }

    pub(super) fn alloc_import(&mut self, name: &str) -> Option<FuncId> {
        if let Some(&id) = self.ctx.imports.get(name) {
            return Some(id);
        }
        let (symbol, sig) = match self.world.panic_symbols.get(name) {
            Some(entry) => entry.clone(),
            None => self.sysroot_runtime_symbol(name)?,
        };
        let id = self
            .ctx
            .get_or_declare_func(self.module, &symbol, sig, Linkage::Import, Visibility::Default);
        self.ctx.imports.insert(name.to_string(), id);
        Some(id)
    }

    pub(super) fn drop_glue_inline(&mut self, addr: Value, ty: Ty, kind: K, state: &mut DropState) -> R<bool> {
        if kind == K::Tuple {
            let elems = self.world.tys.args_of(ty).to_vec();
            let lay = self.lay(ty)?;
            state.depth += 1;
            for (idx, elem_ty) in elems.into_iter().enumerate() {
                if self.needs_drop(elem_ty)? {
                    let off = lay.offsets[idx];
                    let faddr = if off == 0 {
                        addr
                    } else {
                        let o = self.b.iconst(Type::Ptr, off as u128);
                        self.b.binary(BinaryOp::Iadd, addr, o)
                    };
                    self.drop_glue_depth(faddr, elem_ty, state)?;
                }
            }
            state.depth -= 1;
            return Ok(true);
        }
        if kind == K::Array {
            let count = self.world.tys.b(ty) as u64;
            let elem_ty = self.world.tys.inner(ty);
            if count > 0 && self.needs_drop(elem_ty)? {
                let elem_lay = self.lay(elem_ty)?;
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                let len_val = self.b.iconst(Type::I64, count as u128);
                self.b.def_var(idx_var, zero);
                let header = self.b.create_block();
                let body_block = self.b.create_block();
                let exit = self.b.create_block();
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len_val);
                self.b.brif(more, body_block, &[], exit, &[]);
                self.b.switch_to_block(body_block);
                let one = self.b.iconst(Type::I64, 1);
                let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next_idx);
                let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
                let offset = self.b.binary(BinaryOp::Imul, idx, elem_size);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
                let elem_addr = self.b.binary(BinaryOp::Iadd, addr, offset);
                state.depth += 1;
                self.drop_glue_depth(elem_addr, elem_ty, state)?;
                state.depth -= 1;
                self.b.jump(header, &[]);
                self.b.switch_to_block(exit);
            }
            return Ok(true);
        }
        if kind == K::Adt {
            let def = self.world.tys.a(ty);
            if self.try_drop_std_adt(addr, ty, def, state)? {
                return Ok(true);
            }
            let mut local_drop_abi = None;
            let explicit_drop = self.has_explicit_drop_impl(ty);
            if explicit_drop {
                let mut resolved_local = false;
                if let Some(drop_trait) = self.world.lang_def("drop")
                    && let Some(drop_method) = self.world.trait_method(drop_trait, "drop")
                    && let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(drop_method, &[ty])
                {
                    let args_t = self.world.tys.tuple(&impl_args);
                    if (!self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, args_t).is_some())
                        && let Ok(abi) = self.abi_for(impl_fn, args_t, NONE)
                        && abi.args.len() == 1
                        && abi.args[0] == crate::world::Pass::Direct
                        && abi.sig.returns.is_empty()
                    {
                        local_drop_abi = Some(abi);
                        resolved_local = true;
                    }
                }
                if !resolved_local {
                    return Ok(false);
                }
            }
            let adt_kind = self.world.kind(def);
            let loaded = !self.world.ext.def_src.contains_key(&def) || self.world.load_adt(def);
            if loaded && adt_kind == DefKind::Struct {
                let (lay, field_tys) = self.field_layout(ty, NONE)?;
                if field_tys.len() > 256 {
                    return Ok(false);
                }
                if let Some(abi) = local_drop_abi {
                    match (state.pad, abi.can_unwind) {
                        (Some(pad), true) => {
                            let next = self.b.create_block();
                            self.b
                                .invoke(nanorust_ir::Callee::Direct(abi.func), &[addr], &[], (next, &[]), (pad, &[]));
                            self.b.switch_to_block(next);
                        }
                        _ => {
                            self.b.call(abi.func, &[addr], &[]);
                        }
                    }
                }
                if !self.dead() {
                    let field_count = field_tys.len();
                    state.depth += 1;
                    for (idx, field_ty) in field_tys.into_iter().enumerate() {
                        if self.needs_drop(field_ty)? {
                            let off = match lay.offsets.get(idx).copied() {
                                Some(o) => o,
                                None if field_count == 1 && idx == 0 => 0,
                                None => {
                                    state.depth -= 1;
                                    return Ok(false);
                                }
                            };
                            let faddr = if off == 0 {
                                addr
                            } else {
                                let o = self.b.iconst(Type::Ptr, off as u128);
                                self.b.binary(BinaryOp::Iadd, addr, o)
                            };
                            self.drop_glue_depth(faddr, field_ty, state)?;
                        }
                    }
                    state.depth -= 1;
                }
                return Ok(true);
            }
            if loaded && adt_kind == DefKind::Enum {
                let variants = self.world.def_variants[def as usize].clone();
                let type_args = self.world.tys.args_of(ty).to_vec();
                let mut droppable_variants: Vec<(u32, Vec<(usize, Ty)>)> = Vec::new();
                for variant in variants {
                    let fields = self.world.def_fields[variant as usize].clone();
                    let mut to_drop = Vec::new();
                    for (fi, f) in fields.into_iter().enumerate() {
                        let fty = self.world.tys.subst(f.ty, &type_args);
                        if !self.world.tys.has_param(fty) && self.needs_drop(fty)? {
                            to_drop.push((fi, fty));
                        }
                    }
                    if !to_drop.is_empty() {
                        droppable_variants.push((variant, to_drop));
                    }
                }
                if droppable_variants.len() > 128 {
                    return Ok(false);
                }
                if let Some(abi) = local_drop_abi {
                    match (state.pad, abi.can_unwind) {
                        (Some(pad), true) => {
                            let next = self.b.create_block();
                            self.b
                                .invoke(nanorust_ir::Callee::Direct(abi.func), &[addr], &[], (next, &[]), (pad, &[]));
                            self.b.switch_to_block(next);
                        }
                        _ => {
                            self.b.call(abi.func, &[addr], &[]);
                        }
                    }
                }
                if droppable_variants.is_empty() || self.dead() {
                    return Ok(true);
                }
                let exit = self.b.create_block();
                state.depth += 1;
                for (variant, fields) in droppable_variants {
                    let arm = self.b.create_block();
                    let next = self.b.create_block();
                    match self.variant_test(Place::Mem(addr, None), ty, variant)? {
                        Some(cond) => self.b.brif(cond, arm, &[], next, &[]),
                        None => self.b.jump(arm, &[]),
                    }
                    self.b.switch_to_block(arm);
                    for (fi, fty) in fields {
                        let fplace = self.project_field_any(Place::Mem(addr, None), ty, variant, fi as u32, NONE)?;
                        let faddr = self.place_addr(fplace, fty, NONE)?;
                        self.drop_glue_depth(faddr, fty, state)?;
                    }
                    self.b.jump(exit, &[]);
                    self.b.switch_to_block(next);
                }
                state.depth -= 1;
                self.b.jump(exit, &[]);
                self.b.switch_to_block(exit);
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn try_drop_std_adt(&mut self, addr: Value, ty: Ty, def: u32, state: &mut DropState) -> R<bool> {
        let manually_drop = self
            .world
            .def_hash
            .get(&def)
            .is_some_and(|h| self.world.ext.lang.get("manually_drop").copied() == Some(*h));
        if manually_drop {
            return Ok(true);
        }
        if let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ty)? {
            let elem_lay = self.lay(elem_ty)?;
            let dealloc_fn = if elem_lay.size > 0 {
                let Some(f) = self.alloc_import("__rust_dealloc") else {
                    return Ok(false);
                };
                Some(f)
            } else {
                None
            };
            let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
            if self.needs_drop(elem_ty)? {
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero);
                let head_bb = self.b.create_block();
                let body_bb = self.b.create_block();
                let after_bb = self.b.create_block();
                self.b.jump(head_bb, &[]);
                self.b.switch_to_block(head_bb);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, body_bb, &[], after_bb, &[]);
                self.b.switch_to_block(body_bb);
                let elem_addr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let mask = self.b.binary(BinaryOp::Isub, cap, one);
                    let sum = self.b.binary(BinaryOp::Iadd, head, idx);
                    let phys = self.b.binary(BinaryOp::Band, sum, mask);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, phys, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                state.depth += 1;
                self.drop_glue_depth(elem_addr, elem_ty, state)?;
                state.depth -= 1;
                if !self.dead() {
                    let next = self.b.binary(BinaryOp::Iadd, idx, one);
                    self.b.def_var(idx_var, next);
                    self.b.jump(head_bb, &[]);
                }
                self.b.switch_to_block(after_bb);
            }
            if let Some(dealloc) = dealloc_fn {
                let zero = self.b.iconst(Type::I64, 0);
                let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
                let free_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                self.b.switch_to_block(free_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                self.b.call(dealloc, &[ptr, bytes, align], &[]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(true);
        }
        if let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ty)? {
            let elem_lay = self.lay(elem_ty)?;
            let dealloc_fn = if elem_lay.size > 0 {
                match self.alloc_import("__rust_dealloc") {
                    Some(f) => Some(f),
                    None => return Ok(false),
                }
            } else {
                None
            };
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            if self.needs_drop(elem_ty)? {
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.def_var(idx_var, zero);
                let header = self.b.create_block();
                let body_block = self.b.create_block();
                let after_elems = self.b.create_block();
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, body_block, &[], after_elems, &[]);
                self.b.switch_to_block(body_block);
                let one = self.b.iconst(Type::I64, 1);
                let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next_idx);
                let elem_addr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, idx, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                state.depth += 1;
                self.drop_glue_depth(elem_addr, elem_ty, state)?;
                state.depth -= 1;
                if !self.dead() {
                    self.b.jump(header, &[]);
                }
                self.b.switch_to_block(after_elems);
            }
            if let Some(dealloc) = dealloc_fn {
                let zero = self.b.iconst(Type::I64, 0);
                let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
                let free_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                self.b.switch_to_block(free_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                self.b.call(dealloc, &[ptr, bytes, align], &[]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(true);
        }
        if (self.world.prelude_def("Box", true) == Some(def) || self.world.lang_def("owned_box") == Some(def))
            && !self.world.tys.args_of(ty).is_empty()
        {
            let lay = self.lay(ty)?;
            if matches!(lay.repr, Repr::Scalar(_)) {
                let elem_ty = self.world.tys.arg(ty, 0);
                let elem_lay = self.lay(elem_ty)?;
                let dealloc_fn = if elem_lay.size > 0 {
                    match self.alloc_import("__rust_dealloc") {
                        Some(f) => Some(f),
                        None => return Ok(false),
                    }
                } else {
                    None
                };
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                if self.needs_drop(elem_ty)? {
                    state.depth += 1;
                    self.drop_glue_depth(ptr, elem_ty, state)?;
                    state.depth -= 1;
                }
                if let Some(dealloc) = dealloc_fn
                    && !self.dead()
                {
                    let bytes = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                    self.b.call(dealloc, &[ptr, bytes, align], &[]);
                }
                return Ok(true);
            }
            if matches!(lay.repr, Repr::Pair(_, _)) || lay.size == 16 {
                let elem_ty = self.world.tys.arg(ty, 0);
                let ek = self.world.tys.kind(elem_ty);
                if matches!(ek, K::Slice | K::Str) {
                    let inner_ty = if ek == K::Str { Tys::U8 } else { self.world.tys.inner(elem_ty) };
                    let inner_lay = self.lay(inner_ty)?;
                    let dealloc_fn = if inner_lay.size > 0 {
                        match self.alloc_import("__rust_dealloc") {
                            Some(f) => Some(f),
                            None => return Ok(false),
                        }
                    } else {
                        None
                    };
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                    if self.needs_drop(inner_ty)? {
                        let idx_var = self.b.declare_var(Type::I64);
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.def_var(idx_var, zero);
                        let header = self.b.create_block();
                        let body_block = self.b.create_block();
                        let after_elems = self.b.create_block();
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(header);
                        let idx = self.b.use_var(idx_var);
                        let more = self.b.icmp(IntCC::Ult, idx, len);
                        self.b.brif(more, body_block, &[], after_elems, &[]);
                        self.b.switch_to_block(body_block);
                        let one = self.b.iconst(Type::I64, 1);
                        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                        self.b.def_var(idx_var, next_idx);
                        let elem_addr = if inner_lay.size == 0 {
                            ptr
                        } else {
                            let es = self.b.iconst(Type::I64, inner_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, idx, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        state.depth += 1;
                        self.drop_glue_depth(elem_addr, inner_ty, state)?;
                        state.depth -= 1;
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                        self.b.switch_to_block(after_elems);
                    }
                    if let Some(dealloc) = dealloc_fn
                        && !self.dead()
                    {
                        let zero = self.b.iconst(Type::I64, 0);
                        let has_len = self.b.icmp(IntCC::Ne, len, zero);
                        let free_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(has_len, free_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(free_bb);
                        let es = self.b.iconst(Type::I64, inner_lay.size as u128);
                        let bytes = self.b.binary(BinaryOp::Imul, len, es);
                        let align = self.b.iconst(Type::I64, inner_lay.align.max(1) as u128);
                        self.b.call(dealloc, &[ptr, bytes, align], &[]);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                    }
                    return Ok(true);
                }
                if ek == K::Dyn {
                    let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                        return Ok(false);
                    };
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                    let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                    let drop_fn = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable, 0);
                    let zero_ptr = self.b.iconst(Type::Ptr, 0);
                    let has_drop = self.b.icmp(IntCC::Ne, drop_fn, zero_ptr);
                    let run_drop = self.b.create_block();
                    let after_drop = self.b.create_block();
                    self.b.brif(has_drop, run_drop, &[], after_drop, &[]);
                    self.b.switch_to_block(run_drop);
                    let sig_id = self.module.add_sig(Signature::new(&[Type::Ptr], &[]));
                    match state.pad {
                        Some(pad) => {
                            let normal = self.b.create_block();
                            self.b.invoke(
                                nanorust_ir::Callee::Indirect(sig_id),
                                &[drop_fn, ptr],
                                &[],
                                (normal, &[]),
                                (pad, &[]),
                            );
                            self.b.switch_to_block(normal);
                            self.b.jump(after_drop, &[]);
                        }
                        None => {
                            self.b.call_indirect(sig_id, drop_fn, &[ptr], &[]);
                            self.b.jump(after_drop, &[]);
                        }
                    }
                    self.b.switch_to_block(after_drop);
                    let size = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 8);
                    let align = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 16);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let has_size = self.b.icmp(IntCC::Ne, size, zero64);
                    let free_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(has_size, free_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(free_bb);
                    self.b.call(dealloc_fn, &[ptr, size, align], &[]);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                    return Ok(true);
                }
            }
        }
        let path = self.world.path_small(def);
        if matches!(path.as_str(), "core::cell::BorrowRef" | "core::cell::BorrowRefMut") {
            let lay = self.lay(ty)?;
            if lay.size == 8 {
                let bptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let cur = self.b.load(Type::I64, MemFlags::aligned(8), bptr, 0);
                let one = self.b.iconst(Type::I64, 1);
                let next = if path == "core::cell::BorrowRef" {
                    self.b.binary(BinaryOp::Isub, cur, one)
                } else {
                    self.b.binary(BinaryOp::Iadd, cur, one)
                };
                self.b.store(MemFlags::aligned(8), next, bptr, 0);
                return Ok(true);
            }
        }
        if let Some((_, b_off, _, is_mut)) = self.ref_guard_offsets(ty)? {
            let bptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, b_off as i32);
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), bptr, 0);
            let one = self.b.iconst(Type::I64, 1);
            let next = if is_mut {
                self.b.binary(BinaryOp::Iadd, cur, one)
            } else {
                self.b.binary(BinaryOp::Isub, cur, one)
            };
            self.b.store(MemFlags::aligned(8), next, bptr, 0);
            return Ok(true);
        }
        if let Some(arr) = self.array_into_iter_offsets(ty)? {
            if !self.needs_drop(arr.elem_ty)? {
                return Ok(true);
            }
            let start = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.end_off as i32);
            let data_ptr = self.ptr_add(addr, arr.data_off);
            let elem_lay = self.lay(arr.elem_ty)?;
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, start);
            let header = self.b.create_block();
            let body_block = self.b.create_block();
            let after_elems = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, end);
            self.b.brif(more, body_block, &[], after_elems, &[]);
            self.b.switch_to_block(body_block);
            let one = self.b.iconst(Type::I64, 1);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, next_idx);
            let elem_addr = if elem_lay.size == 0 {
                data_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, data_ptr, off_p)
            };
            state.depth += 1;
            self.drop_glue_depth(elem_addr, arr.elem_ty, state)?;
            state.depth -= 1;
            if !self.dead() {
                self.b.jump(header, &[]);
            }
            self.b.switch_to_block(after_elems);
            return Ok(true);
        }
        if let Some(vi) = self.vec_into_iter_offsets(ty)? {
            let elem_lay = self.lay(vi.elem_ty)?;
            let dealloc_fn = if elem_lay.size > 0 {
                match self.alloc_import("__rust_dealloc") {
                    Some(f) => Some(f),
                    None => return Ok(false),
                }
            } else {
                None
            };
            let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.buf_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, vi.cap_off as i32);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
            if self.needs_drop(vi.elem_ty)? {
                let cur_var = self.b.declare_var(Type::Ptr);
                self.b.def_var(cur_var, if elem_lay.size == 0 { end } else { ptr });
                let header = self.b.create_block();
                let body_block = self.b.create_block();
                let after_elems = self.b.create_block();
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                let cur = self.b.use_var(cur_var);
                let more = self.b.icmp(IntCC::Ne, cur, if elem_lay.size == 0 { ptr } else { end });
                self.b.brif(more, body_block, &[], after_elems, &[]);
                self.b.switch_to_block(body_block);
                let (next_cur, elem_addr) = if elem_lay.size == 0 {
                    let one = self.b.iconst(Type::Ptr, 1);
                    (self.b.binary(BinaryOp::Isub, cur, one), ptr)
                } else {
                    let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                    (self.b.binary(BinaryOp::Iadd, cur, step), cur)
                };
                self.b.def_var(cur_var, next_cur);
                state.depth += 1;
                self.drop_glue_depth(elem_addr, vi.elem_ty, state)?;
                state.depth -= 1;
                if !self.dead() {
                    self.b.jump(header, &[]);
                }
                self.b.switch_to_block(after_elems);
            }
            if let Some(dealloc) = dealloc_fn
                && !self.dead()
            {
                let zero = self.b.iconst(Type::I64, 0);
                let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
                let free_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                self.b.switch_to_block(free_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                self.b.call(dealloc, &[buf, bytes, align], &[]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(true);
        }
        if self.try_drop_iter_adt(addr, ty, def, state)? {
            return Ok(true);
        }
        if self.try_drop_btree(addr, ty, def, state)? {
            return Ok(true);
        }
        self.try_drop_sync_or_map(addr, ty, def, state)
    }

    pub(super) fn emit_vec_grow(
        &mut self,
        addr: Value,
        ptr_off: u64,
        cap_off: u64,
        len_off: u64,
        elem_ty: Ty,
        additional: Value,
    ) -> R<bool> {
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size == 0 {
            return Ok(true);
        }
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(false);
        };
        let Some(realloc_fn) = self.alloc_import("__rust_realloc") else {
            return Ok(false);
        };
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
        let needed = self.b.binary(BinaryOp::Iadd, len, additional);
        let fits = self.b.icmp(IntCC::Ule, needed, cap);
        let grow_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(fits, done_bb, &[], grow_bb, &[]);
        self.b.switch_to_block(grow_bb);
        self.b.set_cold(grow_bb);
        let one = self.b.iconst(Type::I64, 1);
        let doubled = self.b.binary(BinaryOp::Ishl, cap, one);
        let use_doubled = self.b.icmp(IntCC::Ugt, doubled, needed);
        let cand = self.b.select(use_doubled, doubled, needed);
        let min_c = if elem_lay.size == 1 {
            8u128
        } else if elem_lay.size <= 1024 {
            4u128
        } else {
            1u128
        };
        let min_cap = self.b.iconst(Type::I64, min_c);
        let below_min = self.b.icmp(IntCC::Ult, cand, min_cap);
        let new_cap = self.b.select(below_min, min_cap, cand);
        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
        let new_bytes = self.b.binary(BinaryOp::Imul, new_cap, es);
        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
        let zero = self.b.iconst(Type::I64, 0);
        let is_zero = self.b.icmp(IntCC::Eq, cap, zero);
        let alloc_bb = self.b.create_block();
        let realloc_bb = self.b.create_block();
        let store_bb = self.b.create_block();
        let new_ptr_var = self.b.declare_var(Type::Ptr);
        self.b.brif(is_zero, alloc_bb, &[], realloc_bb, &[]);
        self.b.switch_to_block(alloc_bb);
        let fresh = self.b.call(alloc_fn, &[new_bytes, align], &[Type::Ptr])[0];
        self.b.def_var(new_ptr_var, fresh);
        self.b.jump(store_bb, &[]);
        self.b.switch_to_block(realloc_bb);
        let old_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
        let old_bytes = self.b.binary(BinaryOp::Imul, cap, es);
        let grown = self.b.call(realloc_fn, &[old_ptr, old_bytes, align, new_bytes], &[Type::Ptr])[0];
        self.b.def_var(new_ptr_var, grown);
        self.b.jump(store_bb, &[]);
        self.b.switch_to_block(store_bb);
        let final_ptr = self.b.use_var(new_ptr_var);
        self.b.store(MemFlags::aligned(8), final_ptr, addr, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), new_cap, addr, cap_off as i32);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    pub(super) fn slice_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty, bool)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let is_iter = p == "core::slice::iter::Iter" || p == "core::slice::Iter";
        let is_mut = !is_iter && (p == "core::slice::iter::IterMut" || p == "core::slice::IterMut");
        if !is_iter && !is_mut {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(ptr_idx) = fields.iter().position(|f| self.world.syms.str(f.name) == "ptr") else {
            return Ok(None);
        };
        let Some(end_idx) = fields.iter().position(|f| self.world.syms.str(f.name) == "end_or_len") else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[ptr_idx], lay.offsets[end_idx], elem_ty, is_mut)))
    }

    pub(super) fn construct_slice_iter(&mut self, slice_ptr: Value, slice_len: Value, iter_ty: Ty) -> R<Option<V>> {
        let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(iter_ty)? else {
            return Ok(None);
        };
        let elem_lay = self.lay(elem_ty)?;
        let lay = self.lay(iter_ty)?;
        let slot = self.slot(lay.size, lay.align)?;
        let end_or_len = if elem_lay.size == 0 {
            self.b.cast(CastOp::Bitcast, Type::Ptr, slice_len)
        } else {
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let bytes = self.b.binary(BinaryOp::Imul, slice_len, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, bytes);
            self.b.binary(BinaryOp::Iadd, slice_ptr, off_p)
        };
        self.b.store(MemFlags::aligned(8), slice_ptr, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), end_or_len, slot, end_off as i32);
        self.canonical_owned(slot, iter_ty).map(Some)
    }

    pub(super) fn enumerate_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::enumerate::Enumerate" && p != "core::iter::Enumerate" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&inner_ty) = args.last() else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(iter_idx) = fields.iter().position(|f| self.world.syms.str(f.name) == "iter") else {
            return Ok(None);
        };
        let Some(count_idx) = fields.iter().position(|f| self.world.syms.str(f.name) == "count") else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[iter_idx], lay.offsets[count_idx], inner_ty)))
    }

    pub(super) fn zip_iter_offsets(&mut self, ty: Ty) -> R<Option<ZipOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::zip::Zip" && p != "core::iter::Zip" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        if args.len() < 2 {
            return Ok(None);
        }
        let a_ty = args[args.len() - 2];
        let b_ty = args[args.len() - 1];
        self.world.load_adt(adt);
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(ai) = fields.iter().position(|f| self.world.syms.str(f.name) == "a") else {
            return Ok(None);
        };
        let Some(bi) = fields.iter().position(|f| self.world.syms.str(f.name) == "b") else {
            return Ok(None);
        };
        let Some(ii) = fields.iter().position(|f| self.world.syms.str(f.name) == "index") else {
            return Ok(None);
        };
        let Some(li) = fields.iter().position(|f| self.world.syms.str(f.name) == "len") else {
            return Ok(None);
        };
        Ok(Some((
            lay.offsets[ai],
            lay.offsets[bi],
            lay.offsets[ii],
            lay.offsets[li],
            a_ty,
            b_ty,
        )))
    }

    fn range_int_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.lang_def("Range") != Some(adt) {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        let ek = self.world.tys.kind(elem_ty);
        if !ek.is_int() {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(si) = fields.iter().position(|f| self.world.syms.str(f.name) == "start") else {
            return Ok(None);
        };
        let Some(ei) = fields.iter().position(|f| self.world.syms.str(f.name) == "end") else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[si], lay.offsets[ei], elem_ty)))
    }

    fn range_inclusive_int_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.lang_def("RangeInclusive") != Some(adt) {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        let ek = self.world.tys.kind(elem_ty);
        if !ek.is_int() {
            return Ok(None);
        }
        let Some((s_off, _)) = self.adt_field_by_name(ty, "start")? else {
            return Ok(None);
        };
        let Some((e_off, _)) = self.adt_field_by_name(ty, "end")? else {
            return Ok(None);
        };
        let Some((ex_off, _)) = self.adt_field_by_name(ty, "exhausted")? else {
            return Ok(None);
        };
        Ok(Some((s_off, e_off, ex_off, elem_ty)))
    }

    fn range_from_int_offsets(&mut self, ty: Ty) -> R<Option<(u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.lang_def("RangeFrom") != Some(adt) {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        if !self.world.tys.kind(elem_ty).is_int() {
            return Ok(None);
        }
        let Some((s_off, _)) = self.adt_field_by_name(ty, "start")? else {
            return Ok(None);
        };
        Ok(Some((s_off, elem_ty)))
    }

    fn int_min_max_bits(&self, ty: Ty) -> (u128, u128) {
        match self.world.tys.kind(ty) {
            K::I8 => (i8::MIN as u8 as u128, i8::MAX as u8 as u128),
            K::I16 => (i16::MIN as u16 as u128, i16::MAX as u16 as u128),
            K::I32 => (i32::MIN as u32 as u128, i32::MAX as u32 as u128),
            K::I64 | K::Isize => (i64::MIN as u64 as u128, i64::MAX as u64 as u128),
            K::I128 => (i128::MIN as u128, i128::MAX as u128),
            K::U8 => (0, u8::MAX as u128),
            K::U16 => (0, u16::MAX as u128),
            K::U32 => (0, u32::MAX as u128),
            K::U64 | K::Usize => (0, u64::MAX as u128),
            K::U128 => (0, u128::MAX),
            _ => (0, 0),
        }
    }

    pub(super) fn tra_iter_item_ty(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some((_, _, elem_ty, is_mut)) = self.slice_iter_offsets(ty)? {
            return Ok(Some(self.world.tys.reference(elem_ty, is_mut)));
        }
        if let Some((_, _, elem_ty)) = self.range_int_offsets(ty)?
            && !matches!(self.world.tys.kind(elem_ty), K::I128 | K::U128)
        {
            return Ok(Some(elem_ty));
        }
        if let Some((_, _, _, elem_ty)) = self.range_inclusive_int_offsets(ty)?
            && !matches!(self.world.tys.kind(elem_ty), K::I128 | K::U128)
        {
            return Ok(Some(elem_ty));
        }
        if let Some((_, _, _, _, a_ty, b_ty)) = self.zip_iter_offsets(ty)?
            && let (Some(ia), Some(ib)) = (self.tra_iter_item_ty(a_ty)?, self.tra_iter_item_ty(b_ty)?)
        {
            return Ok(Some(self.world.tys.tuple(&[ia, ib])));
        }
        Ok(None)
    }

    fn emit_tra_iter_len(&mut self, addr: Value, ty: Ty) -> R<Value> {
        if let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(ty)? {
            let elem_lay = self.lay(elem_ty)?;
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, end_off as i32);
            if elem_lay.size == 0 {
                return Ok(self.b.cast(CastOp::Bitcast, Type::I64, end_or_len));
            }
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
            let bytes = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
            if elem_lay.size == 1 {
                return Ok(bytes);
            }
            if elem_lay.size.is_power_of_two() {
                let sh = self.b.iconst(Type::I64, elem_lay.size.trailing_zeros() as u128);
                return Ok(self.b.binary(BinaryOp::Ushr, bytes, sh));
            }
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            return Ok(self.b.binary(BinaryOp::Udiv, bytes, es));
        }
        if let Some((s_off, e_off, elem_ty)) = self.range_int_offsets(ty)? {
            let s_addr = if s_off == 0 {
                addr
            } else {
                let o = self.b.iconst(Type::Ptr, s_off as u128);
                self.b.binary(BinaryOp::Iadd, addr, o)
            };
            let e_addr = if e_off == 0 {
                addr
            } else {
                let o = self.b.iconst(Type::Ptr, e_off as u128);
                self.b.binary(BinaryOp::Iadd, addr, o)
            };
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let signed = self.world.tys.kind(elem_ty).is_signed();
            let cc = if signed { IntCC::Slt } else { IntCC::Ult };
            let has = self.b.icmp(cc, s, e);
            let diff = self.b.binary(BinaryOp::Isub, e, s);
            let st = match self.world.tys.kind(elem_ty) {
                K::I8 | K::U8 => Type::I8,
                K::I16 | K::U16 => Type::I16,
                K::I32 | K::U32 => Type::I32,
                _ => Type::I64,
            };
            let zero_t = self.b.iconst(st, 0);
            let raw = self.b.select(has, diff, zero_t);
            let len64 = if st == Type::I64 {
                raw
            } else {
                self.b.cast(CastOp::Zext, Type::I64, raw)
            };
            return Ok(len64);
        }
        let Some((_, _, idx_off, len_off, _, _)) = self.zip_iter_offsets(ty)? else {
            unreachable!("tra_iter_item_ty verified");
        };
        let idx = self.b.load(Type::I64, MemFlags::aligned(8), addr, idx_off as i32);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        Ok(self.b.binary(BinaryOp::Isub, len, idx))
    }

    fn emit_tra_iter_get(&mut self, addr: Value, ty: Ty, idx: Value) -> R<V> {
        if let Some((ptr_off, _, elem_ty, _)) = self.slice_iter_offsets(ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size == 0 {
                return Ok(V::Scalar(ptr));
            }
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, idx, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            return Ok(V::Scalar(self.b.binary(BinaryOp::Iadd, ptr, off_p)));
        }
        if let Some((s_off, _, elem_ty)) = self.range_int_offsets(ty)? {
            let s_addr = if s_off == 0 {
                addr
            } else {
                let o = self.b.iconst(Type::Ptr, s_off as u128);
                self.b.binary(BinaryOp::Iadd, addr, o)
            };
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let st = match self.world.tys.kind(elem_ty) {
                K::I8 | K::U8 => Type::I8,
                K::I16 | K::U16 => Type::I16,
                K::I32 | K::U32 => Type::I32,
                _ => Type::I64,
            };
            let idx_t = if st == Type::I64 {
                idx
            } else {
                self.b.cast(CastOp::Trunc, st, idx)
            };
            return Ok(V::Scalar(self.b.binary(BinaryOp::Iadd, s, idx_t)));
        }
        let Some((a_off, b_off, idx_off, _, a_ty, b_ty)) = self.zip_iter_offsets(ty)? else {
            unreachable!("tra_iter_item_ty verified");
        };
        let base_idx = self.b.load(Type::I64, MemFlags::aligned(8), addr, idx_off as i32);
        let cur = self.b.binary(BinaryOp::Iadd, base_idx, idx);
        let a_addr = if a_off == 0 {
            addr
        } else {
            let o = self.b.iconst(Type::Ptr, a_off as u128);
            self.b.binary(BinaryOp::Iadd, addr, o)
        };
        let b_addr = if b_off == 0 {
            addr
        } else {
            let o = self.b.iconst(Type::Ptr, b_off as u128);
            self.b.binary(BinaryOp::Iadd, addr, o)
        };
        let va = self.emit_tra_iter_get(a_addr, a_ty, cur)?;
        let vb = self.emit_tra_iter_get(b_addr, b_ty, cur)?;
        let ia = self.tra_iter_item_ty(a_ty)?.expect("tra item a");
        let ib = self.tra_iter_item_ty(b_ty)?.expect("tra item b");
        let tup_ty = self.world.tys.tuple(&[ia, ib]);
        self.construct(tup_ty, NONE, &[va, vb])
    }

    pub(super) fn ptr_add(&mut self, addr: Value, off: u64) -> Value {
        if off == 0 {
            addr
        } else {
            let o = self.b.iconst(Type::Ptr, off as u128);
            self.b.binary(BinaryOp::Iadd, addr, o)
        }
    }

    fn int_ir_type(&self, ty: Ty) -> Type {
        match self.world.tys.kind(ty) {
            K::I8 | K::U8 => Type::I8,
            K::I16 | K::U16 => Type::I16,
            K::I32 | K::U32 => Type::I32,
            K::I128 | K::U128 => Type::I128,
            _ => Type::I64,
        }
    }

    pub(super) fn adt_field_by_name(&mut self, ty: Ty, field_name: &str) -> R<Option<(u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(idx) = fields.iter().position(|f| self.world.syms.str(f.name) == field_name) else {
            return Ok(None);
        };
        if idx >= lay.offsets.len() || idx >= ftys.len() {
            return Ok(None);
        }
        Ok(Some((lay.offsets[idx], self.world.normalize_deep(ftys[idx]))))
    }

    pub(super) fn array_into_iter_offsets(&mut self, ty: Ty) -> R<Option<ArrayIntoIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::array::iter::IntoIter" && p != "core::array::IntoIter" {
            return Ok(None);
        }
        let Some((inner_off, md_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        if self.world.tys.kind(md_ty) != K::Adt {
            return Ok(None);
        }
        let md_adt = self.world.tys.a(md_ty);
        self.world.load_adt(md_adt);
        let (md_lay, md_ftys) = self.field_layout(md_ty, NONE)?;
        if md_lay.offsets.is_empty() || md_ftys.is_empty() {
            return Ok(None);
        }
        let poly_off = inner_off + md_lay.offsets[0];
        let poly_ty = self.world.normalize_deep(md_ftys[0]);
        let Some((alive_rel, alive_ty)) = self.adt_field_by_name(poly_ty, "alive")? else {
            return Ok(None);
        };
        let Some((data_rel, data_ty)) = self.adt_field_by_name(poly_ty, "data")? else {
            return Ok(None);
        };
        let Some((start_rel, _)) = self.adt_field_by_name(alive_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(alive_ty, "end")? else {
            return Ok(None);
        };
        if self.world.tys.kind(data_ty) != K::Array {
            return Ok(None);
        }
        let len = self.world.tys.b(data_ty) as u64;
        let mu_ty = self.world.tys.inner(data_ty);
        let elem_ty = if self.world.tys.kind(mu_ty) == K::Adt && !self.world.tys.args_of(mu_ty).is_empty() {
            self.world.tys.arg(mu_ty, 0)
        } else {
            let args = self.world.tys.args_of(ty);
            if args.is_empty() {
                return Ok(None);
            }
            args[0]
        };
        Ok(Some(ArrayIntoIterOffsets {
            start_off: poly_off + alive_rel + start_rel,
            end_off: poly_off + alive_rel + end_rel,
            data_off: poly_off + data_rel,
            len,
            elem_ty,
        }))
    }

    pub(super) fn vec_into_iter_offsets(&mut self, ty: Ty) -> R<Option<VecIntoIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p == "std::env::ArgsOs"
            && let Some((in_off, sys_ty)) = self.field_offset_by_name(ty, "inner")?
            && let Some((it_off, it_ty)) = self.field_offset_by_name(sys_ty, "iter")?
            && let Some(mut vi) = self.vec_into_iter_offsets(it_ty)?
        {
            let base = in_off + it_off;
            vi.buf_off += base;
            vi.cap_off += base;
            vi.ptr_off += base;
            vi.end_off += base;
            return Ok(Some(vi));
        }
        if p != "alloc::vec::into_iter::IntoIter" && p != "alloc::vec::IntoIter" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        if args.is_empty() {
            return Ok(None);
        }
        let elem_ty = args[0];
        if let Some((_, alloc_ty)) = self.adt_field_by_name(ty, "alloc")?
            && self.lay(alloc_ty)?.size != 0
        {
            return Ok(None);
        }
        let Some((buf_off, _)) = self.adt_field_by_name(ty, "buf")? else {
            return Ok(None);
        };
        let Some((cap_off, _)) = self.adt_field_by_name(ty, "cap")? else {
            return Ok(None);
        };
        let Some((ptr_off, _)) = self.adt_field_by_name(ty, "ptr")? else {
            return Ok(None);
        };
        let Some((end_off, _)) = self.adt_field_by_name(ty, "end")? else {
            return Ok(None);
        };
        Ok(Some(VecIntoIterOffsets {
            buf_off,
            cap_off,
            ptr_off,
            end_off,
            elem_ty,
        }))
    }

    pub(super) fn option_into_iter_offsets(&mut self, ty: Ty) -> R<Option<OptionIntoIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if !matches!(
            p.as_str(),
            "core::option::IntoIter" | "core::option::Iter" | "core::option::IterMut" | "core::result::IntoIter"
        ) {
            return Ok(None);
        }
        let Some((inner_off, item_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let (opt_rel, opt_ty) = if p == "core::result::IntoIter" {
            (0u64, item_ty)
        } else {
            let Some(pair) = self.adt_field_by_name(item_ty, "opt")? else {
                return Ok(None);
            };
            pair
        };
        if self.world.tys.kind(opt_ty) != K::Adt
            || self.world.prelude_def("Option", true) != Some(self.world.tys.a(opt_ty))
            || self.world.tys.args_of(opt_ty).len() != 1
        {
            return Ok(None);
        }
        let elem_ty = self.world.tys.arg(opt_ty, 0);
        Ok(Some(OptionIntoIterOffsets {
            opt_off: inner_off + opt_rel,
            opt_ty,
            elem_ty,
        }))
    }

    pub(super) fn flatten_iter_offsets(&mut self, ty: Ty) -> R<Option<FlattenIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::flatten::Flatten"
            && p != "core::iter::Flatten"
            && p != "core::iter::adapters::flatten::FlatMap"
            && p != "core::iter::FlatMap"
        {
            return Ok(None);
        }
        let Some((inner_off, compat_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((fuse_rel, fuse_ty)) = self.adt_field_by_name(compat_ty, "iter")? else {
            return Ok(None);
        };
        let Some((front_rel, front_opt_ty)) = self.adt_field_by_name(compat_ty, "frontiter")? else {
            return Ok(None);
        };
        let Some((back_rel, back_opt_ty)) = self.adt_field_by_name(compat_ty, "backiter")? else {
            return Ok(None);
        };
        if front_opt_ty != back_opt_ty {
            return Ok(None);
        }
        let Some((fuse_opt_rel, fuse_opt_ty)) = self.adt_field_by_name(fuse_ty, "iter")? else {
            return Ok(None);
        };
        let opt_def = self.world.prelude_def("Option", true);
        if self.world.tys.kind(fuse_opt_ty) != K::Adt
            || opt_def != Some(self.world.tys.a(fuse_opt_ty))
            || self.world.tys.args_of(fuse_opt_ty).len() != 1
        {
            return Ok(None);
        }
        if self.world.tys.kind(front_opt_ty) != K::Adt
            || opt_def != Some(self.world.tys.a(front_opt_ty))
            || self.world.tys.args_of(front_opt_ty).len() != 1
        {
            return Ok(None);
        }
        let outer_ty = self.world.tys.arg(fuse_opt_ty, 0);
        let inner_ty = self.world.tys.arg(front_opt_ty, 0);
        Ok(Some(FlattenIterOffsets {
            iter_off: inner_off + fuse_rel + fuse_opt_rel,
            fuse_opt_ty,
            outer_ty,
            front_off: inner_off + front_rel,
            back_off: inner_off + back_rel,
            inner_opt_ty: front_opt_ty,
            inner_ty,
        }))
    }

    pub(super) fn chain_iter_offsets(&mut self, ty: Ty) -> R<Option<ChainIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::chain::Chain" && p != "core::iter::Chain" {
            return Ok(None);
        }
        let Some((a_off, a_opt_ty)) = self.adt_field_by_name(ty, "a")? else {
            return Ok(None);
        };
        let Some((b_off, b_opt_ty)) = self.adt_field_by_name(ty, "b")? else {
            return Ok(None);
        };
        let opt_def = self.world.prelude_def("Option", true);
        if self.world.tys.kind(a_opt_ty) != K::Adt
            || opt_def != Some(self.world.tys.a(a_opt_ty))
            || self.world.tys.args_of(a_opt_ty).len() != 1
        {
            return Ok(None);
        }
        if self.world.tys.kind(b_opt_ty) != K::Adt
            || opt_def != Some(self.world.tys.a(b_opt_ty))
            || self.world.tys.args_of(b_opt_ty).len() != 1
        {
            return Ok(None);
        }
        Ok(Some(ChainIterOffsets {
            a_off,
            a_opt_ty,
            a_ty: self.world.tys.arg(a_opt_ty, 0),
            b_off,
            b_opt_ty,
            b_ty: self.world.tys.arg(b_opt_ty, 0),
        }))
    }

    pub(super) fn skip_iter_offsets(&mut self, ty: Ty) -> R<Option<SkipIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::skip::Skip" && p != "core::iter::Skip" {
            return Ok(None);
        }
        let Some((iter_off, inner_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((n_off, _)) = self.adt_field_by_name(ty, "n")? else {
            return Ok(None);
        };
        Ok(Some(SkipIterOffsets { iter_off, n_off, inner_ty }))
    }

    pub(super) fn rev_iter_offsets(&mut self, ty: Ty) -> R<Option<RevIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::rev::Rev" && p != "core::iter::Rev" {
            return Ok(None);
        }
        let Some((iter_off, inner_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        Ok(Some(RevIterOffsets { iter_off, inner_ty }))
    }

    pub(super) fn iter_from_fn_offsets(&mut self, ty: Ty) -> R<Option<FromFnIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::sources::from_fn::FromFn" && p != "core::iter::FromFn" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if lay.offsets.len() != 1 || ftys.len() != 1 {
            return Ok(None);
        }
        Ok(Some(FromFnIterOffsets {
            fn_off: lay.offsets[0],
            fn_ty: self.world.normalize_deep(ftys[0]),
        }))
    }

    fn can_into_iter(&mut self, src_ty: Ty, dst_ty: Ty) -> R<bool> {
        if src_ty == dst_ty {
            return Ok(true);
        }
        if self.world.tys.kind(src_ty).is_ref() && self.slice_iter_offsets(dst_ty)?.is_some() {
            let inner = self.world.tys.inner(src_ty);
            if matches!(self.world.tys.kind(inner), K::Slice | K::Array) || self.vec_field_offsets(inner)?.is_some() {
                return Ok(true);
            }
        }
        if self.world.tys.kind(src_ty) == K::Array
            && let Some(arr) = self.array_into_iter_offsets(dst_ty)?
            && self.world.tys.inner(src_ty) == arr.elem_ty
            && self.world.tys.b(src_ty) as u64 == arr.len
        {
            return Ok(true);
        }
        if let Some((_, _, _, vec_elem)) = self.vec_field_offsets(src_ty)?
            && let Some(vi) = self.vec_into_iter_offsets(dst_ty)?
            && vec_elem == vi.elem_ty
        {
            return Ok(true);
        }
        if let Some(oi) = self.option_into_iter_offsets(dst_ty)? {
            if src_ty == oi.opt_ty {
                return Ok(true);
            }
            if self.world.tys.kind(src_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(src_ty))
                && self.world.tys.args_of(src_ty).len() == 2
                && self.world.tys.arg(src_ty, 0) == oi.elem_ty
            {
                return Ok(true);
            }
            let sk = self.world.tys.kind(src_ty);
            let ek = self.world.tys.kind(oi.elem_ty);
            if matches!((sk, ek), (K::Ref, K::Ref) | (K::RefMut, K::RefMut)) {
                let s_inner = self.world.tys.inner(src_ty);
                let e_inner = self.world.tys.inner(oi.elem_ty);
                if self.world.tys.kind(s_inner) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(s_inner))
                    && self.world.tys.args_of(s_inner) == [e_inner]
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(super) fn iter_item_ty(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some((_, _, elem_ty, is_mut)) = self.slice_iter_offsets(ty)? {
            return Ok(Some(self.world.tys.reference(elem_ty, is_mut)));
        }
        if let Some((_, _, elem_ty)) = self.range_int_offsets(ty)? {
            return Ok(Some(elem_ty));
        }
        if let Some((_, _, _, elem_ty)) = self.range_inclusive_int_offsets(ty)? {
            return Ok(Some(elem_ty));
        }
        if let Some((_, elem_ty)) = self.range_from_int_offsets(ty)? {
            return Ok(Some(elem_ty));
        }
        if let Some(arr) = self.array_into_iter_offsets(ty)? {
            return Ok(Some(arr.elem_ty));
        }
        if let Some(vi) = self.vec_into_iter_offsets(ty)? {
            return Ok(Some(vi.elem_ty));
        }
        if let Some(oi) = self.option_into_iter_offsets(ty)? {
            return Ok(Some(oi.elem_ty));
        }
        if let Some((_, _, inner_ty)) = self.enumerate_iter_offsets(ty)?
            && let Some(item) = self.iter_item_ty(inner_ty)?
        {
            return Ok(Some(self.world.tys.tuple(&[Tys::USIZE, item])));
        }
        if let Some((_, _, _, _, a_ty, b_ty)) = self.zip_iter_offsets(ty)? {
            if let (Some(ia), Some(ib)) = (self.tra_iter_item_ty(a_ty)?, self.tra_iter_item_ty(b_ty)?) {
                return Ok(Some(self.world.tys.tuple(&[ia, ib])));
            }
            if let (Some(ia), Some(ib)) = (self.iter_item_ty(a_ty)?, self.iter_item_ty(b_ty)?) {
                return Ok(Some(self.world.tys.tuple(&[ia, ib])));
            }
        }
        if let Some(ch) = self.chain_iter_offsets(ty)?
            && let (Some(ia), Some(ib)) = (self.iter_item_ty(ch.a_ty)?, self.iter_item_ty(ch.b_ty)?)
            && ia == ib
        {
            return Ok(Some(ia));
        }
        if let Some(sk) = self.skip_iter_offsets(ty)? {
            return self.iter_item_ty(sk.inner_ty);
        }
        if let Some(rv) = self.rev_iter_offsets(ty)?
            && self.can_emit_iter_next_back(rv.inner_ty)?
        {
            return self.iter_item_ty(rv.inner_ty);
        }
        if let Some(fl) = self.flatten_iter_offsets(ty)?
            && let Some(outer_item) = self.iter_item_ty(fl.outer_ty)?
            && self.can_into_iter(outer_item, fl.inner_ty)?
        {
            return self.iter_item_ty(fl.inner_ty);
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(ty))
            && let Some(&box_inner) = self.world.tys.args_of(ty).first()
            && self.world.tys.kind(box_inner) == K::Dyn
            && let Some(iter_hash) = self.world.ext.lang.get("iterator").copied()
            && let Some(item) = self.world.normalize(iter_hash, box_inner, "Item")
        {
            return Ok(Some(item));
        }
        if let Some(ff) = self.iter_from_fn_offsets(ty)? {
            let opt_ret = match self.world.tys.kind(ff.fn_ty) {
                K::Closure => {
                    let id = self.world.tys.a(ff.fn_ty) as usize;
                    if self.world.closures[id].params.is_empty() {
                        let cargs = self.world.tys.args_small(ff.fn_ty);
                        let raw_ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                        Some(self.world.normalize_deep(raw_ret))
                    } else {
                        None
                    }
                }
                K::FnPtr => {
                    let args = self.world.tys.args_of(ff.fn_ty);
                    if args.len() == 1 { Some(args[0]) } else { None }
                }
                _ => None,
            };
            if let Some(r) = opt_ret
                && self.world.tys.kind(r) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(r))
                && self.world.tys.args_of(r).len() == 1
            {
                return Ok(Some(self.world.tys.arg(r, 0)));
            }
        }
        if let Some(item) = self.iter_item_ty_extra(ty)? {
            return Ok(Some(item));
        }
        if self.world.tys.kind(ty) == K::Adt
            && let Some(iter_trait) = self.world.lang_def("iterator")
            && let Some(next_def) = self.world.trait_method(iter_trait, "next")
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(next_def, &[ty])
            && {
                let rargs = self.world.tys.tuple(&rlist);
                !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some()
            }
            && let Some(iter_hash) = self.world.ext.lang.get("iterator").copied()
            && let Some(item) = self.world.normalize(iter_hash, ty, "Item")
            && !self.world.tys.has_param(item)
        {
            return Ok(Some(item));
        }
        Ok(None)
    }

    pub(super) fn can_emit_iter_len(&mut self, ty: Ty) -> R<bool> {
        let is_small_range = matches!(
            self.range_int_offsets(ty)?,
            Some((_, _, et)) if !matches!(self.world.tys.kind(et), K::I128 | K::U128)
        );
        if self.slice_iter_offsets(ty)?.is_some()
            || is_small_range
            || self.array_into_iter_offsets(ty)?.is_some()
            || self.vec_into_iter_offsets(ty)?.is_some()
        {
            return Ok(true);
        }
        if let Some((_, _, _, _, a_ty, b_ty)) = self.zip_iter_offsets(ty)? {
            return Ok(self.tra_iter_item_ty(a_ty)?.is_some() && self.tra_iter_item_ty(b_ty)?.is_some());
        }
        if let Some((_, _, inner_ty)) = self.enumerate_iter_offsets(ty)? {
            return self.can_emit_iter_len(inner_ty);
        }
        Ok(false)
    }

    pub(super) fn emit_iter_len(&mut self, addr: Value, ty: Ty) -> R<Value> {
        if self.slice_iter_offsets(ty)?.is_some() || self.range_int_offsets(ty)?.is_some() || self.zip_iter_offsets(ty)?.is_some() {
            return self.emit_tra_iter_len(addr, ty);
        }
        if let Some(arr) = self.array_into_iter_offsets(ty)? {
            let s = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.start_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.end_off as i32);
            return Ok(self.b.binary(BinaryOp::Isub, e, s));
        }
        if let Some(vi) = self.vec_into_iter_offsets(ty)? {
            let elem_lay = self.lay(vi.elem_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
            let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let diff = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
            if elem_lay.size <= 1 {
                return Ok(diff);
            }
            if elem_lay.size.is_power_of_two() {
                let sh = self.b.iconst(Type::I64, elem_lay.size.trailing_zeros() as u128);
                return Ok(self.b.binary(BinaryOp::Ushr, diff, sh));
            }
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            return Ok(self.b.binary(BinaryOp::Udiv, diff, es));
        }
        if let Some((inner_off, _, inner_ty)) = self.enumerate_iter_offsets(ty)? {
            let inner_addr = self.ptr_add(addr, inner_off);
            return self.emit_iter_len(inner_addr, inner_ty);
        }
        unreachable!("can_emit_iter_len verified")
    }

    pub(super) fn can_emit_iter_next_back(&mut self, ty: Ty) -> R<bool> {
        if self.slice_iter_offsets(ty)?.is_some()
            || self.range_int_offsets(ty)?.is_some()
            || self.range_inclusive_int_offsets(ty)?.is_some()
            || self.array_into_iter_offsets(ty)?.is_some()
            || self.vec_into_iter_offsets(ty)?.is_some()
            || self.option_into_iter_offsets(ty)?.is_some()
            || self.can_emit_iter_next_back_extra(ty)?
        {
            return Ok(true);
        }
        if let Some((_, _, inner_ty)) = self.enumerate_iter_offsets(ty)? {
            return Ok(self.can_emit_iter_next_back(inner_ty)? && self.can_emit_iter_len(inner_ty)?);
        }
        if let Some(rv) = self.rev_iter_offsets(ty)? {
            return Ok(self.iter_item_ty(rv.inner_ty)?.is_some());
        }
        if let Some(ch) = self.chain_iter_offsets(ty)? {
            return Ok(self.can_emit_iter_next_back(ch.a_ty)? && self.can_emit_iter_next_back(ch.b_ty)?);
        }
        Ok(false)
    }

    pub(super) fn emit_iter_next(&mut self, iter_addr: Value, iter_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let some_v = self
            .adt_variant_by_name(opt_def, "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let none_v = self
            .adt_variant_by_name(opt_def, "None")
            .ok_or(Error::Unsupported("Option::None", expr))?;

        if let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ptr_off as i32);
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, end_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            if elem_lay.size == 0 {
                let rem = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
                let zero = self.b.iconst(Type::I64, 0);
                let empty = self.b.icmp(IntCC::Eq, rem, zero);
                self.b.brif(empty, none_bb, &[], some_bb, &[]);
                self.b.switch_to_block(some_bb);
                let one = self.b.iconst(Type::I64, 1);
                let next_rem = self.b.binary(BinaryOp::Isub, rem, one);
                let next_end = self.b.cast(CastOp::Bitcast, Type::Ptr, next_rem);
                self.b.store(MemFlags::aligned(8), next_end, iter_addr, end_off as i32);
                let sval = self.construct(ret_ty, some_v, &[V::Scalar(ptr)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            } else {
                let empty = self.b.icmp(IntCC::Eq, ptr, end_or_len);
                self.b.brif(empty, none_bb, &[], some_bb, &[]);
                self.b.switch_to_block(some_bb);
                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                let next_ptr = self.b.binary(BinaryOp::Iadd, ptr, step);
                self.b.store(MemFlags::aligned(8), next_ptr, iter_addr, ptr_off as i32);
                let sval = self.construct(ret_ty, some_v, &[V::Scalar(ptr)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some((s_off, e_off, elem_ty)) = self.range_int_offsets(iter_ty)? {
            let s_addr = self.ptr_add(iter_addr, s_off);
            let e_addr = self.ptr_add(iter_addr, e_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let cc = if self.world.tys.kind(elem_ty).is_signed() {
                IntCC::Slt
            } else {
                IntCC::Ult
            };
            let has = self.b.icmp(cc, s, e);
            let st = self.int_ir_type(elem_ty);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let one = self.b.iconst(st, 1);
            let next_s = self.b.binary(BinaryOp::Iadd, s, one);
            self.store(Place::Mem(s_addr, None), V::Scalar(next_s), elem_ty)?;
            let sval = self.construct(ret_ty, some_v, &[V::Scalar(s)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some((s_off, e_off, ex_off, elem_ty)) = self.range_inclusive_int_offsets(iter_ty)? {
            let s_addr = self.ptr_add(iter_addr, s_off);
            let e_addr = self.ptr_add(iter_addr, e_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, ex_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            let le_cc = if self.world.tys.kind(elem_ty).is_signed() {
                IntCC::Sle
            } else {
                IntCC::Ule
            };
            let s_le_e = self.b.icmp(le_cc, s, e);
            let has = self.b.binary(BinaryOp::Band, not_ex, s_le_e);
            let st = self.int_ir_type(elem_ty);
            let (_, max_bits) = self.int_min_max_bits(elem_ty);
            let max_v = self.b.iconst(st, max_bits);
            let one = self.b.iconst(st, 1);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let is_max = self.b.icmp(IntCC::Eq, s, max_v);
            let next_s = self.b.binary(BinaryOp::Iadd, s, one);
            self.store(Place::Mem(s_addr, None), V::Scalar(next_s), elem_ty)?;
            self.b.store(MemFlags::aligned(1), is_max, iter_addr, ex_off as i32);
            let sval = self.construct(ret_ty, some_v, &[V::Scalar(s)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some((s_off, elem_ty)) = self.range_from_int_offsets(iter_ty)? {
            let s_addr = self.ptr_add(iter_addr, s_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let st = self.int_ir_type(elem_ty);
            let one = self.b.iconst(st, 1);
            let next_s = self.b.binary(BinaryOp::Iadd, s, one);
            self.store(Place::Mem(s_addr, None), V::Scalar(next_s), elem_ty)?;
            return self.construct(ret_ty, some_v, &[V::Scalar(s)]).map(Some);
        }

        if let Some(arr) = self.array_into_iter_offsets(iter_ty)? {
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, arr.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, arr.end_off as i32);
            let has = self.b.icmp(IntCC::Ult, start, end);
            let elem_lay = self.lay(arr.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let one = self.b.iconst(Type::I64, 1);
            let next_start = self.b.binary(BinaryOp::Iadd, start, one);
            self.b.store(MemFlags::aligned(8), next_start, iter_addr, arr.start_off as i32);
            let data_ptr = self.ptr_add(iter_addr, arr.data_off);
            let elem_addr = if elem_lay.size == 0 {
                data_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, start, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, data_ptr, off_p)
            };
            let item = self.read(Place::Mem(elem_addr, None), arr.elem_ty)?;
            let sval = self.construct(ret_ty, some_v, &[item])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(vi) = self.vec_into_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, vi.end_off as i32);
            let elem_lay = self.lay(vi.elem_ty)?;
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(empty, none_bb, &[], some_bb, &[]);
            self.b.switch_to_block(some_bb);
            let item = if elem_lay.size == 0 {
                let one = self.b.iconst(Type::Ptr, 1);
                let new_end = self.b.binary(BinaryOp::Isub, end, one);
                self.b.store(MemFlags::aligned(8), new_end, iter_addr, vi.end_off as i32);
                V::Zst
            } else {
                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                let next_ptr = self.b.binary(BinaryOp::Iadd, ptr, step);
                self.b.store(MemFlags::aligned(8), next_ptr, iter_addr, vi.ptr_off as i32);
                self.read(Place::Mem(ptr, None), vi.elem_ty)?
            };
            let sval = self.construct(ret_ty, some_v, &[item])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(oi) = self.option_into_iter_offsets(iter_ty)? {
            let opt_addr = self.ptr_add(iter_addr, oi.opt_off);
            let opt_place = Place::Mem(opt_addr, None);
            if let Some(is_some) = self.variant_test(opt_place, oi.opt_ty, some_v)? {
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let payload_p = self.project_field_any(opt_place, oi.opt_ty, some_v, 0, expr)?;
                let payload_v = self.read(payload_p, oi.elem_ty)?;
                let empty_opt = self.construct(oi.opt_ty, none_v, &[])?;
                self.store(opt_place, empty_opt, oi.opt_ty)?;
                let sval = self.construct(ret_ty, some_v, &[payload_v])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if let Some((a_off, b_off, idx_off, len_off, a_ty, b_ty)) = self.zip_iter_offsets(iter_ty)? {
            if let (Some(ia), Some(ib)) = (self.tra_iter_item_ty(a_ty)?, self.tra_iter_item_ty(b_ty)?) {
                let idx = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, idx_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, len_off as i32);
                let has = self.b.icmp(IntCC::Ult, idx, len);
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(has, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let one = self.b.iconst(Type::I64, 1);
                let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.store(MemFlags::aligned(8), next_idx, iter_addr, idx_off as i32);
                let a_addr = self.ptr_add(iter_addr, a_off);
                let b_addr = self.ptr_add(iter_addr, b_off);
                let va = self.emit_tra_iter_get(a_addr, a_ty, idx)?;
                let vb = self.emit_tra_iter_get(b_addr, b_ty, idx)?;
                let tup_ty = self.world.tys.tuple(&[ia, ib]);
                let tup = self.construct(tup_ty, NONE, &[va, vb])?;
                let sval = self.construct(ret_ty, some_v, &[tup])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
            if let (Some(ia), Some(ib)) = (self.iter_item_ty(a_ty)?, self.iter_item_ty(b_ty)?) {
                let opt_a_ty = self.world.tys.adt(opt_def, &[ia]);
                let opt_b_ty = self.world.tys.adt(opt_def, &[ib]);
                let tup_ty = self.world.tys.tuple(&[ia, ib]);
                let a_addr = self.ptr_add(iter_addr, a_off);
                let b_addr = self.ptr_add(iter_addr, b_off);
                let Some(a_opt) = self.emit_iter_next(a_addr, a_ty, opt_a_ty, expr)? else {
                    return Ok(None);
                };
                let dest = self.dest(ret_ty)?;
                let a_place = self.spill(a_opt, opt_a_ty)?;
                let Some(a_is_some) = self.variant_test(a_place, opt_a_ty, some_v)? else {
                    return Ok(None);
                };
                let got_a_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(a_is_some, got_a_bb, &[], none_bb, &[]);

                self.b.switch_to_block(got_a_bb);
                let va_p = self.project_field_any(a_place, opt_a_ty, some_v, 0, expr)?;
                let Some(b_opt) = self.emit_iter_next(b_addr, b_ty, opt_b_ty, expr)? else {
                    return Ok(None);
                };
                if !self.dead() {
                    let b_place = self.spill(b_opt, opt_b_ty)?;
                    let Some(b_is_some) = self.variant_test(b_place, opt_b_ty, some_v)? else {
                        return Ok(None);
                    };
                    let both_bb = self.b.create_block();
                    let drop_a_bb = self.b.create_block();
                    self.b.brif(b_is_some, both_bb, &[], drop_a_bb, &[]);

                    self.b.switch_to_block(both_bb);
                    let va = self.read(va_p, ia)?;
                    let vb_p = self.project_field_any(b_place, opt_b_ty, some_v, 0, expr)?;
                    let vb = self.read(vb_p, ib)?;
                    let tup = self.construct(tup_ty, NONE, &[va, vb])?;
                    let sval = self.construct(ret_ty, some_v, &[tup])?;
                    if let Some(d) = dest {
                        self.store(d, sval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(drop_a_bb);
                    if self.needs_drop(ia)? {
                        let va_addr = self.place_addr(va_p, ia, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(va_addr, ia, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(none_bb, &[]);
                    }
                }

                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if let Some((iter_off, count_off, inner_ty)) = self.enumerate_iter_offsets(iter_ty)?
            && let Some(inner_item_ty) = self.iter_item_ty(inner_ty)?
        {
            let inner_opt_ty = self.world.tys.adt(opt_def, &[inner_item_ty]);
            let inner_addr = self.ptr_add(iter_addr, iter_off);
            if let Some(inner_opt) = self.emit_iter_next(inner_addr, inner_ty, inner_opt_ty, expr)? {
                let inner_place = self.spill(inner_opt, inner_opt_ty)?;
                if let Some(is_some) = self.variant_test(inner_place, inner_opt_ty, some_v)? {
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let item_p = self.project_field_any(inner_place, inner_opt_ty, some_v, 0, expr)?;
                    let item_v = self.read(item_p, inner_item_ty)?;
                    let count = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, count_off as i32);
                    let one = self.b.iconst(Type::I64, 1);
                    let next_count = self.b.binary(BinaryOp::Iadd, count, one);
                    self.b.store(MemFlags::aligned(8), next_count, iter_addr, count_off as i32);
                    let tup_ty = self.world.tys.tuple(&[Tys::USIZE, inner_item_ty]);
                    let tup = self.construct(tup_ty, NONE, &[V::Scalar(count), item_v])?;
                    let sval = self.construct(ret_ty, some_v, &[tup])?;
                    if let Some(d) = dest {
                        self.store(d, sval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let nval = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if let Some(rv) = self.rev_iter_offsets(iter_ty)?
            && self.can_emit_iter_next_back(rv.inner_ty)?
        {
            let inner_addr = self.ptr_add(iter_addr, rv.iter_off);
            return self.emit_iter_next_back(inner_addr, rv.inner_ty, ret_ty, expr);
        }

        if let Some(sk) = self.skip_iter_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(sk.inner_ty)?
        {
            let inner_addr = self.ptr_add(iter_addr, sk.iter_off);
            let dest = self.dest(ret_ty)?;
            let loop_head = self.b.create_block();
            let skip_step = self.b.create_block();
            let skip_some = self.b.create_block();
            let skip_none = self.b.create_block();
            let yield_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_head, &[]);
            self.b.switch_to_block(loop_head);
            let n = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sk.n_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let done_skip = self.b.icmp(IntCC::Eq, n, zero);
            self.b.brif(done_skip, yield_bb, &[], skip_step, &[]);
            self.b.switch_to_block(skip_step);
            let one = self.b.iconst(Type::I64, 1);
            let next_n = self.b.binary(BinaryOp::Isub, n, one);
            self.b.store(MemFlags::aligned(8), next_n, iter_addr, sk.n_off as i32);
            let skipped = self
                .emit_iter_next(inner_addr, sk.inner_ty, ret_ty, expr)?
                .expect("skip inner verified");
            let sk_place = self.spill(skipped, ret_ty)?;
            let is_some = self
                .variant_test(sk_place, ret_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(is_some, skip_some, &[], skip_none, &[]);
            self.b.switch_to_block(skip_some);
            if self.needs_drop(item_ty)? {
                let item_p = self.project_field_any(sk_place, ret_ty, some_v, 0, expr)?;
                let item_addr = self.place_addr(item_p, item_ty, expr)?;
                self.drop_glue(item_addr, item_ty, None)?;
            }
            if !self.dead() {
                self.b.jump(loop_head, &[]);
            }
            self.b.switch_to_block(skip_none);
            self.b.store(MemFlags::aligned(8), zero, iter_addr, sk.n_off as i32);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(yield_bb);
            let yval = self
                .emit_iter_next(inner_addr, sk.inner_ty, ret_ty, expr)?
                .expect("skip yield verified");
            if let Some(d) = dest {
                self.store(d, yval, ret_ty)?;
            }
            if !self.dead() {
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(ch) = self.chain_iter_offsets(iter_ty)?
            && self.iter_item_ty(ch.a_ty)?.is_some()
            && self.iter_item_ty(ch.b_ty)?.is_some()
        {
            let a_addr = self.ptr_add(iter_addr, ch.a_off);
            let b_addr = self.ptr_add(iter_addr, ch.b_off);
            let a_place = Place::Mem(a_addr, None);
            let b_place = Place::Mem(b_addr, None);
            if let (Some(a_has), Some(b_has)) = (
                self.variant_test(a_place, ch.a_opt_ty, some_v)?,
                self.variant_test(b_place, ch.b_opt_ty, some_v)?,
            ) {
                let dest = self.dest(ret_ty)?;
                let try_a = self.b.create_block();
                let a_none = self.b.create_block();
                let try_b = self.b.create_block();
                let run_b = self.b.create_block();
                let b_none = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(a_has, try_a, &[], try_b, &[]);
                self.b.switch_to_block(try_a);
                let a_inner_p = self.project_field_any(a_place, ch.a_opt_ty, some_v, 0, expr)?;
                let a_inner_addr = self.place_addr(a_inner_p, ch.a_ty, expr)?;
                let a_res = self.emit_iter_next(a_inner_addr, ch.a_ty, ret_ty, expr)?.expect("chain a verified");
                let a_res_place = self.spill(a_res, ret_ty)?;
                let a_is_some = self
                    .variant_test(a_res_place, ret_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let a_yield = self.b.create_block();
                self.b.brif(a_is_some, a_yield, &[], a_none, &[]);
                self.b.switch_to_block(a_yield);
                let a_out = self.read(a_res_place, ret_ty)?;
                if let Some(d) = dest {
                    self.store(d, a_out, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(a_none);
                if self.needs_drop(ch.a_ty)? {
                    self.drop_glue(a_addr, ch.a_opt_ty, None)?;
                }
                let empty_a = self.construct(ch.a_opt_ty, none_v, &[])?;
                self.store(a_place, empty_a, ch.a_opt_ty)?;
                self.b.jump(try_b, &[]);
                self.b.switch_to_block(try_b);
                self.b.brif(b_has, run_b, &[], b_none, &[]);
                self.b.switch_to_block(run_b);
                let b_inner_p = self.project_field_any(b_place, ch.b_opt_ty, some_v, 0, expr)?;
                let b_inner_addr = self.place_addr(b_inner_p, ch.b_ty, expr)?;
                let b_res = self.emit_iter_next(b_inner_addr, ch.b_ty, ret_ty, expr)?.expect("chain b verified");
                if let Some(d) = dest {
                    self.store(d, b_res, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(b_none);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if let Some(fl) = self.flatten_iter_offsets(iter_ty)?
            && let Some(outer_item_ty) = self.iter_item_ty(fl.outer_ty)?
            && self.can_into_iter(outer_item_ty, fl.inner_ty)?
            && self.iter_item_ty(fl.inner_ty)?.is_some()
        {
            let outer_opt_ty = self.world.tys.adt(opt_def, &[outer_item_ty]);
            let fuse_addr = self.ptr_add(iter_addr, fl.iter_off);
            let front_addr = self.ptr_add(iter_addr, fl.front_off);
            let back_addr = self.ptr_add(iter_addr, fl.back_off);
            let fuse_place = Place::Mem(fuse_addr, None);
            let front_place = Place::Mem(front_addr, None);
            let back_place = Place::Mem(back_addr, None);
            let dest = self.dest(ret_ty)?;
            let loop_bb = self.b.create_block();
            let front_step = self.b.create_block();
            let front_yield = self.b.create_block();
            let front_empty = self.b.create_block();
            let pull_outer = self.b.create_block();
            let outer_step = self.b.create_block();
            let outer_some = self.b.create_block();
            let outer_none = self.b.create_block();
            let try_back = self.b.create_block();
            let back_step = self.b.create_block();
            let back_yield = self.b.create_block();
            let back_empty = self.b.create_block();
            let ret_none = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_bb, &[]);

            self.b.switch_to_block(loop_bb);
            let has_front = self
                .variant_test(front_place, fl.inner_opt_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(has_front, front_step, &[], pull_outer, &[]);

            self.b.switch_to_block(front_step);
            let fu_p = self.project_field_any(front_place, fl.inner_opt_ty, some_v, 0, expr)?;
            let fu_addr = self.place_addr(fu_p, fl.inner_ty, expr)?;
            let fres = self
                .emit_iter_next(fu_addr, fl.inner_ty, ret_ty, expr)?
                .expect("flatten front verified");
            let fres_place = self.spill(fres, ret_ty)?;
            let f_is_some = self
                .variant_test(fres_place, ret_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(f_is_some, front_yield, &[], front_empty, &[]);

            self.b.switch_to_block(front_yield);
            let fout = self.read(fres_place, ret_ty)?;
            if let Some(d) = dest {
                self.store(d, fout, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(front_empty);
            if self.needs_drop(fl.inner_ty)? {
                self.drop_glue(front_addr, fl.inner_opt_ty, None)?;
            }
            let empty_u = self.construct(fl.inner_opt_ty, none_v, &[])?;
            self.store(front_place, empty_u, fl.inner_opt_ty)?;
            self.b.jump(pull_outer, &[]);

            self.b.switch_to_block(pull_outer);
            let has_outer = self
                .variant_test(fuse_place, fl.fuse_opt_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(has_outer, outer_step, &[], try_back, &[]);

            self.b.switch_to_block(outer_step);
            let oi_p = self.project_field_any(fuse_place, fl.fuse_opt_ty, some_v, 0, expr)?;
            let oi_addr = self.place_addr(oi_p, fl.outer_ty, expr)?;
            let ores = self
                .emit_iter_next(oi_addr, fl.outer_ty, outer_opt_ty, expr)?
                .expect("flatten outer verified");
            let ores_place = self.spill(ores, outer_opt_ty)?;
            let o_is_some = self
                .variant_test(ores_place, outer_opt_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(o_is_some, outer_some, &[], outer_none, &[]);

            self.b.switch_to_block(outer_some);
            let oitem_p = self.project_field_any(ores_place, outer_opt_ty, some_v, 0, expr)?;
            let oitem_v = self.read(oitem_p, outer_item_ty)?;
            let new_inner = self
                .try_lower_into_iter_val(oitem_v, outer_item_ty, fl.inner_ty)?
                .expect("flatten into_iter verified");
            let wrapped = self.construct(fl.inner_opt_ty, some_v, &[new_inner])?;
            self.store(front_place, wrapped, fl.inner_opt_ty)?;
            self.b.jump(loop_bb, &[]);

            self.b.switch_to_block(outer_none);
            if self.needs_drop(fl.outer_ty)? {
                self.drop_glue(fuse_addr, fl.fuse_opt_ty, None)?;
            }
            let empty_o = self.construct(fl.fuse_opt_ty, none_v, &[])?;
            self.store(fuse_place, empty_o, fl.fuse_opt_ty)?;
            self.b.jump(try_back, &[]);

            self.b.switch_to_block(try_back);
            let has_back = self
                .variant_test(back_place, fl.inner_opt_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(has_back, back_step, &[], ret_none, &[]);

            self.b.switch_to_block(back_step);
            let bu_p = self.project_field_any(back_place, fl.inner_opt_ty, some_v, 0, expr)?;
            let bu_addr = self.place_addr(bu_p, fl.inner_ty, expr)?;
            let bres = self
                .emit_iter_next(bu_addr, fl.inner_ty, ret_ty, expr)?
                .expect("flatten back verified");
            let bres_place = self.spill(bres, ret_ty)?;
            let b_is_some = self
                .variant_test(bres_place, ret_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(b_is_some, back_yield, &[], back_empty, &[]);

            self.b.switch_to_block(back_yield);
            let bout = self.read(bres_place, ret_ty)?;
            if let Some(d) = dest {
                self.store(d, bout, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(back_empty);
            if self.needs_drop(fl.inner_ty)? {
                self.drop_glue(back_addr, fl.inner_opt_ty, None)?;
            }
            let empty_b = self.construct(fl.inner_opt_ty, none_v, &[])?;
            self.store(back_place, empty_b, fl.inner_opt_ty)?;
            self.b.jump(ret_none, &[]);

            self.b.switch_to_block(ret_none);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if self.world.tys.kind(iter_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(iter_ty))
            && let Some(&box_inner) = self.world.tys.args_of(iter_ty).first()
            && self.world.tys.kind(box_inner) == K::Dyn
            && let Some(iter_trait) = self.world.lang_def("iterator")
            && let Some(next_def) = self.world.trait_method(iter_trait, "next")
        {
            let methods = self.world.trait_vtable_methods(iter_trait);
            if let Some(slot) = methods.iter().position(|&m| m == next_def) {
                let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0);
                let vtable_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 8);
                let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, ((3 + slot) * 8) as i32);
                let ref_self = self.world.tys.reference(Tys::UNIT, true);
                let fn_ty = self.world.tys.fn_ptr(&[ref_self, ret_ty], 0);
                let out = self.call_fn_ptr_values(V::Scalar(fn_ptr), fn_ty, &[(V::Scalar(data_ptr), ref_self)], ret_ty, expr)?;
                return Ok(Some(out));
            }
        }
        if let Some(ff) = self.iter_from_fn_offsets(iter_ty)? {
            let fn_addr = self.ptr_add(iter_addr, ff.fn_off);
            match self.world.tys.kind(ff.fn_ty) {
                K::Closure => {
                    let id = self.world.tys.a(ff.fn_ty) as usize;
                    if self.world.closures[id].params.is_empty() {
                        let out = self.call_closure_place(Place::Mem(fn_addr, None), ff.fn_ty, &[], expr)?;
                        return Ok(Some(out));
                    }
                }
                K::FnPtr if self.world.tys.args_of(ff.fn_ty).len() == 1 => {
                    let fv = self.read(Place::Mem(fn_addr, None), ff.fn_ty)?;
                    let out = self.call_fn_ptr_values(fv, ff.fn_ty, &[], ret_ty, expr)?;
                    return Ok(Some(out));
                }
                _ => {}
            }
        }

        if let Some(v) = self.emit_iter_next_extra(iter_addr, iter_ty, ret_ty, some_v, none_v, expr)? {
            return Ok(Some(v));
        }
        if self.world.tys.kind(iter_ty) == K::Adt
            && let Some(iter_trait) = self.world.lang_def("iterator")
            && let Some(next_def) = self.world.trait_method(iter_trait, "next")
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(next_def, &[iter_ty])
        {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                let abi = self.abi_for(impl_fn, rargs, expr)?;
                let ref_self = self.world.tys.reference(iter_ty, true);
                let out = self.call_args(&abi, &[(V::Scalar(iter_addr), ref_self)], ret_ty)?;
                return Ok(Some(out));
            }
        }
        Ok(None)
    }

    pub(super) fn emit_iter_next_back(&mut self, iter_addr: Value, iter_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let some_v = self
            .adt_variant_by_name(opt_def, "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let none_v = self
            .adt_variant_by_name(opt_def, "None")
            .ok_or(Error::Unsupported("Option::None", expr))?;

        if let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ptr_off as i32);
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, end_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            if elem_lay.size == 0 {
                let rem = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
                let zero = self.b.iconst(Type::I64, 0);
                let empty = self.b.icmp(IntCC::Eq, rem, zero);
                self.b.brif(empty, none_bb, &[], some_bb, &[]);
                self.b.switch_to_block(some_bb);
                let one = self.b.iconst(Type::I64, 1);
                let next_rem = self.b.binary(BinaryOp::Isub, rem, one);
                let next_end = self.b.cast(CastOp::Bitcast, Type::Ptr, next_rem);
                self.b.store(MemFlags::aligned(8), next_end, iter_addr, end_off as i32);
                let sval = self.construct(ret_ty, some_v, &[V::Scalar(ptr)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            } else {
                let empty = self.b.icmp(IntCC::Eq, ptr, end_or_len);
                self.b.brif(empty, none_bb, &[], some_bb, &[]);
                self.b.switch_to_block(some_bb);
                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                let prev_end = self.b.binary(BinaryOp::Isub, end_or_len, step);
                self.b.store(MemFlags::aligned(8), prev_end, iter_addr, end_off as i32);
                let sval = self.construct(ret_ty, some_v, &[V::Scalar(prev_end)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some((s_off, e_off, elem_ty)) = self.range_int_offsets(iter_ty)? {
            let s_addr = self.ptr_add(iter_addr, s_off);
            let e_addr = self.ptr_add(iter_addr, e_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let cc = if self.world.tys.kind(elem_ty).is_signed() {
                IntCC::Slt
            } else {
                IntCC::Ult
            };
            let has = self.b.icmp(cc, s, e);
            let st = self.int_ir_type(elem_ty);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let one = self.b.iconst(st, 1);
            let new_e = self.b.binary(BinaryOp::Isub, e, one);
            self.store(Place::Mem(e_addr, None), V::Scalar(new_e), elem_ty)?;
            let sval = self.construct(ret_ty, some_v, &[V::Scalar(new_e)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(arr) = self.array_into_iter_offsets(iter_ty)? {
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, arr.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, arr.end_off as i32);
            let has = self.b.icmp(IntCC::Ult, start, end);
            let elem_lay = self.lay(arr.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let one = self.b.iconst(Type::I64, 1);
            let new_end = self.b.binary(BinaryOp::Isub, end, one);
            self.b.store(MemFlags::aligned(8), new_end, iter_addr, arr.end_off as i32);
            let data_ptr = self.ptr_add(iter_addr, arr.data_off);
            let elem_addr = if elem_lay.size == 0 {
                data_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, new_end, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, data_ptr, off_p)
            };
            let item = self.read(Place::Mem(elem_addr, None), arr.elem_ty)?;
            let sval = self.construct(ret_ty, some_v, &[item])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(vi) = self.vec_into_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, vi.end_off as i32);
            let elem_lay = self.lay(vi.elem_ty)?;
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(empty, none_bb, &[], some_bb, &[]);
            self.b.switch_to_block(some_bb);
            let item = if elem_lay.size == 0 {
                let one = self.b.iconst(Type::Ptr, 1);
                let new_end = self.b.binary(BinaryOp::Isub, end, one);
                self.b.store(MemFlags::aligned(8), new_end, iter_addr, vi.end_off as i32);
                V::Zst
            } else {
                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                let new_end = self.b.binary(BinaryOp::Isub, end, step);
                self.b.store(MemFlags::aligned(8), new_end, iter_addr, vi.end_off as i32);
                self.read(Place::Mem(new_end, None), vi.elem_ty)?
            };
            let sval = self.construct(ret_ty, some_v, &[item])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some((s_off, e_off, ex_off, elem_ty)) = self.range_inclusive_int_offsets(iter_ty)? {
            let s_addr = self.ptr_add(iter_addr, s_off);
            let e_addr = self.ptr_add(iter_addr, e_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, ex_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            let le_cc = if self.world.tys.kind(elem_ty).is_signed() {
                IntCC::Sle
            } else {
                IntCC::Ule
            };
            let s_le_e = self.b.icmp(le_cc, s, e);
            let has = self.b.binary(BinaryOp::Band, not_ex, s_le_e);
            let st = self.int_ir_type(elem_ty);
            let (min_bits, _) = self.int_min_max_bits(elem_ty);
            let min_v = self.b.iconst(st, min_bits);
            let one = self.b.iconst(st, 1);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let is_min = self.b.icmp(IntCC::Eq, e, min_v);
            let next_e = self.b.binary(BinaryOp::Isub, e, one);
            self.store(Place::Mem(e_addr, None), V::Scalar(next_e), elem_ty)?;
            self.b.store(MemFlags::aligned(1), is_min, iter_addr, ex_off as i32);
            let sval = self.construct(ret_ty, some_v, &[V::Scalar(e)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if let Some(v) = self.emit_iter_next_back_extra(iter_addr, iter_ty, ret_ty, expr)? {
            return Ok(Some(v));
        }

        if self.option_into_iter_offsets(iter_ty)?.is_some() {
            return self.emit_iter_next(iter_addr, iter_ty, ret_ty, expr);
        }

        if let Some((inner_off, count_off, inner_ty)) = self.enumerate_iter_offsets(iter_ty)?
            && self.can_emit_iter_next_back(inner_ty)?
            && self.can_emit_iter_len(inner_ty)?
            && let Some(item_ty) = self.iter_item_ty(inner_ty)?
        {
            let tup_ty = self.world.tys.tuple(&[Tys::USIZE, item_ty]);
            if self.world.tys.args_of(ret_ty) == [tup_ty] {
                let inner_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let inner_addr = self.ptr_add(iter_addr, inner_off);
                if let Some(inner_opt) = self.emit_iter_next_back(inner_addr, inner_ty, inner_opt_ty, expr)? {
                    let inner_place = self.spill(inner_opt, inner_opt_ty)?;
                    if let Some(is_some) = self.variant_test(inner_place, inner_opt_ty, some_v)? {
                        let dest = self.dest(ret_ty)?;
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(some_bb);
                        let rem = self.emit_iter_len(inner_addr, inner_ty)?;
                        let cnt = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, count_off as i32);
                        let idx = self.b.binary(BinaryOp::Iadd, cnt, rem);
                        let item_p = self.project_field_any(inner_place, inner_opt_ty, some_v, 0, expr)?;
                        let item_v = self.read(item_p, item_ty)?;
                        let tup_v = self.construct(tup_ty, 0, &[V::Scalar(idx), item_v])?;
                        let sval = self.construct(ret_ty, some_v, &[tup_v])?;
                        if let Some(dst) = dest {
                            self.store(dst, sval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(none_bb);
                        let nval = self.construct(ret_ty, none_v, &[])?;
                        if let Some(dst) = dest {
                            self.store(dst, nval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(dst) => self.read(dst, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
            }
        }

        if let Some(rv) = self.rev_iter_offsets(iter_ty)?
            && self.iter_item_ty(rv.inner_ty)?.is_some()
        {
            let inner_addr = self.ptr_add(iter_addr, rv.iter_off);
            return self.emit_iter_next(inner_addr, rv.inner_ty, ret_ty, expr);
        }

        if let Some(ch) = self.chain_iter_offsets(iter_ty)?
            && self.can_emit_iter_next_back(ch.a_ty)?
            && self.can_emit_iter_next_back(ch.b_ty)?
        {
            let a_addr = self.ptr_add(iter_addr, ch.a_off);
            let b_addr = self.ptr_add(iter_addr, ch.b_off);
            let a_place = Place::Mem(a_addr, None);
            let b_place = Place::Mem(b_addr, None);
            if let (Some(b_has), Some(a_has)) = (
                self.variant_test(b_place, ch.b_opt_ty, some_v)?,
                self.variant_test(a_place, ch.a_opt_ty, some_v)?,
            ) {
                let dest = self.dest(ret_ty)?;
                let try_b = self.b.create_block();
                let b_none = self.b.create_block();
                let try_a = self.b.create_block();
                let run_a = self.b.create_block();
                let a_none = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(b_has, try_b, &[], try_a, &[]);
                self.b.switch_to_block(try_b);
                let b_inner_p = self.project_field_any(b_place, ch.b_opt_ty, some_v, 0, expr)?;
                let b_inner_addr = self.place_addr(b_inner_p, ch.b_ty, expr)?;
                let b_res = self
                    .emit_iter_next_back(b_inner_addr, ch.b_ty, ret_ty, expr)?
                    .expect("chain b back verified");
                let b_res_place = self.spill(b_res, ret_ty)?;
                let b_is_some = self
                    .variant_test(b_res_place, ret_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let b_yield = self.b.create_block();
                self.b.brif(b_is_some, b_yield, &[], b_none, &[]);
                self.b.switch_to_block(b_yield);
                let b_out = self.read(b_res_place, ret_ty)?;
                if let Some(d) = dest {
                    self.store(d, b_out, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(b_none);
                if self.needs_drop(ch.b_ty)? {
                    self.drop_glue(b_addr, ch.b_opt_ty, None)?;
                }
                let empty_b = self.construct(ch.b_opt_ty, none_v, &[])?;
                self.store(b_place, empty_b, ch.b_opt_ty)?;
                self.b.jump(try_a, &[]);
                self.b.switch_to_block(try_a);
                self.b.brif(a_has, run_a, &[], a_none, &[]);
                self.b.switch_to_block(run_a);
                let a_inner_p = self.project_field_any(a_place, ch.a_opt_ty, some_v, 0, expr)?;
                let a_inner_addr = self.place_addr(a_inner_p, ch.a_ty, expr)?;
                let a_res = self
                    .emit_iter_next_back(a_inner_addr, ch.a_ty, ret_ty, expr)?
                    .expect("chain a back verified");
                if let Some(d) = dest {
                    self.store(d, a_res, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(a_none);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        Ok(None)
    }

    pub(super) fn try_lower_into_iter_val(&mut self, val: V, src_ty: Ty, dst_ty: Ty) -> R<Option<V>> {
        if src_ty == dst_ty {
            return Ok(Some(val));
        }
        if self.world.tys.kind(src_ty).is_ref() && self.slice_iter_offsets(dst_ty)?.is_some() {
            let inner = self.world.tys.inner(src_ty);
            if self.world.tys.kind(inner) == K::Slice {
                let (ptr, len) = self.pair(val, src_ty)?;
                return self.construct_slice_iter(ptr, len, dst_ty);
            }
            if self.world.tys.kind(inner) == K::Array {
                let ptr = self.scalar(val, src_ty)?;
                let len = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                return self.construct_slice_iter(ptr, len, dst_ty);
            }
            if let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(val, src_ty)?;
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return self.construct_slice_iter(ptr, len, dst_ty);
            }
        }
        if self.world.tys.kind(src_ty) == K::Array
            && let Some(arr) = self.array_into_iter_offsets(dst_ty)?
            && self.world.tys.inner(src_ty) == arr.elem_ty
            && self.world.tys.b(src_ty) as u64 == arr.len
        {
            let lay = self.lay(dst_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero = self.b.iconst(Type::I64, 0);
            let len_v = self.b.iconst(Type::I64, arr.len as u128);
            self.b.store(MemFlags::aligned(8), zero, slot, arr.start_off as i32);
            self.b.store(MemFlags::aligned(8), len_v, slot, arr.end_off as i32);
            let data_ptr = self.ptr_add(slot, arr.data_off);
            self.store(Place::Mem(data_ptr, None), val, src_ty)?;
            return self.canonical_owned(slot, dst_ty).map(Some);
        }
        if let Some((ptr_off, cap_off, len_off, vec_elem)) = self.vec_field_offsets(src_ty)?
            && let Some(vi) = self.vec_into_iter_offsets(dst_ty)?
            && vec_elem == vi.elem_ty
        {
            let vplace = self.spill(val, src_ty)?;
            let vaddr = self.place_addr(vplace, src_ty, NONE)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), vaddr, cap_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), vaddr, len_off as i32);
            let elem_lay = self.lay(vi.elem_ty)?;
            let end = if elem_lay.size == 0 {
                let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                self.b.binary(BinaryOp::Iadd, ptr, lp)
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, len, es);
                let bp = self.b.cast(CastOp::Bitcast, Type::Ptr, bytes);
                self.b.binary(BinaryOp::Iadd, ptr, bp)
            };
            let lay = self.lay(dst_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            self.b.store(MemFlags::aligned(8), ptr, slot, vi.buf_off as i32);
            self.b.store(MemFlags::aligned(8), cap, slot, vi.cap_off as i32);
            self.b.store(MemFlags::aligned(8), ptr, slot, vi.ptr_off as i32);
            self.b.store(MemFlags::aligned(8), end, slot, vi.end_off as i32);
            return self.canonical_owned(slot, dst_ty).map(Some);
        }
        if let Some(il) = self.btree_iter_layout(dst_ty)? {
            if self.world.tys.kind(src_ty).is_ref() {
                let inner = self.world.tys.inner(src_ty);
                if let Some(bt) = self.btree_map_layout(inner)?
                    && bt.k_ty == il.bt.k_ty
                    && bt.v_ty == il.bt.v_ty
                {
                    let map_ptr = self.scalar(val, src_ty)?;
                    return self.emit_btree_iter_init(map_ptr, &bt, dst_ty, NONE);
                }
                if let Some((map_off, _, bt)) = self.btree_set_layout(inner)?
                    && bt.k_ty == il.bt.k_ty
                {
                    let base = self.scalar(val, src_ty)?;
                    let map_ptr = self.ptr_add(base, map_off);
                    return self.emit_btree_iter_init(map_ptr, &bt, dst_ty, NONE);
                }
            } else {
                if let Some(bt) = self.btree_map_layout(src_ty)?
                    && bt.k_ty == il.bt.k_ty
                    && bt.v_ty == il.bt.v_ty
                {
                    let place = self.spill(val, src_ty)?;
                    let map_ptr = self.place_addr(place, src_ty, NONE)?;
                    return self.emit_btree_iter_init(map_ptr, &bt, dst_ty, NONE);
                }
                if let Some((map_off, _, bt)) = self.btree_set_layout(src_ty)?
                    && bt.k_ty == il.bt.k_ty
                {
                    let place = self.spill(val, src_ty)?;
                    let base = self.place_addr(place, src_ty, NONE)?;
                    let map_ptr = self.ptr_add(base, map_off);
                    return self.emit_btree_iter_init(map_ptr, &bt, dst_ty, NONE);
                }
            }
        }
        if let Some(oi) = self.option_into_iter_offsets(dst_ty)? {
            if src_ty == oi.opt_ty {
                let lay = self.lay(dst_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let opt_ptr = self.ptr_add(slot, oi.opt_off);
                self.store(Place::Mem(opt_ptr, None), val, oi.opt_ty)?;
                return self.canonical_owned(slot, dst_ty).map(Some);
            }
            if self.world.tys.kind(src_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(src_ty))
                && self.world.tys.args_of(src_ty).len() == 2
                && self.world.tys.arg(src_ty, 0) == oi.elem_ty
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(src_ty), "Ok")
                && let Some(err_v) = self.adt_variant_by_name(self.world.tys.a(src_ty), "Err")
            {
                let err_ty = self.world.tys.arg(src_ty, 1);
                let src_place = self.spill(val, src_ty)?;
                if let Some(is_ok) = self.variant_test(src_place, src_ty, ok_v)? {
                    let lay = self.lay(dst_ty)?;
                    let slot = self.slot(lay.size.max(1), lay.align)?;
                    let opt_ptr = self.ptr_add(slot, oi.opt_off);
                    let opt_place = Place::Mem(opt_ptr, None);
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let ok_p = self.project_field_any(src_place, src_ty, ok_v, 0, NONE)?;
                    let ok_val = self.read(ok_p, oi.elem_ty)?;
                    let sv = self.construct(oi.opt_ty, some_v, &[ok_val])?;
                    self.store(opt_place, sv, oi.opt_ty)?;
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    if self.needs_drop(err_ty)? {
                        let ep = self.project_field_any(src_place, src_ty, err_v, 0, NONE)?;
                        let ea = self.place_addr(ep, err_ty, NONE)?;
                        self.drop_glue(ea, err_ty, None)?;
                    }
                    if !self.dead() {
                        let nv = self.construct(oi.opt_ty, none_v, &[])?;
                        self.store(opt_place, nv, oi.opt_ty)?;
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(join);
                    return self.canonical_owned(slot, dst_ty).map(Some);
                }
            }
            let sk = self.world.tys.kind(src_ty);
            let ek = self.world.tys.kind(oi.elem_ty);
            if matches!((sk, ek), (K::Ref, K::Ref) | (K::RefMut, K::RefMut)) {
                let s_inner = self.world.tys.inner(src_ty);
                let e_inner = self.world.tys.inner(oi.elem_ty);
                if self.world.tys.kind(s_inner) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(s_inner))
                    && self.world.tys.args_of(s_inner) == [e_inner]
                    && let Some(opt_def) = self.world.prelude_def("Option", true)
                    && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                    && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                {
                    let src_ptr = self.scalar(val, src_ty)?;
                    let src_place = Place::Mem(src_ptr, None);
                    if let Some(is_some) = self.variant_test(src_place, s_inner, some_v)? {
                        let lay = self.lay(dst_ty)?;
                        let slot = self.slot(lay.size.max(1), lay.align)?;
                        let opt_ptr = self.ptr_add(slot, oi.opt_off);
                        let opt_place = Place::Mem(opt_ptr, None);
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(some_bb);
                        let elem_p = self.project_field_any(src_place, s_inner, some_v, 0, NONE)?;
                        let elem_addr = self.place_addr(elem_p, e_inner, NONE)?;
                        let sv = self.construct(oi.opt_ty, some_v, &[V::Scalar(elem_addr)])?;
                        self.store(opt_place, sv, oi.opt_ty)?;
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(none_bb);
                        let nv = self.construct(oi.opt_ty, none_v, &[])?;
                        self.store(opt_place, nv, oi.opt_ty)?;
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return self.canonical_owned(slot, dst_ty).map(Some);
                    }
                }
            }
        }
        if let Some(method) = self.world.lang_def("into_iter").or_else(|| {
            self.world
                .prelude_def("IntoIterator", true)
                .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
                .and_then(|t| self.world.trait_method(t, "into_iter"))
        }) && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(method, &[src_ty])
        {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                let abi = self.abi_for(impl_fn, rargs, NONE)?;
                let res = self.call_args(&abi, &[(val, src_ty)], dst_ty)?;
                return Ok(Some(res));
            }
        }
        Ok(None)
    }

    pub(super) fn ref_cell_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::cell::RefCell" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        if !self.world.load_adt(adt) {
            return Ok(None);
        }
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        if fields.len() != 2 {
            return Ok(None);
        }
        let Some(bi) = fields.iter().position(|f| self.world.syms.str(f.name) == "borrow") else {
            return Ok(None);
        };
        let Some(vi) = fields.iter().position(|f| self.world.syms.str(f.name) == "value") else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[bi], lay.offsets[vi], elem_ty)))
    }

    pub(super) fn ref_guard_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty, bool)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let is_mut = if p == "core::cell::Ref" {
            false
        } else if p == "core::cell::RefMut" {
            true
        } else {
            return Ok(None);
        };
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.last() else {
            return Ok(None);
        };
        if !self.world.load_adt(adt) {
            return Ok(None);
        }
        let (lay, _) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(vi) = fields.iter().position(|f| self.world.syms.str(f.name) == "value") else {
            return Ok(None);
        };
        let Some(bi) = fields.iter().position(|f| self.world.syms.str(f.name) == "borrow") else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[vi], lay.offsets[bi], elem_ty, is_mut)))
    }

    pub(super) fn alloc_vec_from_slice(&mut self, src_ptr: Value, src_len: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)? else {
            return Ok(None);
        };
        let elem_lay = self.lay(elem_ty)?;
        let alloc_fn = if elem_lay.size > 0 {
            match self.alloc_import("__rust_alloc") {
                Some(f) => Some(f),
                None => return Ok(None),
            }
        } else {
            None
        };
        let is_copy = self.is_bitwise_copy(elem_ty);
        let clone_method = if !is_copy {
            let Some(clone_trait) = self.world.lang_def("clone") else {
                return Ok(None);
            };
            self.world.trait_method(clone_trait, "clone")
        } else {
            None
        };
        if !is_copy && clone_method.is_none() {
            return Ok(None);
        }
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size, lay.align)?;
        let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
        if elem_lay.size == 0 {
            self.b.store(MemFlags::aligned(8), src_len, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        let alloc_fn = alloc_fn.expect("alloc_fn");
        let non_empty = self.b.icmp(IntCC::Ne, src_len, zero);
        let copy_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(non_empty, copy_bb, &[], done_bb, &[]);
        self.b.switch_to_block(copy_bb);
        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
        let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
        let dst_ptr = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
        if is_copy {
            self.b.memcpy(dst_ptr, src_ptr, bytes);
        } else {
            let clone_def = clone_method.expect("clone_def");
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero);
            let head = self.b.create_block();
            let body = self.b.create_block();
            let after = self.b.create_block();
            self.b.jump(head, &[]);
            self.b.switch_to_block(head);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, src_len);
            self.b.brif(more, body, &[], after, &[]);
            self.b.switch_to_block(body);
            let off = self.b.binary(BinaryOp::Imul, idx, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let s_el = self.b.binary(BinaryOp::Iadd, src_ptr, off_p);
            let d_el = self.b.binary(BinaryOp::Iadd, dst_ptr, off_p);
            let cloned = self.lower_clone_value(s_el, elem_ty, clone_def, expr)?;
            if !self.dead() {
                self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next);
                self.b.jump(head, &[]);
            }
            self.b.switch_to_block(after);
        }
        self.b.store(MemFlags::aligned(8), dst_ptr, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), src_len, slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), src_len, slot, len_off as i32);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    pub(super) fn try_lower_clone_std(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<Option<V>> {
        if self.is_bitwise_copy(ty)
            || (self.world.tys.kind(ty) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(ty)).as_str(),
                    "core::time::Duration"
                        | "std::time::Instant"
                        | "std::time::SystemTime"
                        | "core::net::socket_addr::SocketAddr"
                        | "std::hash::random::RandomState"
                        | "std::collections::hash::map::RandomState"
                ))
        {
            return self.read(Place::Mem(ptr, None), ty).map(Some);
        }
        if let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ty)? {
            let elem_lay = self.lay(elem_ty)?;
            let is_copy = self.is_bitwise_copy(elem_ty);
            let clone_m = if !is_copy {
                self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
            } else {
                None
            };
            let alloc_opt = if elem_lay.size > 0 {
                self.alloc_import("__rust_alloc")
            } else {
                None
            };
            if (is_copy || clone_m.is_some()) && (elem_lay.size == 0 || alloc_opt.is_some()) {
                let lay = self.lay(ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                let src_head = self.b.load(Type::I64, MemFlags::aligned(8), ptr, head_off as i32);
                let src_len = self.b.load(Type::I64, MemFlags::aligned(8), ptr, len_off as i32);
                let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, ptr_off as i32);
                let src_cap = self.b.load(Type::I64, MemFlags::aligned(8), ptr, cap_off as i32);
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                self.b.store(MemFlags::aligned(8), zero64, slot, head_off as i32);
                self.b.store(MemFlags::aligned(8), src_len, slot, len_off as i32);
                self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), zero64, slot, cap_off as i32);
                if elem_lay.size > 0 {
                    let alloc_fn = alloc_opt.expect("checked");
                    let has_len = self.b.icmp(IntCC::Ne, src_len, zero64);
                    let alloc_bb = self.b.create_block();
                    let loop_hdr = self.b.create_block();
                    let loop_body = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(has_len, alloc_bb, &[], done_bb, &[]);

                    self.b.switch_to_block(alloc_bb);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                    let bytes = self.b.binary(BinaryOp::Imul, src_cap, es);
                    let new_buf = self.b.call(alloc_fn, &[bytes, al], &[Type::Ptr])[0];
                    self.b.store(MemFlags::aligned(8), new_buf, slot, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), src_cap, slot, cap_off as i32);
                    let idx_var = self.b.declare_var(Type::I64);
                    self.b.def_var(idx_var, zero64);
                    self.b.jump(loop_hdr, &[]);

                    self.b.switch_to_block(loop_hdr);
                    let idx = self.b.use_var(idx_var);
                    let more = self.b.icmp(IntCC::Ult, idx, src_len);
                    self.b.brif(more, loop_body, &[], done_bb, &[]);

                    self.b.switch_to_block(loop_body);
                    let mask = self.b.binary(BinaryOp::Isub, src_cap, one64);
                    let sum = self.b.binary(BinaryOp::Iadd, src_head, idx);
                    let phys = self.b.binary(BinaryOp::Band, sum, mask);
                    let soff = self.b.binary(BinaryOp::Imul, phys, es);
                    let soff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, soff);
                    let s_el = self.b.binary(BinaryOp::Iadd, src_ptr, soff_p);
                    let doff = self.b.binary(BinaryOp::Imul, idx, es);
                    let doff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, doff);
                    let d_el = self.b.binary(BinaryOp::Iadd, new_buf, doff_p);
                    if is_copy {
                        self.b.memcpy(d_el, s_el, es);
                    } else {
                        let cv = self.lower_clone_value(s_el, elem_ty, clone_m.expect("checked"), expr)?;
                        if !self.dead() {
                            self.store(Place::Mem(d_el, None), cv, elem_ty)?;
                        }
                    }
                    if !self.dead() {
                        let next = self.b.binary(BinaryOp::Iadd, idx, one64);
                        self.b.def_var(idx_var, next);
                        self.b.jump(loop_hdr, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                }
                return self.canonical_owned(slot, ty).map(Some);
            }
        }
        if let Some(v) = self.try_lower_rc_arc_clone(ptr, ty)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_btree_clone(ptr, ty, clone_def, expr)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_hashmap_clone(ptr, ty, clone_def, expr)? {
            return Ok(Some(v));
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(ty))
            && let Some(&box_inner) = self.world.tys.args_of(ty).first()
            && (box_inner == Tys::STR
                || (self.world.tys.kind(box_inner) == K::Slice && self.is_bitwise_copy(self.world.tys.inner(box_inner))))
            && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
        {
            let elem_ty = if box_inner == Tys::STR {
                Tys::U8
            } else {
                self.world.tys.inner(box_inner)
            };
            let elem_lay = self.lay(elem_ty)?;
            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, 0);
            let src_len = self.b.load(Type::I64, MemFlags::aligned(8), ptr, 8);
            let zero = self.b.iconst(Type::I64, 0);
            let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let p_var = self.b.declare_var(Type::Ptr);
            self.b.def_var(p_var, dangling);
            if elem_lay.size > 0 {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
                let is_empty = self.b.icmp(IntCC::Eq, bytes, zero);
                let alloc_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_empty, done_bb, &[], alloc_bb, &[]);
                self.b.switch_to_block(alloc_bb);
                let buf = self.b.call(alloc_fn, &[bytes, align_v], &[Type::Ptr])[0];
                self.b.memcpy(buf, src_ptr, bytes);
                self.b.def_var(p_var, buf);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(Some(V::Pair(self.b.use_var(p_var), src_len)));
        }
        if let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(ty)? {
            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, ptr_off as i32);
            let src_len = self.b.load(Type::I64, MemFlags::aligned(8), ptr, len_off as i32);
            return self.alloc_vec_from_slice(src_ptr, src_len, ty, expr);
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "std::ffi::os_str::OsString"
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(vec_ty)?
        {
            let vptr = self.ptr_add(ptr, in1_off + in2_off);
            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let src_len = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            if let Some(cloned_vec) = self.alloc_vec_from_slice(src_ptr, src_len, vec_ty, expr)? {
                let lay = self.lay(ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let dst = self.ptr_add(slot, in1_off + in2_off);
                self.store(Place::Mem(dst, None), cloned_vec, vec_ty)?;
                return self.canonical_owned(slot, ty).map(Some);
            }
        }
        if let Some(vi) = self.vec_into_iter_offsets(ty)?
            && let Some(vec_def) = self.world.prelude_def("Vec", true)
            && let Some(glob_def) = self.world.path_def("alloc::alloc::Global")
        {
            let elem_lay = self.lay(vi.elem_ty)?;
            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, vi.ptr_off as i32);
            let src_end = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, vi.end_off as i32);
            let src_len = if elem_lay.size == 0 {
                let pi = self.b.cast(CastOp::Bitcast, Type::I64, src_ptr);
                let ei = self.b.cast(CastOp::Bitcast, Type::I64, src_end);
                self.b.binary(BinaryOp::Isub, ei, pi)
            } else {
                let pi = self.b.cast(CastOp::Bitcast, Type::I64, src_ptr);
                let ei = self.b.cast(CastOp::Bitcast, Type::I64, src_end);
                let diff = self.b.binary(BinaryOp::Isub, ei, pi);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            let glob_ty = self.world.tys.adt(glob_def, &[]);
            let vec_ty = self.world.tys.adt(vec_def, &[vi.elem_ty, glob_ty]);
            if let Some(cloned_vec) = self.alloc_vec_from_slice(src_ptr, src_len, vec_ty, expr)?
                && let Some(out) = self.try_lower_into_iter_val(cloned_vec, vec_ty, ty)?
            {
                return Ok(Some(out));
            }
        }
        if let Some(f) = self.filter_iter_offsets(ty)? {
            let lay = self.lay(ty)?;
            let out = self.slot(lay.size.max(1), lay.align)?;
            let src_it = self.ptr_add(ptr, f.iter_off);
            let dst_it = self.ptr_add(out, f.iter_off);
            let cloned_it = self.lower_clone_value(src_it, f.iter_ty, clone_def, expr)?;
            if !self.dead() {
                self.store(Place::Mem(dst_it, None), cloned_it, f.iter_ty)?;
                let src_p = self.ptr_add(ptr, f.pred_off);
                let dst_p = self.ptr_add(out, f.pred_off);
                let cloned_p = self.lower_clone_value(src_p, f.pred_ty, clone_def, expr)?;
                if !self.dead() {
                    self.store(Place::Mem(dst_p, None), cloned_p, f.pred_ty)?;
                }
            }
            return self.canonical_owned(out, ty).map(Some);
        }
        if self.slice_iter_offsets(ty)?.is_some() {
            return self.read(Place::Mem(ptr, None), ty).map(Some);
        }
        if self.world.tys.kind(ty) == K::Adt {
            let def = self.world.tys.a(ty);
            let p = self.world.path_small(def);
            if matches!(
                p.as_str(),
                "core::hash::BuildHasherDefault" | "core::marker::PhantomData" | "alloc::alloc::Global"
            ) {
                return Ok(Some(V::Zst));
            }
            if matches!(
                p.as_str(),
                "core::ops::range::Range"
                    | "core::ops::range::RangeFrom"
                    | "core::ops::range::RangeTo"
                    | "core::ops::range::RangeInclusive"
                    | "core::ops::range::RangeToInclusive"
            ) && self.world.tys.args_of(ty).iter().all(|&a| self.is_bitwise_copy(a))
            {
                return self.read(Place::Mem(ptr, None), ty).map(Some);
            }
            if self.world.prelude_def("Option", true) == Some(def) && self.world.tys.args_of(ty).len() == 1 {
                let inner_ty = self.world.tys.arg(ty, 0);
                let some_v = self
                    .adt_variant_by_name(def, "Some")
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let none_v = self
                    .adt_variant_by_name(def, "None")
                    .ok_or(Error::Unsupported("Option::None", expr))?;
                let dest = self.dest(ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                let place = Place::Mem(ptr, None);
                if let Some(cond) = self.variant_test(place, ty, some_v)? {
                    self.b.brif(cond, some_bb, &[], none_bb, &[]);
                } else {
                    self.b.jump(some_bb, &[]);
                }
                self.b.switch_to_block(some_bb);
                let fp = self.project_field_any(place, ty, some_v, 0, expr)?;
                let faddr = self.place_addr(fp, inner_ty, expr)?;
                let cloned = self.lower_clone_value(faddr, inner_ty, clone_def, expr)?;
                if !self.dead() {
                    let sval = self.construct(ty, some_v, &[cloned])?;
                    if let Some(d) = dest {
                        self.store(d, sval, ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(none_bb);
                let nval = self.construct(ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
            if self.world.prelude_def("Result", true) == Some(def) && self.world.tys.args_of(ty).len() == 2 {
                let ok_ty = self.world.tys.arg(ty, 0);
                let err_ty = self.world.tys.arg(ty, 1);
                let ok_v = self.adt_variant_by_name(def, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                let err_v = self
                    .adt_variant_by_name(def, "Err")
                    .ok_or(Error::Unsupported("Result::Err", expr))?;
                let dest = self.dest(ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                let place = Place::Mem(ptr, None);
                if let Some(cond) = self.variant_test(place, ty, ok_v)? {
                    self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                } else {
                    self.b.jump(ok_bb, &[]);
                }
                self.b.switch_to_block(ok_bb);
                let ok_p = self.project_field_any(place, ty, ok_v, 0, expr)?;
                let ok_addr = self.place_addr(ok_p, ok_ty, expr)?;
                let ok_c = self.lower_clone_value(ok_addr, ok_ty, clone_def, expr)?;
                if !self.dead() {
                    let oval = self.construct(ty, ok_v, &[ok_c])?;
                    if let Some(d) = dest {
                        self.store(d, oval, ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(err_bb);
                let err_p = self.project_field_any(place, ty, err_v, 0, expr)?;
                let err_addr = self.place_addr(err_p, err_ty, expr)?;
                let err_c = self.lower_clone_value(err_addr, err_ty, clone_def, expr)?;
                if !self.dead() {
                    let eval = self.construct(ty, err_v, &[err_c])?;
                    if let Some(d) = dest {
                        self.store(d, eval, ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
            if self.world.prelude_def("Box", true) == Some(def) && !self.world.tys.args_of(ty).is_empty() {
                let lay = self.lay(ty)?;
                if matches!(lay.repr, Repr::Scalar(_)) {
                    let elem_ty = self.world.tys.arg(ty, 0);
                    let elem_lay = self.lay(elem_ty)?;
                    let alloc_fn = if elem_lay.size > 0 {
                        match self.alloc_import("__rust_alloc") {
                            Some(f) => Some(f),
                            None => return Ok(None),
                        }
                    } else {
                        None
                    };
                    let src = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, 0);
                    let cloned = self.lower_clone_value(src, elem_ty, clone_def, expr)?;
                    if self.dead() {
                        return Ok(Some(V::Zst));
                    }
                    let dst = if let Some(alloc_fn) = alloc_fn {
                        let bytes = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                        let p = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                        self.store(Place::Mem(p, None), cloned, elem_ty)?;
                        p
                    } else {
                        self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128)
                    };
                    return Ok(Some(V::Scalar(dst)));
                }
            }
        }
        Ok(None)
    }

    pub(super) fn try_lower_default_std(&mut self, ty: Ty, default_def: u32, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ty).is_ref() {
            let inner = self.world.tys.inner(ty);
            if inner == Tys::STR {
                let dangling = self.b.iconst(Type::Ptr, 1);
                let zero = self.b.iconst(Type::I64, 0);
                return Ok(Some(V::Pair(dangling, zero)));
            }
            if self.world.tys.kind(inner) == K::Slice {
                let elem_ty = self.world.tys.inner(inner);
                let elem_lay = self.lay(elem_ty)?;
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                let zero = self.b.iconst(Type::I64, 0);
                return Ok(Some(V::Pair(dangling, zero)));
            }
        }
        if let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ty)? {
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            return self.canonical_owned(slot, ty).map(Some);
        }
        if self.world.tys.kind(ty) == K::Adt {
            let def = self.world.tys.a(ty);
            if self.world.prelude_def("Option", true) == Some(def)
                && let Some(none_v) = self.adt_variant_by_name(def, "None")
            {
                return self.construct(ty, none_v, &[]).map(Some);
            }
            let dpath = self.world.path(def);
            if dpath == "core::hash::BuildHasherDefault" {
                return Ok(Some(V::Zst));
            }
            if matches!(
                dpath.as_str(),
                "std::hash::random::RandomState" | "std::collections::hash::map::RandomState"
            ) && let Some((k0_off, _)) = self.field_offset_by_name(ty, "k0")?
                && let Some((k1_off, _)) = self.field_offset_by_name(ty, "k1")?
            {
                let lay = self.lay(ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let k0 = self.b.iconst(Type::I64, 0x736f6d6570736575);
                let k1 = self.b.iconst(Type::I64, 0x646f72616e646f6d);
                self.b.store(MemFlags::aligned(8), k0, slot, k0_off as i32);
                self.b.store(MemFlags::aligned(8), k1, slot, k1_off as i32);
                return self.canonical_owned(slot, ty).map(Some);
            }
            if matches!(
                dpath.as_str(),
                "std::collections::hash::map::HashMap" | "std::collections::hash::set::HashSet"
            ) && let Some(v) = self.try_lower_hashmap_default(ty, expr)?
            {
                return Ok(Some(v));
            }
            if let Some(v) = self.try_lower_btree_default(ty, expr)? {
                return Ok(Some(v));
            }
            if let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ty)? {
                let elem_lay = self.lay(elem_ty)?;
                let lay = self.lay(ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                let align_p = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), zero, slot, head_off as i32);
                self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
                self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
                return self.canonical_owned(slot, ty).map(Some);
            }
        }
        if self.world.tys.kind(ty) == K::Tuple {
            let elems = self.world.tys.args_small(ty);
            let lay = self.lay(ty)?;
            if lay.size == 0 {
                return Ok(Some(V::Zst));
            }
            let out = self.slot(lay.size, lay.align)?;
            for (idx, elem_ty) in elems.into_iter().enumerate() {
                let val = self.lower_default_value(elem_ty, default_def, expr)?;
                if self.dead() {
                    return Ok(Some(V::Zst));
                }
                let off = lay.offsets[idx];
                let dst = if off == 0 {
                    out
                } else {
                    let o = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, out, o)
                };
                self.store(Place::Mem(dst, None), val, elem_ty)?;
            }
            return self.read(Place::Mem(out, None), ty).map(Some);
        }
        Ok(None)
    }

    fn load_v128(&mut self, val: V, ty: Ty, expr: u32) -> R<Value> {
        if let V::Scalar(v) = val
            && self.b.body.value_type(v) == Type::V128
        {
            return Ok(v);
        }
        let place = self.spill(val, ty)?;
        let addr = self.place_addr(place, ty, expr)?;
        let lay = self.lay(ty)?;
        Ok(self.b.load(Type::V128, MemFlags::aligned(lay.align.min(16)), addr, 0))
    }

    fn store_v128(&mut self, v: Value, ret_ty: Ty) -> R<V> {
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(16), lay.align.max(16))?;
        self.b.store(MemFlags::aligned(16), v, slot, 0);
        Ok(V::Mem(slot))
    }

    fn try_lower_x86_sse2(&mut self, name: &str, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        match name {
            "_mm_loadu_si128" | "_mm_load_si128" if values.len() == 1 => {
                let p = self.scalar(values[0].0, values[0].1)?;
                let align = if name == "_mm_load_si128" { 16 } else { 1 };
                let v = self.b.load(Type::V128, MemFlags::aligned(align), p, 0);
                self.store_v128(v, ret_ty).map(Some)
            }
            "_mm_storeu_si128" | "_mm_store_si128" if values.len() == 2 && ret_ty == Tys::UNIT => {
                let p = self.scalar(values[0].0, values[0].1)?;
                let v = self.load_v128(values[1].0, values[1].1, expr)?;
                let align = if name == "_mm_store_si128" { 16 } else { 1 };
                self.b.store(MemFlags::aligned(align), v, p, 0);
                Ok(Some(V::Zst))
            }
            "_mm_setzero_si128" if values.is_empty() => {
                let z = self.b.iconst(Type::I8, 0);
                let v = self.b.splat(Lanes::I8x16, z);
                self.store_v128(v, ret_ty).map(Some)
            }
            "_mm_set1_epi8" if values.len() == 1 => {
                let s = self.scalar(values[0].0, values[0].1)?;
                let v = self.b.splat(Lanes::I8x16, s);
                self.store_v128(v, ret_ty).map(Some)
            }
            "_mm_set_epi64x" if values.len() == 2 => {
                let e1 = self.scalar(values[0].0, values[0].1)?;
                let e0 = self.scalar(values[1].0, values[1].1)?;
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(16), lay.align.max(16))?;
                self.b.store(MemFlags::aligned(8), e0, slot, 0);
                self.b.store(MemFlags::aligned(8), e1, slot, 8);
                Ok(Some(V::Mem(slot)))
            }
            "_mm_add_epi32" if values.len() == 2 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let v = self.b.vector(VectorOp::Add, Lanes::I32x4, a, b);
                self.store_v128(v, ret_ty).map(Some)
            }
            "_mm_shuffle_epi32" if values.len() == 2 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let imm = self.scalar(values[1].0, values[1].1)?;
                let src = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), a, src, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let three = self.b.iconst(Type::I32, 3);
                let two = self.b.iconst(Type::I32, 2);
                for k in 0..4u32 {
                    let sh = self.b.iconst(Type::I32, (k * 2) as u128);
                    let shifted = self.b.binary(BinaryOp::Ushr, imm, sh);
                    let lane = self.b.binary(BinaryOp::Band, shifted, three);
                    let byte_off = self.b.binary(BinaryOp::Ishl, lane, two);
                    let byte_off64 = self.b.cast(CastOp::Zext, Type::I64, byte_off);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off64);
                    let addr = self.b.binary(BinaryOp::Iadd, src, off_p);
                    let word = self.b.load(Type::I32, MemFlags::aligned(4), addr, 0);
                    self.b.store(MemFlags::aligned(4), word, dst, (k * 4) as i32);
                }
                Ok(Some(V::Mem(dst)))
            }
            "_mm_blend_epi16" if values.len() == 3 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let imm = self.scalar(values[2].0, values[2].1)?;
                let sa = self.slot(16, 16)?;
                let sb = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), a, sa, 0);
                self.b.store(MemFlags::aligned(16), b, sb, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let one = self.b.iconst(Type::I32, 1);
                let zero = self.b.iconst(Type::I32, 0);
                for k in 0..8u32 {
                    let va = self.b.load(Type::I16, MemFlags::aligned(2), sa, (k * 2) as i32);
                    let vb = self.b.load(Type::I16, MemFlags::aligned(2), sb, (k * 2) as i32);
                    let sh = self.b.iconst(Type::I32, k as u128);
                    let shifted = self.b.binary(BinaryOp::Ushr, imm, sh);
                    let bit = self.b.binary(BinaryOp::Band, shifted, one);
                    let take_b = self.b.icmp(IntCC::Ne, bit, zero);
                    let out = self.b.select(take_b, vb, va);
                    self.b.store(MemFlags::aligned(2), out, dst, (k * 2) as i32);
                }
                Ok(Some(V::Mem(dst)))
            }
            "_mm_alignr_epi8" if values.len() == 3 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let imm = self.scalar(values[2].0, values[2].1)?;
                let tmp = self.slot(48, 16)?;
                let z = self.b.iconst(Type::I8, 0);
                let zv = self.b.splat(Lanes::I8x16, z);
                self.b.store(MemFlags::aligned(16), b, tmp, 0);
                self.b.store(MemFlags::aligned(16), a, tmp, 16);
                self.b.store(MemFlags::aligned(16), zv, tmp, 32);
                let mask = self.b.iconst(Type::I32, 0xff);
                let imm_b = self.b.binary(BinaryOp::Band, imm, mask);
                let lim = self.b.iconst(Type::I32, 32);
                let over = self.b.icmp(IntCC::Ugt, imm_b, lim);
                let clamped = self.b.select(over, lim, imm_b);
                let off64 = self.b.cast(CastOp::Zext, Type::I64, clamped);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off64);
                let addr = self.b.binary(BinaryOp::Iadd, tmp, off_p);
                let res = self.b.load(Type::V128, MemFlags::aligned(1), addr, 0);
                self.store_v128(res, ret_ty).map(Some)
            }
            "_mm_shuffle_epi8" if values.len() == 2 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let sa = self.slot(16, 16)?;
                let sb = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), a, sa, 0);
                self.b.store(MemFlags::aligned(16), b, sb, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let hi_mask = self.b.iconst(Type::I8, 0x80);
                let lo_mask = self.b.iconst(Type::I8, 0x0f);
                let zero8 = self.b.iconst(Type::I8, 0);
                for k in 0..16i32 {
                    let ctl = self.b.load(Type::I8, MemFlags::aligned(1), sb, k);
                    let hi_bits = self.b.binary(BinaryOp::Band, ctl, hi_mask);
                    let is_zero = self.b.icmp(IntCC::Ne, hi_bits, zero8);
                    let idx8 = self.b.binary(BinaryOp::Band, ctl, lo_mask);
                    let idx64 = self.b.cast(CastOp::Zext, Type::I64, idx8);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx64);
                    let addr = self.b.binary(BinaryOp::Iadd, sa, off_p);
                    let loaded = self.b.load(Type::I8, MemFlags::aligned(1), addr, 0);
                    let out = self.b.select(is_zero, zero8, loaded);
                    self.b.store(MemFlags::aligned(1), out, dst, k);
                }
                Ok(Some(V::Mem(dst)))
            }
            "_mm_sha256msg1_epu32" if values.len() == 2 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let sa = self.slot(16, 16)?;
                let sb = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), a, sa, 0);
                self.b.store(MemFlags::aligned(16), b, sb, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let w = [
                    self.b.load(Type::I32, MemFlags::aligned(4), sa, 0),
                    self.b.load(Type::I32, MemFlags::aligned(4), sa, 4),
                    self.b.load(Type::I32, MemFlags::aligned(4), sa, 8),
                    self.b.load(Type::I32, MemFlags::aligned(4), sa, 12),
                    self.b.load(Type::I32, MemFlags::aligned(4), sb, 0),
                ];
                let c7 = self.b.iconst(Type::I32, 7);
                let c18 = self.b.iconst(Type::I32, 18);
                let c3 = self.b.iconst(Type::I32, 3);
                for i in 0..4usize {
                    let x = w[i + 1];
                    let r7 = self.b.binary(BinaryOp::Rotr, x, c7);
                    let r18 = self.b.binary(BinaryOp::Rotr, x, c18);
                    let s3 = self.b.binary(BinaryOp::Ushr, x, c3);
                    let t = self.b.binary(BinaryOp::Bxor, r7, r18);
                    let sig0 = self.b.binary(BinaryOp::Bxor, t, s3);
                    let out = self.b.binary(BinaryOp::Iadd, w[i], sig0);
                    self.b.store(MemFlags::aligned(4), out, dst, (i * 4) as i32);
                }
                Ok(Some(V::Mem(dst)))
            }
            "_mm_sha256msg2_epu32" if values.len() == 2 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let sa = self.slot(16, 16)?;
                let sb = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), a, sa, 0);
                self.b.store(MemFlags::aligned(16), b, sb, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let a0 = self.b.load(Type::I32, MemFlags::aligned(4), sa, 0);
                let a1 = self.b.load(Type::I32, MemFlags::aligned(4), sa, 4);
                let a2 = self.b.load(Type::I32, MemFlags::aligned(4), sa, 8);
                let a3 = self.b.load(Type::I32, MemFlags::aligned(4), sa, 12);
                let b2 = self.b.load(Type::I32, MemFlags::aligned(4), sb, 8);
                let b3 = self.b.load(Type::I32, MemFlags::aligned(4), sb, 12);
                let c17 = self.b.iconst(Type::I32, 17);
                let c19 = self.b.iconst(Type::I32, 19);
                let c10 = self.b.iconst(Type::I32, 10);
                let sig1 = |this: &mut Self, x: Value| {
                    let r17 = this.b.binary(BinaryOp::Rotr, x, c17);
                    let r19 = this.b.binary(BinaryOp::Rotr, x, c19);
                    let s10 = this.b.binary(BinaryOp::Ushr, x, c10);
                    let t = this.b.binary(BinaryOp::Bxor, r17, r19);
                    this.b.binary(BinaryOp::Bxor, t, s10)
                };
                let s0 = sig1(self, b2);
                let w16 = self.b.binary(BinaryOp::Iadd, a0, s0);
                let s1 = sig1(self, b3);
                let w17 = self.b.binary(BinaryOp::Iadd, a1, s1);
                let s2 = sig1(self, w16);
                let w18 = self.b.binary(BinaryOp::Iadd, a2, s2);
                let s3 = sig1(self, w17);
                let w19 = self.b.binary(BinaryOp::Iadd, a3, s3);
                self.b.store(MemFlags::aligned(4), w16, dst, 0);
                self.b.store(MemFlags::aligned(4), w17, dst, 4);
                self.b.store(MemFlags::aligned(4), w18, dst, 8);
                self.b.store(MemFlags::aligned(4), w19, dst, 12);
                Ok(Some(V::Mem(dst)))
            }
            "_mm_sha256rnds2_epu32" if values.len() == 3 => {
                let cdgh = self.load_v128(values[0].0, values[0].1, expr)?;
                let abef = self.load_v128(values[1].0, values[1].1, expr)?;
                let wk = self.load_v128(values[2].0, values[2].1, expr)?;
                let s0 = self.slot(16, 16)?;
                let s1 = self.slot(16, 16)?;
                let sk = self.slot(16, 16)?;
                self.b.store(MemFlags::aligned(16), cdgh, s0, 0);
                self.b.store(MemFlags::aligned(16), abef, s1, 0);
                self.b.store(MemFlags::aligned(16), wk, sk, 0);
                let lay = self.lay(ret_ty)?;
                let dst = self.slot(lay.size.max(16), lay.align.max(16))?;
                let mut h = self.b.load(Type::I32, MemFlags::aligned(4), s0, 0);
                let mut g = self.b.load(Type::I32, MemFlags::aligned(4), s0, 4);
                let mut d = self.b.load(Type::I32, MemFlags::aligned(4), s0, 8);
                let mut c = self.b.load(Type::I32, MemFlags::aligned(4), s0, 12);
                let mut f = self.b.load(Type::I32, MemFlags::aligned(4), s1, 0);
                let mut e = self.b.load(Type::I32, MemFlags::aligned(4), s1, 4);
                let mut b = self.b.load(Type::I32, MemFlags::aligned(4), s1, 8);
                let mut a = self.b.load(Type::I32, MemFlags::aligned(4), s1, 12);
                let wk_vals = [
                    self.b.load(Type::I32, MemFlags::aligned(4), sk, 0),
                    self.b.load(Type::I32, MemFlags::aligned(4), sk, 4),
                ];
                let all_ones = self.b.iconst(Type::I32, 0xffff_ffff);
                let c2 = self.b.iconst(Type::I32, 2);
                let c6 = self.b.iconst(Type::I32, 6);
                let c11 = self.b.iconst(Type::I32, 11);
                let c13 = self.b.iconst(Type::I32, 13);
                let c22 = self.b.iconst(Type::I32, 22);
                let c25 = self.b.iconst(Type::I32, 25);
                for k in wk_vals {
                    let e_not = self.b.binary(BinaryOp::Bxor, e, all_ones);
                    let ef = self.b.binary(BinaryOp::Band, e, f);
                    let neg_g = self.b.binary(BinaryOp::Band, e_not, g);
                    let ch = self.b.binary(BinaryOp::Bxor, ef, neg_g);
                    let ab = self.b.binary(BinaryOp::Band, a, b);
                    let ac = self.b.binary(BinaryOp::Band, a, c);
                    let bc = self.b.binary(BinaryOp::Band, b, c);
                    let ab_ac = self.b.binary(BinaryOp::Bxor, ab, ac);
                    let maj = self.b.binary(BinaryOp::Bxor, ab_ac, bc);
                    let e6 = self.b.binary(BinaryOp::Rotr, e, c6);
                    let e11 = self.b.binary(BinaryOp::Rotr, e, c11);
                    let e25 = self.b.binary(BinaryOp::Rotr, e, c25);
                    let e6_11 = self.b.binary(BinaryOp::Bxor, e6, e11);
                    let sum1 = self.b.binary(BinaryOp::Bxor, e6_11, e25);
                    let a2 = self.b.binary(BinaryOp::Rotr, a, c2);
                    let a13 = self.b.binary(BinaryOp::Rotr, a, c13);
                    let a22 = self.b.binary(BinaryOp::Rotr, a, c22);
                    let a2_13 = self.b.binary(BinaryOp::Bxor, a2, a13);
                    let sum0 = self.b.binary(BinaryOp::Bxor, a2_13, a22);
                    let h_s1 = self.b.binary(BinaryOp::Iadd, h, sum1);
                    let h_s1_ch = self.b.binary(BinaryOp::Iadd, h_s1, ch);
                    let t1 = self.b.binary(BinaryOp::Iadd, h_s1_ch, k);
                    let s0_maj = self.b.binary(BinaryOp::Iadd, sum0, maj);
                    let next_a = self.b.binary(BinaryOp::Iadd, t1, s0_maj);
                    let next_e = self.b.binary(BinaryOp::Iadd, d, t1);
                    h = g;
                    g = f;
                    f = e;
                    e = next_e;
                    d = c;
                    c = b;
                    b = a;
                    a = next_a;
                }
                self.b.store(MemFlags::aligned(4), f, dst, 0);
                self.b.store(MemFlags::aligned(4), e, dst, 4);
                self.b.store(MemFlags::aligned(4), b, dst, 8);
                self.b.store(MemFlags::aligned(4), a, dst, 12);
                Ok(Some(V::Mem(dst)))
            }
            "_mm_or_si128" | "_mm_and_si128" | "_mm_xor_si128" | "_mm_add_epi8" | "_mm_sub_epi8" | "_mm_cmpeq_epi8" | "_mm_cmpgt_epi8"
                if values.len() == 2 =>
            {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let op = match name {
                    "_mm_or_si128" => VectorOp::Or,
                    "_mm_and_si128" => VectorOp::And,
                    "_mm_xor_si128" => VectorOp::Xor,
                    "_mm_add_epi8" => VectorOp::Add,
                    "_mm_sub_epi8" => VectorOp::Sub,
                    "_mm_cmpeq_epi8" => VectorOp::CmpEq,
                    "_mm_cmpgt_epi8" => VectorOp::CmpGtS,
                    _ => unreachable!(),
                };
                let v = self.b.vector(op, Lanes::I8x16, a, b);
                self.store_v128(v, ret_ty).map(Some)
            }
            "_mm_movemask_epi8" if values.len() == 1 && ret_ty == Tys::I32 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let m = self.b.movemask(Lanes::I8x16, a);
                Ok(Some(V::Scalar(m)))
            }
            "_mm256_loadu_si256" if values.len() == 1 => {
                let p = self.scalar(values[0].0, values[0].1)?;
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(32), lay.align.max(16))?;
                let v0 = self.b.load(Type::V128, MemFlags::aligned(1), p, 0);
                let v1 = self.b.load(Type::V128, MemFlags::aligned(1), p, 16);
                self.b.store(MemFlags::aligned(16), v0, slot, 0);
                self.b.store(MemFlags::aligned(16), v1, slot, 16);
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm256_set1_epi8" if values.len() == 1 => {
                let s = self.scalar(values[0].0, values[0].1)?;
                let v = self.b.splat(Lanes::I8x16, s);
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(32), lay.align.max(16))?;
                self.b.store(MemFlags::aligned(16), v, slot, 0);
                self.b.store(MemFlags::aligned(16), v, slot, 16);
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm256_or_si256" | "_mm256_add_epi8" | "_mm256_cmpeq_epi8" | "_mm256_cmpgt_epi8" if values.len() == 2 => {
                let ap = self.spill(values[0].0, values[0].1)?;
                let aa = self.place_addr(ap, values[0].1, expr)?;
                let bp = self.spill(values[1].0, values[1].1)?;
                let ba = self.place_addr(bp, values[1].1, expr)?;
                let op = match name {
                    "_mm256_or_si256" => VectorOp::Or,
                    "_mm256_add_epi8" => VectorOp::Add,
                    "_mm256_cmpeq_epi8" => VectorOp::CmpEq,
                    _ => VectorOp::CmpGtS,
                };
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(32), lay.align.max(16))?;
                for k in 0..2i32 {
                    let va = self.b.load(Type::V128, MemFlags::aligned(16), aa, k * 16);
                    let vb = self.b.load(Type::V128, MemFlags::aligned(16), ba, k * 16);
                    let r = self.b.vector(op, Lanes::I8x16, va, vb);
                    self.b.store(MemFlags::aligned(16), r, slot, k * 16);
                }
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm256_movemask_epi8" if values.len() == 1 && ret_ty == Tys::I32 => {
                let ap = self.spill(values[0].0, values[0].1)?;
                let aa = self.place_addr(ap, values[0].1, expr)?;
                let v0 = self.b.load(Type::V128, MemFlags::aligned(16), aa, 0);
                let v1 = self.b.load(Type::V128, MemFlags::aligned(16), aa, 16);
                let m0 = self.b.movemask(Lanes::I8x16, v0);
                let m1 = self.b.movemask(Lanes::I8x16, v1);
                let s16 = self.b.iconst(Type::I32, 16);
                let hi = self.b.binary(BinaryOp::Ishl, m1, s16);
                Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, m0, hi))))
            }
            "_mm512_loadu_si512" if values.len() == 1 => {
                let p = self.scalar(values[0].0, values[0].1)?;
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(64), lay.align.max(16))?;
                for k in 0..4i32 {
                    let v = self.b.load(Type::V128, MemFlags::aligned(1), p, k * 16);
                    self.b.store(MemFlags::aligned(16), v, slot, k * 16);
                }
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm512_set1_epi8" if values.len() == 1 => {
                let s = self.scalar(values[0].0, values[0].1)?;
                let v = self.b.splat(Lanes::I8x16, s);
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(64), lay.align.max(16))?;
                for k in 0..4i32 {
                    self.b.store(MemFlags::aligned(16), v, slot, k * 16);
                }
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm512_or_si512" | "_mm512_add_epi8" if values.len() == 2 => {
                let ap = self.spill(values[0].0, values[0].1)?;
                let aa = self.place_addr(ap, values[0].1, expr)?;
                let bp = self.spill(values[1].0, values[1].1)?;
                let ba = self.place_addr(bp, values[1].1, expr)?;
                let op = if name == "_mm512_or_si512" { VectorOp::Or } else { VectorOp::Add };
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(64), lay.align.max(16))?;
                for k in 0..4i32 {
                    let va = self.b.load(Type::V128, MemFlags::aligned(16), aa, k * 16);
                    let vb = self.b.load(Type::V128, MemFlags::aligned(16), ba, k * 16);
                    let r = self.b.vector(op, Lanes::I8x16, va, vb);
                    self.b.store(MemFlags::aligned(16), r, slot, k * 16);
                }
                self.read(Place::Mem(slot, None), ret_ty).map(Some)
            }
            "_mm512_cmpeq_epi8_mask" | "_mm512_cmpgt_epi8_mask" if values.len() == 2 && self.world.tys.kind(ret_ty) == K::U64 => {
                let ap = self.spill(values[0].0, values[0].1)?;
                let aa = self.place_addr(ap, values[0].1, expr)?;
                let bp = self.spill(values[1].0, values[1].1)?;
                let ba = self.place_addr(bp, values[1].1, expr)?;
                let op = if name == "_mm512_cmpeq_epi8_mask" {
                    VectorOp::CmpEq
                } else {
                    VectorOp::CmpGtS
                };
                let mut acc = self.b.iconst(Type::I64, 0);
                for k in 0..4i32 {
                    let va = self.b.load(Type::V128, MemFlags::aligned(16), aa, k * 16);
                    let vb = self.b.load(Type::V128, MemFlags::aligned(16), ba, k * 16);
                    let eq = self.b.vector(op, Lanes::I8x16, va, vb);
                    let m32 = self.b.movemask(Lanes::I8x16, eq);
                    let m64 = self.b.cast(CastOp::Zext, Type::I64, m32);
                    let sh = self.b.iconst(Type::I64, (k * 16) as u128);
                    let part = self.b.binary(BinaryOp::Ishl, m64, sh);
                    acc = self.b.binary(BinaryOp::Bor, acc, part);
                }
                Ok(Some(V::Scalar(acc)))
            }
            _ => Ok(None),
        }
    }

    fn try_lower_slice_range_get_unchecked(&mut self, recv: (V, Ty), idx: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_inner = self.world.tys.inner(recv.1);
        let Some((base_ptr, base_len, elem_ty)) = self.extract_slice_pair(recv.0, recv.1, recv_inner)? else {
            return Ok(None);
        };
        let ret_inner = self.world.tys.inner(ret_ty);
        let is_str = ret_inner == Tys::STR && elem_ty == Tys::U8;
        let is_slice = self.world.tys.kind(ret_inner) == K::Slice && self.world.tys.inner(ret_inner) == elem_ty;
        if !is_str && !is_slice {
            return Ok(None);
        }
        let range_def = self.world.tys.a(idx.1);
        let rpath = self.world.path(range_def);
        let (start, end) = match rpath.as_str() {
            "core::ops::range::Range" => {
                let (Some((so, _)), Some((eo, _))) = (self.adt_field_by_name(idx.1, "start")?, self.adt_field_by_name(idx.1, "end")?)
                else {
                    return Ok(None);
                };
                let p = self.spill(idx.0, idx.1)?;
                let a = self.place_addr(p, idx.1, expr)?;
                let s = self.b.load(Type::I64, MemFlags::aligned(8), a, so as i32);
                let e = self.b.load(Type::I64, MemFlags::aligned(8), a, eo as i32);
                (s, e)
            }
            "core::ops::range::RangeFrom" => {
                let Some((so, _)) = self.adt_field_by_name(idx.1, "start")? else {
                    return Ok(None);
                };
                let p = self.spill(idx.0, idx.1)?;
                let a = self.place_addr(p, idx.1, expr)?;
                let s = self.b.load(Type::I64, MemFlags::aligned(8), a, so as i32);
                (s, base_len)
            }
            "core::ops::range::RangeTo" => {
                let Some((eo, _)) = self.adt_field_by_name(idx.1, "end")? else {
                    return Ok(None);
                };
                let p = self.spill(idx.0, idx.1)?;
                let a = self.place_addr(p, idx.1, expr)?;
                let e = self.b.load(Type::I64, MemFlags::aligned(8), a, eo as i32);
                let zero = self.b.iconst(Type::I64, 0);
                (zero, e)
            }
            "core::ops::range::RangeFull" => {
                let zero = self.b.iconst(Type::I64, 0);
                (zero, base_len)
            }
            _ => return Ok(None),
        };
        let elem_lay = self.lay(elem_ty)?;
        let out_ptr = if elem_lay.size == 0 {
            base_ptr
        } else if elem_lay.size == 1 {
            let sp = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            self.b.binary(BinaryOp::Iadd, base_ptr, sp)
        } else {
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, start, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            self.b.binary(BinaryOp::Iadd, base_ptr, off_p)
        };
        let out_len = self.b.binary(BinaryOp::Isub, end, start);
        Ok(Some(V::Pair(out_ptr, out_len)))
    }

    pub(super) fn try_lower_std_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let path = self.world.path_small(def);
        if path == "alloc::fmt::format"
            && values.len() == 1
            && let Some(inner_def) = self.world.ext_def_by_path("alloc::fmt::format::format_inner")
            && self.world.ext_mono(inner_def, Tys::UNIT).is_some()
        {
            let abi = self.abi_for(inner_def, Tys::UNIT, expr)?;
            return self.call_args(&abi, values, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "from_str" | "parse")
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.inner(values[0].1) == Tys::STR
        {
            let norm_ret = self.world.normalize_deep(ret_ty);
            if self.world.tys.kind(norm_ret) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(norm_ret))
                && self.world.tys.args_of(norm_ret).len() == 2
            {
                let ok_ty = self.world.normalize_deep(self.world.tys.arg(norm_ret, 0));
                if self.world.tys.kind(ok_ty) == K::Adt
                    && self.world.prelude_def("String", true) == Some(self.world.tys.a(ok_ty))
                    && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(norm_ret), "Ok")
                {
                    let (sp, sl) = self.pair(values[0].0, values[0].1)?;
                    if let Some(sv) = self.alloc_vec_from_slice(sp, sl, ok_ty, expr)? {
                        return self.construct(norm_ret, ok_v, &[sv]).map(Some);
                    }
                }
                if let Some(v) = self.try_lower_str_parse_int(values[0].0, values[0].1, norm_ret, expr)? {
                    return Ok(Some(v));
                }
            }
        }
        if name == "from_utf8"
            && values.len() == 1
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(str_def) = self.world.prelude_def("String", true)
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && self.world.tys.a(self.world.tys.arg(ret_ty, 0)) == str_def
            && let Some(from_utf8_fn) = self
                .world
                .path_def("core::str::from_utf8")
                .or_else(|| self.world.path_def("core::str::converts::from_utf8"))
            && let Some(ue_def) = self
                .world
                .path_def("core::str::Utf8Error")
                .or_else(|| self.world.path_def("core::str::error::Utf8Error"))
            && let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(values[0].1)?
            && elem_ty == Tys::U8
        {
            let str_ty = self.world.tys.arg(ret_ty, 0);
            let f_err_ty = self.world.tys.arg(ret_ty, 1);
            let vec_ty = values[0].1;
            let bytes_slice = self.world.tys.slice(Tys::U8);
            let bytes_ref = self.world.tys.reference(bytes_slice, false);
            let str_ref = self.world.tys.reference(Tys::STR, false);
            let ue_ty = self.world.tys.adt(ue_def, &[]);
            let chk_res_ty = self.world.tys.adt(res_def, &[str_ref, ue_ty]);
            let vp = self.spill(values[0].0, vec_ty)?;
            let va = self.place_addr(vp, vec_ty, expr)?;
            let dp = self.b.load(Type::Ptr, MemFlags::aligned(8), va, ptr_off as i32);
            let dl = self.b.load(Type::I64, MemFlags::aligned(8), va, len_off as i32);
            if let Some(rv) = self.call_std_non_generic_fn(from_utf8_fn, &[(V::Pair(dp, dl), bytes_ref)], chk_res_ty, expr)?
                && let Some((eb_off, _)) = self.field_offset_by_name(f_err_ty, "bytes")?
                && let Some((ee_off, _)) = self.field_offset_by_name(f_err_ty, "error")?
            {
                let rp = self.spill(rv, chk_res_ty)?;
                let is_ok = self.variant_test(rp, chk_res_ty, ok_v)?;
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                if let Some(c) = is_ok {
                    self.b.brif(c, ok_bb, &[], err_bb, &[]);
                } else {
                    self.b.jump(ok_bb, &[]);
                }
                self.b.switch_to_block(ok_bb);
                let vec_val = self.read(vp, vec_ty)?;
                let s_lay = self.lay(str_ty)?;
                let s_slot = self.slot(s_lay.size.max(1), s_lay.align.max(1))?;
                self.store(Place::Mem(s_slot, None), vec_val, vec_ty)?;
                let s_val = self.read(Place::Mem(s_slot, None), str_ty)?;
                let ov = self.construct(ret_ty, ok_v, &[s_val])?;
                if let Some(d) = dest {
                    self.store(d, ov, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(err_bb);
                let (efl, _) = self.field_layout(chk_res_ty, err_v)?;
                let rpa = self.place_addr(rp, chk_res_ty, expr)?;
                let uep = self.ptr_add(rpa, efl.offsets[0]);
                let ue_val = self.read(Place::Mem(uep, None), ue_ty)?;
                let vec_val2 = self.read(vp, vec_ty)?;
                let e_lay = self.lay(f_err_ty)?;
                let e_slot = self.slot(e_lay.size.max(1), e_lay.align.max(1))?;
                let ebp = self.ptr_add(e_slot, eb_off);
                let eep = self.ptr_add(e_slot, ee_off);
                self.store(Place::Mem(ebp, None), vec_val2, vec_ty)?;
                self.store(Place::Mem(eep, None), ue_val, ue_ty)?;
                let e_val = self.read(Place::Mem(e_slot, None), f_err_ty)?;
                let ev = self.construct(ret_ty, err_v, &[e_val])?;
                if let Some(d) = dest {
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "from_utf8_unchecked"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.inner(ret_ty) == Tys::STR
        {
            let (p, l) = self.pair(values[0].0, values[0].1)?;
            return Ok(Some(V::Pair(p, l)));
        }
        if name == "from_utf8_unchecked"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(values[0].1))
            && self.lay(values[0].1)?.size == self.lay(ret_ty)?.size
        {
            let place = self.spill(values[0].0, values[0].1)?;
            let addr = self.place_addr(place, values[0].1, expr)?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }
        if name == "as_mut_vec"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::RefMut
            && self.world.tys.kind(ret_ty) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(self.world.tys.inner(values[0].1)))
        {
            return Ok(Some(values[0].0));
        }
        if name == "from_u32_unchecked" && values.len() == 1 && values[0].1 == Tys::U32 && ret_ty == Tys::CHAR {
            return Ok(Some(values[0].0));
        }
        if name == "caller" && values.is_empty() && path.contains("panic::location") {
            let loc = self.location_token(self.src.lo(expr))?;
            return Ok(Some(V::Scalar(loc)));
        }
        if path == "std::io::stdio::stderr"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && let Some(stdout_def) = self.world.path_def("std::io::stdout")
            && let Some(mono_idx) = self.world.ext_mono(stdout_def, Tys::UNIT)
            && let Some(prefix) = self.world.mono[mono_idx as usize]
                .symbol
                .strip_prefix("_RNvNtNt")
                .and_then(|s| s.strip_suffix("2io5stdio6stdout"))
        {
            let inst_sym = format!("_RNvNvNtNt{prefix}2io5stdio6stderr8INSTANCE");
            let id = if let Some(idx) = self.module.datas.iter().position(|d| d.name == inst_sym) {
                nanorust_ir::DataId(idx as u32)
            } else {
                self.module.declare_data(nanorust_ir::Data {
                    name: inst_sym,
                    linkage: Linkage::Import,
                    visibility: Visibility::Default,
                    align: 8,
                    mutable: true,
                    tls: false,
                    section: None,
                    init: None,
                })
            };
            let addr = self.b.data_addr(id, 0);
            return Ok(Some(V::Scalar(addr)));
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::mem::manually_drop::ManuallyDrop"
        {
            let place = self.spill(values[0].0, values[0].1)?;
            let addr = self.place_addr(place, values[0].1, expr)?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }
        if path.starts_with("libc::") && name == "mremap" && values.len() >= 4 {
            let mut param_tys = Vec::with_capacity(values.len());
            let mut call_args = Vec::with_capacity(values.len());
            for &(v, t) in values {
                let s = self.scalar(v, t)?;
                param_tys.push(self.b.body.value_type(s));
                call_args.push(s);
            }
            let sig = nanorust_ir::Signature::new(&param_tys, &[Type::Ptr]);
            let f = self
                .ctx
                .get_or_declare_func(self.module, "mremap", sig, Linkage::Import, Visibility::Default);
            let res = self.b.call(f, &call_args, &[Type::Ptr]);
            return Ok(Some(V::Scalar(res[0])));
        }
        if name == "fence" && values.len() == 1 && ret_ty == Tys::UNIT && self.world.path_small(def) == "core::sync::atomic::fence" {
            self.b.fence(nanorust_ir::AtomicOrdering::SeqCst);
            return Ok(Some(V::Zst));
        }
        if name == "as_bytes"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(ret_ty)) == Tys::U8
            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(self.world.tys.inner(values[0].1))?
            && elem_ty == Tys::U8
        {
            let addr = self.scalar(values[0].0, values[0].1)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "last_os_error"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::error::Error" | "alloc::io::error::Error" | "std::io::error::Error" | "std::io::Error"
            )
        {
            return self.emit_last_os_error(ret_ty, expr);
        }
        if name == "from_bits" && values.len() == 1 {
            if values[0].1 == Tys::U32 && self.world.tys.kind(ret_ty) == K::F32 {
                let b = self.scalar(values[0].0, Tys::U32)?;
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::F32, b))));
            }
            if self.world.tys.kind(values[0].1) == K::U64 && self.world.tys.kind(ret_ty) == K::F64 {
                let b = self.scalar(values[0].0, values[0].1)?;
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::F64, b))));
            }
        }
        if name == "to_bits" && values.len() == 1 {
            let fk = self.world.tys.kind(values[0].1);
            if fk == K::F32 && ret_ty == Tys::U32 {
                let fv = self.scalar(values[0].0, values[0].1)?;
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I32, fv))));
            }
            if fk == K::F64 && self.world.tys.kind(ret_ty) == K::U64 {
                let fv = self.scalar(values[0].0, values[0].1)?;
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I64, fv))));
            }
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::cell::once::OnceCell"
            && let Some(elem_ty) = self.world.tys.args_of(ret_ty).first().copied()
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let opt_ty = self.world.tys.adt(opt_def, &[elem_ty]);
            let nv = self.construct(opt_ty, none_v, &[])?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.store(Place::Mem(slot, None), nv, opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "from_str_radix"
            && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.inner(values[0].1) == Tys::STR
            && values[1].1 == Tys::U32
            && let Some(v) = self.try_lower_str_parse_int_radix(values[0].0, values[0].1, values[1].0, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "from_u32"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::U32
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty) == [Tys::CHAR]
        {
            let opt_def = self.world.tys.a(ret_ty);
            if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) {
                let v = self.scalar(values[0].0, Tys::U32)?;
                let max_c = self.b.iconst(Type::I32, 0x10_FFFF);
                let sur_lo = self.b.iconst(Type::I32, 0xD800);
                let sur_hi = self.b.iconst(Type::I32, 0xDFFF);
                let le_max = self.b.icmp(IntCC::Ule, v, max_c);
                let lt_lo = self.b.icmp(IntCC::Ult, v, sur_lo);
                let gt_hi = self.b.icmp(IntCC::Ugt, v, sur_hi);
                let not_sur = self.b.binary(BinaryOp::Bor, lt_lo, gt_hi);
                let valid = self.b.binary(BinaryOp::Band, le_max, not_sur);
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(valid, ok_bb, &[], none_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(v)])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "try_from"
            && values.len() == 1
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
        {
            let src_ty = values[0].1;
            let dst_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let sk = self.world.tys.kind(src_ty);
            let dk = self.world.tys.kind(dst_ty);
            if sk.is_int()
                && dk.is_int()
                && self.world.tys.kind(err_ty) == K::Adt
                && self.world.name(self.world.tys.a(err_ty)) == "TryFromIntError"
                && let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
            {
                let slay = self.lay(src_ty)?;
                let dlay = self.lay(dst_ty)?;
                let s_signed = sk.is_signed();
                let d_signed = dk.is_signed();
                let sv = self.scalar(values[0].0, src_ty)?;
                let sir = self.b.body.value_type(sv);
                let dir = match dlay.repr {
                    Repr::Scalar(sc) => crate::lower::ir_scalar(sc),
                    _ => return Ok(None),
                };
                let sbits = (slay.size * 8) as u32;
                let dbits = (dlay.size * 8) as u32;
                let wt = if matches!(sk, K::I128 | K::U128) || matches!(dk, K::I128 | K::U128) {
                    Type::I128
                } else {
                    Type::I64
                };
                let sw = if sir == wt {
                    sv
                } else if s_signed {
                    self.b.cast(CastOp::Sext, wt, sv)
                } else {
                    self.b.cast(CastOp::Zext, wt, sv)
                };
                let ok_cond = if !s_signed && !d_signed {
                    if dbits >= sbits {
                        self.b.iconst(Type::I8, 1)
                    } else {
                        let max_v = self.b.iconst(wt, (1u128 << dbits) - 1);
                        self.b.icmp(IntCC::Ule, sw, max_v)
                    }
                } else if s_signed && !d_signed {
                    let z = self.b.iconst(wt, 0);
                    let ge0 = self.b.icmp(IntCC::Sge, sw, z);
                    if dbits >= sbits - 1 {
                        ge0
                    } else {
                        let max_v = self.b.iconst(wt, (1u128 << dbits) - 1);
                        let le_m = self.b.icmp(IntCC::Sle, sw, max_v);
                        self.b.binary(BinaryOp::Band, ge0, le_m)
                    }
                } else if !s_signed && d_signed {
                    if dbits > sbits {
                        self.b.iconst(Type::I8, 1)
                    } else {
                        let max_v = self.b.iconst(wt, (1u128 << (dbits - 1)) - 1);
                        self.b.icmp(IntCC::Ule, sw, max_v)
                    }
                } else if dbits >= sbits {
                    self.b.iconst(Type::I8, 1)
                } else {
                    let min_raw = if wt == Type::I128 {
                        (-(1i128 << (dbits - 1))) as u128
                    } else {
                        (-(1i128 << (dbits - 1))) as u64 as u128
                    };
                    let min_v = self.b.iconst(wt, min_raw);
                    let max_v = self.b.iconst(wt, (1u128 << (dbits - 1)) - 1);
                    let ge_m = self.b.icmp(IntCC::Sge, sw, min_v);
                    let le_m = self.b.icmp(IntCC::Sle, sw, max_v);
                    self.b.binary(BinaryOp::Band, ge_m, le_m)
                };
                let cast_val = if dir == wt { sw } else { self.b.cast(CastOp::Trunc, dir, sw) };
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(ok_cond, ok_bb, &[], err_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let ov = self.construct(ret_ty, ok_v, &[V::Scalar(cast_val)])?;
                if let Some(d) = dest {
                    self.store(d, ov, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(err_bb);
                let err_z = self.lower_zero_value(err_ty)?;
                let ev = self.construct(ret_ty, err_v, &[err_z])?;
                if let Some(d) = dest {
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if matches!(name.as_str(), "eq" | "ne")
            && values.len() == 2
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
        {
            let lt = self.world.tys.inner(values[0].1);
            let rt = self.world.tys.inner(values[1].1);
            if lt == rt {
                let lk = self.world.tys.kind(lt);
                if matches!(lk, K::F32 | K::F64) {
                    let lp = self.scalar(values[0].0, values[0].1)?;
                    let rp = self.scalar(values[1].0, values[1].1)?;
                    let fty = if lk == K::F32 { Type::F32 } else { Type::F64 };
                    let align = if lk == K::F32 { 4 } else { 8 };
                    let lv = self.b.load(fty, MemFlags::aligned(align), lp, 0);
                    let rv = self.b.load(fty, MemFlags::aligned(align), rp, 0);
                    let cc = if name == "eq" { FloatCC::Oeq } else { FloatCC::Une };
                    return Ok(Some(V::Scalar(self.b.fcmp(cc, lv, rv))));
                }
                if matches!(lk, K::I128 | K::U128) {
                    let lp = self.scalar(values[0].0, values[0].1)?;
                    let rp = self.scalar(values[1].0, values[1].1)?;
                    let l0 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 0);
                    let l1 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 8);
                    let r0 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 0);
                    let r1 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 8);
                    let e0 = self.b.icmp(IntCC::Eq, l0, r0);
                    let e1 = self.b.icmp(IntCC::Eq, l1, r1);
                    let eq = self.b.binary(BinaryOp::Band, e0, e1);
                    let out = if name == "eq" {
                        eq
                    } else {
                        let one = self.b.iconst(Type::I8, 1);
                        self.b.binary(BinaryOp::Bxor, eq, one)
                    };
                    return Ok(Some(V::Scalar(out)));
                }
                if lk == K::Adt
                    && self.world.path_small(self.world.tys.a(lt)).ends_with("::ErrorKind")
                    && let Repr::Scalar(sc) = self.lay(lt)?.repr
                {
                    let lp = self.scalar(values[0].0, values[0].1)?;
                    let rp = self.scalar(values[1].0, values[1].1)?;
                    let it = crate::lower::ir_scalar(sc);
                    let lv = self.b.load(it, MemFlags::aligned(it.bits() / 8), lp, 0);
                    let rv = self.b.load(it, MemFlags::aligned(it.bits() / 8), rp, 0);
                    let cc = if name == "eq" { IntCC::Eq } else { IntCC::Ne };
                    return Ok(Some(V::Scalar(self.b.icmp(cc, lv, rv))));
                }
            }
        }
        if matches!(name.as_str(), "as_str" | "as_bytes")
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && (self.world.tys.inner(ret_ty) == Tys::STR
                || (self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
                    && self.world.tys.inner(self.world.tys.inner(ret_ty)) == Tys::U8))
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self.world.tys.inner(values[0].1))?
        {
            let addr = self.scalar(values[0].0, values[0].1)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "last_os_error"
            && values.is_empty()
            && path.ends_with("io::error::Error::last_os_error")
            && let Some(v) = self.emit_last_os_error(ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "display"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::path::Display"
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let slot = self.slot(16, 8)?;
            self.b.store(MemFlags::aligned(8), p, slot, 0);
            self.b.store(MemFlags::aligned(8), l, slot, 8);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "with_capacity"
            && values.len() == 1
            && values[0].1 == Tys::USIZE
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)?
        {
            let elem_lay = self.lay(elem_ty)?;
            let alloc_fn = if elem_lay.size > 0 {
                match self.alloc_import("__rust_alloc") {
                    Some(f) => Some(f),
                    None => return Ok(None),
                }
            } else {
                None
            };
            let cap = self.scalar(values[0].0, Tys::USIZE)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            if let Some(alloc_fn) = alloc_fn {
                let non_zero = self.b.icmp(IntCC::Ne, cap, zero);
                let alloc_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(non_zero, alloc_bb, &[], done_bb, &[]);
                self.b.switch_to_block(alloc_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let ptr = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                self.b.store(MemFlags::aligned(8), ptr, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "new" | "default")
            && values.is_empty()
            && let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ret_ty)?
        {
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let align_p = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, slot, head_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "with_capacity"
            && values.len() == 1
            && values[0].1 == Tys::USIZE
            && let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ret_ty)?
        {
            let elem_lay = self.lay(elem_ty)?;
            let alloc_fn = if elem_lay.size > 0 {
                let Some(f) = self.alloc_import("__rust_alloc") else {
                    return Ok(None);
                };
                Some(f)
            } else {
                None
            };
            let req = self.scalar(values[0].0, Tys::USIZE)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let align_p = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, slot, head_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            if let Some(alloc_fn) = alloc_fn {
                let non_zero = self.b.icmp(IntCC::Ne, req, zero);
                let alloc_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(non_zero, alloc_bb, &[], done_bb, &[]);
                self.b.switch_to_block(alloc_bb);
                let cap_var = self.b.declare_var(Type::I64);
                let init_cap = self.b.iconst(Type::I64, 4);
                self.b.def_var(cap_var, init_cap);
                let p2_head = self.b.create_block();
                let p2_body = self.b.create_block();
                let p2_done = self.b.create_block();
                self.b.jump(p2_head, &[]);
                self.b.switch_to_block(p2_head);
                let cur_c = self.b.use_var(cap_var);
                let lt = self.b.icmp(IntCC::Ult, cur_c, req);
                self.b.brif(lt, p2_body, &[], p2_done, &[]);
                self.b.switch_to_block(p2_body);
                let two = self.b.iconst(Type::I64, 2);
                let doubled = self.b.binary(BinaryOp::Imul, cur_c, two);
                self.b.def_var(cap_var, doubled);
                self.b.jump(p2_head, &[]);
                self.b.switch_to_block(p2_done);
                let cap = self.b.use_var(cap_var);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let ptr = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                self.b.store(MemFlags::aligned(8), ptr, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.is_empty()
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)?
        {
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let align_p = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if (name == "new" || name == "from")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Box", true) == Some(self.world.tys.a(ret_ty))
            && !self.world.tys.args_of(ret_ty).is_empty()
        {
            let elem_ty = self.world.tys.arg(ret_ty, 0);
            let lay = self.lay(ret_ty)?;
            if matches!(lay.repr, Repr::Scalar(_)) && values[0].1 == elem_ty {
                let elem_lay = self.lay(elem_ty)?;
                let ptr = if elem_lay.size == 0 {
                    self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128)
                } else {
                    let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                        return Ok(None);
                    };
                    let bytes = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                    let p = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                    self.store(Place::Mem(p, None), values[0].0, elem_ty)?;
                    p
                };
                return Ok(Some(V::Scalar(ptr)));
            }
        }
        if matches!(path.as_str(), "std::panic::catch_unwind" | "std::panicking::catch_unwind")
            && values.len() == 1
            && let Some(val) = self.try_lower_catch_unwind(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if (path == "core::intrinsics::transmute" || path == "core::mem::transmute") && values.len() == 1 {
            let src_ty = values[0].1;
            let src_lay = self.lay(src_ty)?;
            let dst_lay = self.lay(ret_ty)?;
            if src_lay.size == dst_lay.size {
                if dst_lay.size == 0 {
                    return Ok(Some(V::Zst));
                }
                if let (Repr::Scalar(_), Repr::Scalar(ds)) = (src_lay.repr, dst_lay.repr) {
                    let s = self.scalar(values[0].0, src_ty)?;
                    let st = self.b.body.value_type(s);
                    let dt = super::ir_scalar(ds);
                    let out = if st == dt {
                        s
                    } else if st.bytes() == dt.bytes() {
                        self.b.cast(CastOp::Bitcast, dt, s)
                    } else {
                        let slot = self.slot(dst_lay.size, src_lay.align.max(dst_lay.align))?;
                        self.store(Place::Mem(slot, None), values[0].0, src_ty)?;
                        return self.read(Place::Mem(slot, None), ret_ty).map(Some);
                    };
                    return Ok(Some(V::Scalar(out)));
                }
                let slot = self.slot(dst_lay.size, src_lay.align.max(dst_lay.align))?;
                self.store(Place::Mem(slot, None), values[0].0, src_ty)?;
                return self.read(Place::Mem(slot, None), ret_ty).map(Some);
            }
        }
        if (path.starts_with("core::core_arch::x86::") || path.starts_with("core::arch::x86"))
            && let Some(val) = self.try_lower_x86_sse2(&name, values, ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if (path == "core::ptr::eq" || path == "core::ptr::::eq")
            && values.len() == 2
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.tys.kind(values[1].1).is_ptr()
        {
            let llay = self.lay(values[0].1)?;
            let rlay = self.lay(values[1].1)?;
            match (llay.repr, rlay.repr) {
                (Repr::Scalar(_), Repr::Scalar(_)) => {
                    let a = self.scalar(values[0].0, values[0].1)?;
                    let b = self.scalar(values[1].0, values[1].1)?;
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, a, b))));
                }
                (Repr::Pair(_, _), Repr::Pair(_, _)) => {
                    let (a0, a1) = self.pair(values[0].0, values[0].1)?;
                    let (b0, b1) = self.pair(values[1].0, values[1].1)?;
                    let eq0 = self.b.icmp(IntCC::Eq, a0, b0);
                    let eq1 = self.b.icmp(IntCC::Eq, a1, b1);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Band, eq0, eq1))));
                }
                _ => {}
            }
        }
        if path == "core::array::from_fn" && values.len() == 1 && self.world.tys.kind(ret_ty) == K::Array {
            let cb_ty = values[0].1;
            let cb_k = self.world.tys.kind(cb_ty);
            if matches!(cb_k, K::Closure | K::FnPtr | K::FnDef) {
                let elem_ty = self.world.tys.inner(ret_ty);
                let count = self.world.tys.b(ret_ty) as u64;
                let arr_lay = self.lay(ret_ty)?;
                let elem_lay = self.lay(elem_ty)?;
                let arr_slot = self.slot(arr_lay.size.max(1), arr_lay.align)?;
                let cb_place = self.spill(values[0].0, cb_ty)?;
                if count > 0 {
                    let idx_var = self.b.declare_var(Type::I64);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let cnt_v = self.b.iconst(Type::I64, count as u128);
                    self.b.def_var(idx_var, zero64);
                    let loop_bb = self.b.create_block();
                    let body_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.jump(loop_bb, &[]);
                    self.b.switch_to_block(loop_bb);
                    let idx = self.b.use_var(idx_var);
                    let more = self.b.icmp(IntCC::Ult, idx, cnt_v);
                    self.b.brif(more, body_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(body_bb);
                    let idx_arg = (V::Scalar(idx), Tys::USIZE);
                    let elem_v = match cb_k {
                        K::Closure => self.call_closure_place(cb_place, cb_ty, &[idx_arg], expr)?,
                        K::FnPtr => {
                            let fv = self.read(cb_place, cb_ty)?;
                            self.call_fn_ptr_values(fv, cb_ty, &[idx_arg], elem_ty, expr)?
                        }
                        K::FnDef => {
                            let fdef = self.world.tys.a(cb_ty);
                            let fargs = self.world.tys.args_small(cb_ty);
                            if let Some(v) = self.try_lower_std_call(fdef, &[idx_arg], elem_ty, expr)? {
                                v
                            } else {
                                let fargs_ty = self.world.tys.tuple(&fargs);
                                let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                self.call_args(&abi, &[idx_arg], elem_ty)?
                            }
                        }
                        _ => unreachable!(),
                    };
                    if !self.dead() {
                        if elem_lay.size > 0 {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, idx, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            let dst = self.b.binary(BinaryOp::Iadd, arr_slot, off_p);
                            self.store(Place::Mem(dst, None), elem_v, elem_ty)?;
                        }
                        let one64 = self.b.iconst(Type::I64, 1);
                        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one64);
                        self.b.def_var(idx_var, next_idx);
                        self.b.jump(loop_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                }
                if self.needs_drop(cb_ty)? {
                    let cb_addr = self.place_addr(cb_place, cb_ty, expr)?;
                    self.drop_glue(cb_addr, cb_ty, None)?;
                }
                return self.canonical_owned(arr_slot, ret_ty).map(Some);
            }
        }
        if (path == "core::ptr::null" || path == "core::ptr::null_mut") && values.is_empty() && self.world.tys.kind(ret_ty).is_ptr() {
            return Ok(Some(V::Scalar(self.b.iconst(Type::Ptr, 0))));
        }
        if matches!(path.as_str(), "core::ptr::copy_nonoverlapping" | "core::ptr::copy")
            && values.len() == 3
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.tys.kind(values[1].1).is_ptr()
            && values[2].1 == Tys::USIZE
            && ret_ty == Tys::UNIT
        {
            let elem_ty = self.world.tys.inner(values[0].1);
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size > 0 {
                let src = self.scalar(values[0].0, values[0].1)?;
                let dst = self.scalar(values[1].0, values[1].1)?;
                let count = self.scalar(values[2].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let non_empty = self.b.icmp(IntCC::Ne, count, zero);
                let cp_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(non_empty, cp_bb, &[], done_bb, &[]);
                self.b.switch_to_block(cp_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, count, es);
                if path == "core::ptr::copy_nonoverlapping" {
                    self.b.memcpy(dst, src, bytes);
                } else {
                    let memmove = self.ctx.get_or_declare_func(
                        self.module,
                        "memmove",
                        Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    self.b.call(memmove, &[dst, src, bytes], &[Type::Ptr]);
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(Some(V::Zst));
        }
        if matches!(
            path.as_str(),
            "core::slice::raw::from_raw_parts"
                | "core::slice::raw::from_raw_parts_mut"
                | "core::slice::from_raw_parts"
                | "core::slice::from_raw_parts_mut"
        ) && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ptr()
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            let len = self.scalar(values[1].0, Tys::USIZE)?;
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "from_raw_parts"
            && values.len() == 3
            && self.world.tys.kind(values[0].1).is_ptr()
            && values[1].1 == Tys::USIZE
            && values[2].1 == Tys::USIZE
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(ret_ty)?
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            let len = self.scalar(values[1].0, Tys::USIZE)?;
            let cap = self.scalar(values[2].0, Tys::USIZE)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            self.b.store(MemFlags::aligned(8), ptr, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), len, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "try_from"
            && values.len() == 1
            && let Some(val) = self.try_lower_slice_try_into_array(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if ((name == "into_raw" && self.world.tys.kind(ret_ty).is_ptr())
            || (name == "leak" && matches!(self.world.tys.kind(ret_ty), K::Ref | K::RefMut)))
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "alloc::boxed::Box"
        {
            return Ok(Some(values[0].0));
        }
        if name == "from_raw"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::boxed::Box"
        {
            return Ok(Some(values[0].0));
        }
        if name == "into_raw"
            && values.len() == 1
            && self.world.tys.kind(ret_ty).is_ptr()
            && let Some(ra) = self.rc_arc_layout(values[0].1)?
            && ra.slice_elem_ty.is_none()
        {
            let p = self.scalar(values[0].0, values[0].1)?;
            return Ok(Some(V::Scalar(self.ptr_add(p, ra.data_off))));
        }
        if name == "from_raw"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ptr()
            && let Some(ra) = self.rc_arc_layout(ret_ty)?
            && ra.slice_elem_ty.is_none()
        {
            let p = self.scalar(values[0].0, values[0].1)?;
            let off = self.b.iconst(Type::Ptr, ra.data_off as u128);
            return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Isub, p, off))));
        }
        if name == "panicking"
            && values.is_empty()
            && ret_ty == Tys::BOOL
            && matches!(path.as_str(), "std::thread::functions::panicking" | "std::thread::panicking")
        {
            return Ok(Some(V::Scalar(self.emit_panicking_flag(expr)?)));
        }
        if matches!(path.as_str(), "core::ptr::from_ref" | "core::ptr::from_mut")
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ptr()
        {
            return Ok(Some(values[0].0));
        }
        if path == "core::ptr::write_bytes"
            && values.len() == 3
            && self.world.tys.kind(values[0].1).is_ptr()
            && values[1].1 == Tys::U8
            && values[2].1 == Tys::USIZE
            && ret_ty == Tys::UNIT
        {
            let elem_ty = self.world.tys.inner(values[0].1);
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size > 0 {
                let dst = self.scalar(values[0].0, values[0].1)?;
                let byte = self.scalar(values[1].0, Tys::U8)?;
                let cnt = self.scalar(values[2].0, Tys::USIZE)?;
                let nbytes = if elem_lay.size == 1 {
                    cnt
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    self.b.binary(BinaryOp::Imul, cnt, es)
                };
                self.b.memset(dst, byte, nbytes);
            }
            return Ok(Some(V::Zst));
        }
        if (path == "core::ptr::write_volatile" || path == "core::ptr::write")
            && values.len() == 2
            && (self.world.tys.kind(values[0].1).is_ptr() || self.world.tys.kind(values[0].1).is_ref())
            && ret_ty == Tys::UNIT
        {
            let dst = self.scalar(values[0].0, values[0].1)?;
            self.store(Place::Mem(dst, None), values[1].0, values[1].1)?;
            return Ok(Some(V::Zst));
        }
        if name == "from_ptr"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Adt
            && self
                .world
                .path(self.world.tys.a(self.world.tys.inner(ret_ty)))
                .starts_with("core::sync::atomic::")
        {
            return Ok(Some(values[0].0));
        }
        if name == "from_ptr"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(ret_ty))) == "core::ffi::c_str::CStr"
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            let strlen_sig = Signature::new(&[Type::Ptr], &[Type::I64]);
            let strlen_fn = self
                .ctx
                .get_or_declare_func(self.module, "strlen", strlen_sig, Linkage::Import, Visibility::Default);
            let len = self.b.call(strlen_fn, &[ptr], &[Type::I64])[0];
            let one64 = self.b.iconst(Type::I64, 1);
            let len_nul = self.b.binary(BinaryOp::Iadd, len, one64);
            return Ok(Some(V::Pair(ptr, len_nul)));
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))) == "alloc::ffi::c_str::CString"
            && let Some(v) = self.try_lower_cstring_new(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if !self.world.exported
            && path == "core::any::TypeId::of"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::any::TypeId"
        {
            let cargs = self.node_args(expr);
            if !cargs.is_none() && !self.world.tys.args_of(cargs).is_empty() {
                let target_ty = self.world.tys.args_of(cargs)[0];
                let (lo, hi) = self.type_id_u128(target_ty);
                let lop = self.b.iconst(Type::Ptr, lo as u128);
                let hip = self.b.iconst(Type::Ptr, hi as u128);
                return Ok(Some(V::Pair(lop, hip)));
            }
        }
        if matches!(
            path.as_str(),
            "core::slice::raw::from_ref" | "core::slice::from_ref" | "core::slice::raw::from_mut" | "core::slice::from_mut"
        ) && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            let one = self.b.iconst(Type::I64, 1);
            return Ok(Some(V::Pair(ptr, one)));
        }
        if path == "core::mem::drop" && values.len() == 1 && ret_ty == Tys::UNIT {
            let (val, vty) = values[0];
            if self.needs_drop(vty)? {
                let place = self.spill(val, vty)?;
                let addr = self.place_addr(place, vty, expr)?;
                let pad = self.cleanup_pad()?;
                self.drop_glue(addr, vty, pad)?;
            }
            return Ok(Some(V::Zst));
        }
        if path == "core::mem::forget" && values.len() == 1 && ret_ty == Tys::UNIT {
            return Ok(Some(V::Zst));
        }
        if path == "core::mem::replace" && values.len() == 2 && self.world.tys.kind(values[0].1) == K::RefMut {
            let dest_ptr = self.scalar(values[0].0, values[0].1)?;
            let old = self.read(Place::Mem(dest_ptr, None), ret_ty)?;
            let old_place = self.spill(old, ret_ty)?;
            self.store(Place::Mem(dest_ptr, None), values[1].0, values[1].1)?;
            return self.read(old_place, ret_ty).map(Some);
        }
        if path == "core::mem::swap"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && ret_ty == Tys::UNIT
        {
            let elem_ty = self.world.tys.inner(values[0].1);
            let a_ptr = self.scalar(values[0].0, values[0].1)?;
            let b_ptr = self.scalar(values[1].0, values[1].1)?;
            let lay = self.lay(elem_ty)?;
            if lay.size > 0 {
                let tmp = self.slot(lay.size, lay.align)?;
                let sz = self.b.iconst(Type::I64, lay.size as u128);
                self.b.memcpy(tmp, a_ptr, sz);
                self.b.memcpy(a_ptr, b_ptr, sz);
                self.b.memcpy(b_ptr, tmp, sz);
            }
            return Ok(Some(V::Zst));
        }
        if path == "core::mem::take"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::RefMut
            && let Some(default_trait) = self.world.path_def("core::default::Default")
            && let Some(default_def) = self.world.trait_method(default_trait, "default")
        {
            let dest_ptr = self.scalar(values[0].0, values[0].1)?;
            let old = self.read(Place::Mem(dest_ptr, None), ret_ty)?;
            let old_place = self.spill(old, ret_ty)?;
            let def_val = self.lower_default_value(ret_ty, default_def, expr)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            self.store(Place::Mem(dest_ptr, None), def_val, ret_ty)?;
            return self.read(old_place, ret_ty).map(Some);
        }
        if (path == "core::mem::size_of" || path == "core::mem::align_of") && values.is_empty() && ret_ty == Tys::USIZE {
            let callee = self.src.children(expr)[0];
            let cargs = self.node_args(callee);
            if !cargs.is_none() && self.world.tys.args_of(cargs).len() == 1 {
                let t = self.world.tys.arg(cargs, 0);
                let lay = self.lay(t)?;
                let v = if path.ends_with("size_of") { lay.size } else { lay.align as u64 };
                return Ok(Some(V::Scalar(self.b.iconst(Type::I64, v as u128))));
            }
        }
        if path == "core::mem::zeroed" && values.is_empty() {
            return self.lower_zero_value(ret_ty).map(Some);
        }
        if path.starts_with("core::mem::maybe_uninit::") {
            match name.as_str() {
                "uninit" | "zeroed" if values.is_empty() => {
                    return self.lower_zero_value(ret_ty).map(Some);
                }
                "new" if values.len() == 1 => {
                    let place = self.spill(values[0].0, values[0].1)?;
                    let addr = self.place_addr(place, values[0].1, expr)?;
                    return self.read(Place::Mem(addr, None), ret_ty).map(Some);
                }
                "as_ptr" | "as_mut_ptr" | "assume_init_ref" | "assume_init_mut"
                    if values.len() == 1
                        && self.world.tys.kind(values[0].1).is_ref()
                        && (self.world.tys.kind(ret_ty).is_ptr() || self.world.tys.kind(ret_ty).is_ref()) =>
                {
                    return Ok(Some(values[0].0));
                }
                "assume_init" if values.len() == 1 => {
                    let place = self.spill(values[0].0, values[0].1)?;
                    let addr = self.place_addr(place, values[0].1, expr)?;
                    return self.read(Place::Mem(addr, None), ret_ty).map(Some);
                }
                "write" if values.len() == 2 && self.world.tys.kind(values[0].1) == K::RefMut => {
                    let addr = self.scalar(values[0].0, values[0].1)?;
                    self.store(Place::Mem(addr, None), values[1].0, values[1].1)?;
                    return Ok(Some(V::Scalar(addr)));
                }
                _ => {}
            }
        }
        if name == "from_raw_fd"
            && values.len() == 1
            && values[0].1 == Tys::I32
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(ret_ty), "std::fs::File")
            && self.lay(ret_ty)?.size == 4
        {
            let fd = self.scalar(values[0].0, Tys::I32)?;
            let lay = self.lay(ret_ty)?;
            return match lay.repr {
                Repr::Scalar(_) => Ok(Some(V::Scalar(fd))),
                _ => {
                    let addr = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), fd, addr, 0);
                    self.read(Place::Mem(addr, None), ret_ty).map(Some)
                }
            };
        }
        if (path == "core::cmp::min" || path == "core::cmp::max")
            && values.len() == 2
            && values[0].1 == values[1].1
            && values[0].1 == ret_ty
        {
            let k = self.world.tys.kind(ret_ty);
            if (k.is_int() && !matches!(k, K::I128 | K::U128)) || matches!(k, K::Bool | K::Char) {
                let a = self.scalar(values[0].0, ret_ty)?;
                let b = self.scalar(values[1].0, ret_ty)?;
                let is_min = path.ends_with("min");
                let cc = match (is_min, k.is_signed()) {
                    (true, true) => IntCC::Slt,
                    (true, false) => IntCC::Ult,
                    (false, true) => IntCC::Sgt,
                    (false, false) => IntCC::Ugt,
                };
                let cond = self.b.icmp(cc, a, b);
                return Ok(Some(V::Scalar(self.b.select(cond, a, b))));
            }
        }
        if name == "from"
            && values.len() == 1
            && (path.contains("convert::") || path.starts_with("alloc::"))
            && let Some(val) = self.try_lower_conversion(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if values.is_empty() && self.is_default_trait_method(def) {
            if let Some(val) = self.try_lower_default_std(ret_ty, def, expr)? {
                return Ok(Some(val));
            }
            if self.is_zero_default_ty(ret_ty) {
                return self.lower_zero_value(ret_ty).map(Some);
            }
        }
        if values.len() == 1
            && name == "clone"
            && self.world.tys.kind(values[0].1).is_ref()
            && (self.is_clone_trait_method(def) || self.world.ext.def_src.contains_key(&def))
        {
            let mut cur_v = values[0].0;
            let mut cur_t = values[0].1;
            while self.world.tys.kind(cur_t).is_ref()
                && self.world.tys.inner(cur_t) != ret_ty
                && self.world.tys.kind(self.world.tys.inner(cur_t)).is_ref()
            {
                let p = self.scalar(cur_v, cur_t)?;
                cur_t = self.world.tys.inner(cur_t);
                cur_v = self.read(Place::Mem(p, None), cur_t)?;
            }
            if self.world.tys.kind(cur_t).is_ref() && self.world.tys.inner(cur_t) == ret_ty {
                let clone_def = self
                    .world
                    .lang_def("clone")
                    .and_then(|t| self.world.trait_method(t, "clone"))
                    .unwrap_or(def);
                let ptr = self.scalar(cur_v, cur_t)?;
                if let Some(val) = self.try_lower_clone_std(ptr, ret_ty, clone_def, expr)? {
                    return Ok(Some(val));
                }
            }
        }
        if name == "fmt" && values.len() == 2 && self.world.tys.kind(values[0].1).is_ref() && self.world.tys.kind(values[1].1) == K::RefMut
        {
            if let Some(val) = self.try_lower_box_dyn_error_fmt(def, values[0], values[1], ret_ty, expr)? {
                return Ok(Some(val));
            }
            if path != "core::fmt::Display::fmt"
                && let Some(val) = self.try_lower_debug_fmt(values[0], values[1], ret_ty, 0, expr)?
            {
                return Ok(Some(val));
            }
        }
        if name == "new"
            && values.len() == 2
            && path.starts_with("core::ops::range::")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.lang_def("RangeInclusive") == Some(self.world.tys.a(ret_ty))
            && let Some(val) = self.try_lower_range_inclusive_new(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if name == "new"
            && values.len() == 1
            && path.starts_with("core::cell::")
            && self.world.tys.kind(ret_ty) == K::Adt
            && let Some(val) = self.try_lower_cell_new(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if name == "from_fn"
            && values.len() == 1
            && (path == "core::iter::sources::from_fn::from_fn" || path == "core::iter::from_fn")
            && let Some(ff) = self.iter_from_fn_offsets(ret_ty)?
            && values[0].1 == ff.fn_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let fn_ptr = self.ptr_add(slot, ff.fn_off);
            self.store(Place::Mem(fn_ptr, None), values[0].0, ff.fn_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if values.len() == 2
            && (name == "eq" || name == "ne")
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
            && let Some(val) = self.try_inline_eq(values[0], values[1], name == "ne", expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "cmp"
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::cmp::Ordering"
            && let Some(val) = self.try_inline_cmp(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "partial_cmp"
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && let Some(val) = self.try_inline_partial_cmp(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if !values.is_empty()
            && matches!(
                name.as_str(),
                "push"
                    | "pop"
                    | "reserve"
                    | "reserve_exact"
                    | "extend_from_slice"
                    | "extend"
                    | "push_str"
                    | "add"
                    | "add_assign"
                    | "arg"
                    | "args"
                    | "env"
                    | "envs"
                    | "current_dir"
                    | "stdin"
                    | "stdout"
                    | "stderr"
                    | "open"
                    | "create"
                    | "get_key_value"
                    | "into_values"
                    | "into_keys"
                    | "write_all"
                    | "flush"
                    | "as_bytes"
                    | "as_mut_vec"
                    | "send"
                    | "recv"
                    | "count"
                    | "by_ref"
                    | "make_mut"
                    | "as_slice"
                    | "char_indices"
                    | "as_chunks"
                    | "write_all_at"
                    | "size_hint"
                    | "clear"
                    | "truncate"
                    | "set_len"
                    | "resize"
                    | "fill"
                    | "copy_from_slice"
                    | "strip_prefix"
                    | "strip_suffix"
                    | "trim_start_matches"
                    | "trim_end_matches"
                    | "lines"
                    | "split_once"
                    | "to_string"
                    | "to_owned"
                    | "to_vec"
                    | "borrow"
                    | "borrow_mut"
                    | "try_borrow"
                    | "try_borrow_mut"
                    | "chunks_mut"
                    | "chars"
                    | "flat_map"
                    | "offset_from"
                    | "get_or_insert"
                    | "get_or_insert_with"
                    | "try_lock"
                    | "wait"
                    | "get_or_init"
                    | "parse"
                    | "deref"
                    | "deref_mut"
                    | "iter"
                    | "iter_mut"
                    | "into_iter"
                    | "enumerate"
                    | "zip"
                    | "skip"
                    | "filter"
                    | "take"
                    | "copied"
                    | "split"
                    | "split_whitespace"
                    | "bytes"
                    | "into_owned"
                    | "entry"
                    | "or_insert"
                    | "or_default"
                    | "key"
                    | "into_mut"
                    | "into_key"
                    | "rev"
                    | "display"
                    | "ln"
                    | "exp"
                    | "sqrt"
                    | "round"
                    | "floor"
                    | "ceil"
                    | "powi"
                    | "powf"
                    | "abs"
                    | "to_bits"
                    | "is_nan"
                    | "is_finite"
                    | "is_infinite"
                    | "total_cmp"
                    | "trim"
                    | "trim_start"
                    | "trim_end"
                    | "is_char_boundary"
                    | "repeat"
                    | "checked_add"
                    | "checked_sub"
                    | "checked_mul"
                    | "checked_div"
                    | "checked_neg"
                    | "pow"
                    | "rem_euclid"
                    | "copysign"
                    | "checked_shl"
                    | "checked_shr"
                    | "saturating_mul"
                    | "next_power_of_two"
                    | "next_multiple_of"
                    | "abs_diff"
                    | "wrapping_div"
                    | "wrapping_rem"
                    | "mul_add"
                    | "trunc"
                    | "round_ties_even"
                    | "is_sign_negative"
                    | "is_sign_positive"
                    | "unsigned_abs"
                    | "is_alphabetic"
                    | "floor_char_boundary"
                    | "ceil_char_boundary"
                    | "escape_debug"
                    | "escape_default"
                    | "is_ascii_hexdigit"
                    | "to_digit"
                    | "len_utf8"
                    | "is_whitespace"
                    | "to_ascii_lowercase"
                    | "eq_ignore_ascii_case"
                    | "split_at_checked"
                    | "div_ceil"
                    | "is_multiple_of"
                    | "is_ascii_alphanumeric"
                    | "is_alphanumeric"
                    | "is_ascii_alphabetic"
                    | "is_ascii"
                    | "is_ascii_digit"
                    | "is_ascii_whitespace"
                    | "as_secs"
                    | "subsec_nanos"
                    | "as_millis"
                    | "as_os_str"
                    | "as_raw_fd"
                    | "into_raw_fd"
                    | "dev"
                    | "mtime"
                    | "mtime_nsec"
                    | "is_ascii_graphic"
                    | "wrapping_add_signed"
                    | "checked_rem"
                    | "wrapping_pow"
                    | "is_digit"
                    | "encode_utf8"
                    | "as_nanos"
                    | "as_secs_f64"
                    | "exists"
                    | "read_dir"
                    | "read_link"
                    | "canonicalize"
                    | "to_string_lossy"
                    | "append"
                    | "create_new"
                    | "is_dir"
                    | "is_file"
                    | "is_symlink"
                    | "ino"
                    | "success"
                    | "signal"
                    | "code"
                    | "id"
                    | "process_group"
                    | "chain"
                    | "next"
                    | "next_back"
                    | "first"
                    | "first_mut"
                    | "first_key_value"
                    | "last"
                    | "last_mut"
                    | "last_key_value"
                    | "get"
                    | "get_mut"
                    | "get_unchecked"
                    | "get_unchecked_mut"
                    | "set"
                    | "contains"
                    | "then"
                    | "then_some"
                    | "then_with"
                    | "flatten"
                    | "as_ptr"
                    | "as_mut_ptr"
                    | "assume_init"
                    | "assume_init_ref"
                    | "assume_init_mut"
                    | "write"
                    | "sort"
                    | "sort_unstable"
                    | "reverse"
                    | "range"
                    | "range_mut"
                    | "remove"
                    | "as_ref"
                    | "as_mut"
                    | "as_deref"
                    | "unwrap"
                    | "expect"
                    | "ok"
                    | "err"
                    | "ok_or"
                    | "unwrap_or"
                    | "map"
                    | "map_or"
                    | "map_or_else"
                    | "map_err"
                    | "and_then"
                    | "or_else"
                    | "unwrap_or_else"
                    | "ok_or_else"
                    | "read"
                    | "lock"
                    | "into_inner"
                    | "insert"
                    | "contains_key"
                    | "lt"
                    | "le"
                    | "gt"
                    | "ge"
                    | "max"
                    | "min"
                    | "clamp"
                    | "clone_from"
                    | "peekable"
                    | "peek_mut"
                    | "chunks"
                    | "rotate_right"
                    | "rotate_left"
                    | "copy_within"
                    | "join"
                    | "spawn"
                    | "spawn_scoped"
                    | "stack_size"
                    | "notify_one"
                    | "notify_all"
                    | "load"
                    | "store"
                    | "fetch_add"
                    | "fetch_sub"
                    | "fetch_and"
                    | "fetch_or"
                    | "fetch_xor"
                    | "fetch_min"
                    | "fetch_max"
                    | "compare_exchange"
                    | "compare_exchange_weak"
                    | "build_hasher"
                    | "len"
                    | "is_empty"
                    | "collect"
                    | "drain"
                    | "swap"
                    | "binary_search"
                    | "split_first"
                    | "split_first_mut"
                    | "split_last"
                    | "split_last_mut"
                    | "write_fmt"
                    | "rposition"
                    | "peek"
                    | "hash"
                    | "is_some"
                    | "is_none"
                    | "is_some_and"
                    | "cloned"
                    | "split_inclusive"
                    | "rsplit"
                    | "rsplitn"
                    | "match_indices"
                    | "trim_matches"
                    | "starts_with"
                    | "ends_with"
                    | "push_back"
                    | "push_front"
                    | "pop_front"
                    | "pop_back"
                    | "front"
                    | "front_mut"
                    | "back"
                    | "back_mut"
                    | "index"
                    | "index_mut"
                    | "swap_remove"
                    | "dedup"
                    | "dedup_by"
                    | "dedup_by_key"
                    | "resize_with"
                    | "split_off"
                    | "splice"
                    | "windows"
                    | "chunks_exact"
                    | "chunks_exact_mut"
                    | "remainder"
                    | "into_remainder"
                    | "keys"
                    | "values"
                    | "values_mut"
                    | "hash_one"
                    | "all"
                    | "nth"
                    | "rsplit_once"
                    | "rfind"
                    | "or_insert_with"
                    | "or_insert_with_key"
                    | "and_modify"
                    | "is_sorted"
                    | "is_sorted_by_key"
                    | "select_nth_unstable"
                    | "replacen"
                    | "splitn"
                    | "step_by"
                    | "split_at"
                    | "as_micros"
                    | "as_secs_f32"
                    | "subsec_millis"
                    | "subsec_micros"
                    | "shrink_to"
                    | "as_path"
                    | "ancestors"
                    | "with_file_name"
                    | "to_os_string"
                    | "env_remove"
                    | "permissions"
                    | "mode"
                    | "size"
                    | "ctime"
                    | "ctime_nsec"
                    | "nlink"
                    | "atime"
                    | "atime_nsec"
                    | "uid"
                    | "gid"
                    | "set_modified"
                    | "raw_os_error"
                    | "get_ref"
                    | "read_until"
                    | "read_to_end"
                    | "read_exact"
                    | "pop_first"
                    | "pop_last"
                    | "from_bits"
                    | "is_ascii_lowercase"
                    | "is_ascii_uppercase"
                    | "to_ascii_uppercase"
                    | "read_volatile"
                    | "extend_from_within"
                    | "replace_range"
                    | "insert_str"
                    | "concat"
                    | "align_to"
                    | "position"
                    | "file"
                    | "line"
                    | "location"
                    | "payload"
                    | "matches"
                    | "mul"
                    | "div"
                    | "write_i64"
                    | "write_u64"
                    | "write_usize"
                    | "write_u32"
                    | "write_i32"
                    | "write_u16"
                    | "write_i16"
                    | "write_u8"
                    | "write_i8"
                    | "write_u128"
                    | "write_i128"
                    | "write_isize"
                    | "read_line"
                    | "finish"
                    | "alloc"
                    | "alloc_zeroed"
                    | "dealloc"
                    | "realloc"
                    | "options"
                    | "column"
                    | "split_at_mut"
                    | "as_flattened"
                    | "as_flattened_mut"
                    | "into_boxed_slice"
                    | "replace"
                    | "write_volatile"
                    | "next_if"
                    | "call_once"
                    | "retain"
                    | "downcast_ref"
                    | "type_id"
                    | "with_extension"
                    | "try_into"
                    | "cmp"
                    | "eq"
                    | "clone"
                    | "is_completed"
                    | "wait_timeout"
                    | "to_mut"
                    | "split_terminator"
                    | "into_string"
                    | "into_vec"
                    | "valid_up_to"
                    | "error_len"
            )
            && let Some(v) = self.try_lower_std_method(def, values, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_iter_fmt_call(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_sync_or_map_call(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        Ok(None)
    }

    pub(super) fn try_lower_vec_from_elem(&mut self, elem: V, elem_ty: Ty, count: V, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some((ptr_off, cap_off, len_off, vec_elem)) = self.vec_field_offsets(ret_ty)? else {
            return Ok(None);
        };
        let elem_lay = self.lay(vec_elem)?;
        let is_copy = self.is_bitwise_copy(vec_elem);
        let clone_method = if !is_copy {
            self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
        } else {
            None
        };
        if !is_copy && clone_method.is_none() {
            return Ok(None);
        }
        let alloc_fn = if elem_lay.size > 0 {
            match self.alloc_import("__rust_alloc") {
                Some(f) => Some(f),
                None => return Ok(None),
            }
        } else {
            None
        };
        let n = self.scalar(count, Tys::USIZE)?;
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size, lay.align)?;
        let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
        if elem_lay.size == 0 {
            self.b.store(MemFlags::aligned(8), n, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        let alloc_fn = alloc_fn.expect("alloc_fn");
        let elem_place = self.spill(elem, elem_ty)?;
        let elem_src = self.place_addr(elem_place, elem_ty, expr)?;
        let non_zero = self.b.icmp(IntCC::Ne, n, zero);
        let fill_bb = self.b.create_block();
        let zero_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(non_zero, fill_bb, &[], zero_bb, &[]);
        self.b.switch_to_block(zero_bb);
        if self.needs_drop(elem_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(elem_src, elem_ty, pad)?;
        }
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(fill_bb);
        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
        let bytes = self.b.binary(BinaryOp::Imul, n, es);
        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
        let dst_ptr = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
        if elem_lay.size == 1 && is_copy {
            let byte = self.b.load(Type::I8, MemFlags::aligned(1), elem_src, 0);
            self.b.memset(dst_ptr, byte, bytes);
        } else {
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero);
            let head = self.b.create_block();
            let body = self.b.create_block();
            let after = self.b.create_block();
            self.b.jump(head, &[]);
            self.b.switch_to_block(head);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, n);
            self.b.brif(more, body, &[], after, &[]);
            self.b.switch_to_block(body);
            let off = self.b.binary(BinaryOp::Imul, idx, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let d_el = self.b.binary(BinaryOp::Iadd, dst_ptr, off_p);
            if is_copy {
                self.b.memcpy(d_el, elem_src, es);
            } else {
                let clone_def = clone_method.expect("clone_def");
                let cloned = self.lower_clone_value(elem_src, vec_elem, clone_def, expr)?;
                if !self.dead() {
                    self.store(Place::Mem(d_el, None), cloned, vec_elem)?;
                }
            }
            if !self.dead() {
                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next);
                self.b.jump(head, &[]);
            }
            self.b.switch_to_block(after);
            if !is_copy && self.needs_drop(elem_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(elem_src, elem_ty, pad)?;
            }
        }
        self.b.store(MemFlags::aligned(8), dst_ptr, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), n, slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), n, slot, len_off as i32);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    pub(super) fn try_lower_slice_try_into_array(&mut self, val: V, src_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if !self.world.tys.kind(src_ty).is_ref() {
            return Ok(None);
        }
        let src_inner = self.world.tys.inner(src_ty);
        if self.world.tys.kind(src_inner) != K::Slice {
            return Ok(None);
        }
        let elem_ty = self.world.tys.inner(src_inner);
        if !self.is_bitwise_copy(elem_ty) {
            return Ok(None);
        }
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let rargs = self.world.tys.args_of(ret_ty);
        if rargs.len() != 2 {
            return Ok(None);
        }
        let ok_ty = rargs[0];
        let err_ty = rargs[1];
        let (ok_is_ref, arr_ty) = if self.world.tys.kind(ok_ty).is_ref() {
            (true, self.world.tys.inner(ok_ty))
        } else {
            (false, ok_ty)
        };
        if self.world.tys.kind(arr_ty) != K::Array || self.world.tys.inner(arr_ty) != elem_ty {
            return Ok(None);
        }
        if self.lay(err_ty)?.size != 0 {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let n = self.world.tys.b(arr_ty) as u64;
        let (ptr, len) = self.pair(val, src_ty)?;
        let n_v = self.b.iconst(Type::I64, n as u128);
        let eq = self.b.icmp(IntCC::Eq, len, n_v);
        let dest = self.dest(ret_ty)?;
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(eq, ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let arr_val = if ok_is_ref {
            V::Scalar(ptr)
        } else {
            let arr_lay = self.lay(ok_ty)?;
            if arr_lay.size == 0 {
                V::Zst
            } else {
                let arr_slot = self.slot(arr_lay.size, arr_lay.align)?;
                let sz_v = self.b.iconst(Type::I64, arr_lay.size as u128);
                self.b.memcpy(arr_slot, ptr, sz_v);
                self.canonical_owned(arr_slot, ok_ty)?
            }
        };
        let ov = self.construct(ret_ty, ok_v, &[arr_val])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let ev = self.construct(ret_ty, err_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(join);
        let _ = expr;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_conversion(&mut self, val: V, src_ty: Ty, dst_ty: Ty, expr: u32) -> R<Option<V>> {
        let src_ty = self.world.normalize_deep(src_ty);
        let dst_ty = self.world.normalize_deep(dst_ty);
        if src_ty == dst_ty {
            return Ok(Some(val));
        }
        if self.world.tys.kind(dst_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(dst_ty)) == "alloc::borrow::Cow"
            && let Some(&cow_inner) = self.world.tys.args_of(dst_ty).last()
        {
            let cow_def = self.world.tys.a(dst_ty);
            if self.world.tys.kind(src_ty) == K::Ref
                && self.world.tys.inner(src_ty) == cow_inner
                && let Some(bor_v) = self.adt_variant_by_name(cow_def, "Borrowed")
            {
                return self.construct(dst_ty, bor_v, &[val]).map(Some);
            }
            if let Some(own_v) = self.adt_variant_by_name(cow_def, "Owned") {
                let (_, ftys) = self.field_layout(dst_ty, own_v)?;
                if ftys.len() == 1 && self.world.normalize_deep(ftys[0]) == src_ty {
                    return self.construct(dst_ty, own_v, &[val]).map(Some);
                }
            }
        }
        if self.world.tys.kind(src_ty) == K::Array
            && let Some((map_off, _, bt)) = self.btree_set_layout(dst_ty)?
            && self.world.tys.inner(src_ty) == bt.k_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(empty_set) = self.try_lower_btree_default(dst_ty, expr)?
        {
            let n = self.world.tys.b(src_ty) as u64;
            let elem_lay = self.lay(bt.k_ty)?;
            let set_place = self.spill(empty_set, dst_ty)?;
            let set_addr = self.place_addr(set_place, dst_ty, expr)?;
            let map_ptr = self.ptr_add(set_addr, map_off);
            let arr_place = self.spill(val, src_ty)?;
            let arr_addr = self.place_addr(arr_place, src_ty, expr)?;
            let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
            for i in 0..n {
                let elem_ptr = self.ptr_add(arr_addr, i * elem_lay.size);
                let elem_v = self.read(Place::Mem(elem_ptr, None), bt.k_ty)?;
                let Some(_) = self.emit_btree_insert(map_ptr, &bt, elem_v, V::Zst, opt_v_ty, expr)? else {
                    return Ok(None);
                };
            }
            return self.read(set_place, dst_ty).map(Some);
        }
        if let Some(v) = self.try_lower_rc_arc_from(val, src_ty, dst_ty, expr)? {
            return Ok(Some(v));
        }
        if self.world.tys.kind(src_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(src_ty)) == "core::num::nonzero::NonZero"
            && self.world.tys.args_of(src_ty) == [dst_ty]
        {
            return Ok(Some(val));
        }
        if self.world.tys.kind(src_ty) == K::Array
            && let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(dst_ty)?
            && self.world.tys.inner(src_ty) == elem_ty
        {
            let n = self.world.tys.b(src_ty) as u64;
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(dst_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let n_v = self.b.iconst(Type::I64, n as u128);
            if n == 0 || elem_lay.size == 0 {
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                let cap_v = if elem_lay.size == 0 {
                    self.b.iconst(Type::I64, usize::MAX as u128)
                } else {
                    zero64
                };
                self.b.store(MemFlags::aligned(8), zero64, slot, head_off as i32);
                self.b.store(MemFlags::aligned(8), n_v, slot, len_off as i32);
                self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), cap_v, slot, cap_off as i32);
                return self.canonical_owned(slot, dst_ty).map(Some);
            }
            if let Some(alloc_fn) = self.alloc_import("__rust_alloc") {
                let cap = n.next_power_of_two().max(4);
                let cap_v = self.b.iconst(Type::I64, cap as u128);
                let bytes = self.b.iconst(Type::I64, (cap * elem_lay.size) as u128);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let buf = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                let ap = self.spill(val, src_ty)?;
                let aa = self.place_addr(ap, src_ty, expr)?;
                let copy_b = self.b.iconst(Type::I64, (n * elem_lay.size) as u128);
                self.b.memcpy(buf, aa, copy_b);
                self.b.store(MemFlags::aligned(8), zero64, slot, head_off as i32);
                self.b.store(MemFlags::aligned(8), n_v, slot, len_off as i32);
                self.b.store(MemFlags::aligned(8), buf, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), cap_v, slot, cap_off as i32);
                return self.canonical_owned(slot, dst_ty).map(Some);
            }
        }
        let sk = self.world.tys.kind(src_ty);
        let dk = self.world.tys.kind(dst_ty);
        if sk.is_int() && dk.is_int() && !matches!(sk, K::I128 | K::U128) && !matches!(dk, K::I128 | K::U128) {
            let s = self.scalar(val, src_ty)?;
            let slay = self.lay(src_ty)?;
            let dlay = self.lay(dst_ty)?;
            let dt = match dlay.size {
                1 => Type::I8,
                2 => Type::I16,
                4 => Type::I32,
                8 => Type::I64,
                _ => return Ok(None),
            };
            if slay.size < dlay.size {
                let op = if sk.is_signed() { CastOp::Sext } else { CastOp::Zext };
                return Ok(Some(V::Scalar(self.b.cast(op, dt, s))));
            }
            if slay.size == dlay.size && sk.is_signed() == dk.is_signed() {
                return Ok(Some(V::Scalar(s)));
            }
        }
        if sk == K::Bool && dk.is_int() && !matches!(dk, K::I128 | K::U128) {
            let s = self.scalar(val, src_ty)?;
            if let Repr::Scalar(sc) = self.lay(dst_ty)?.repr {
                let it = crate::lower::ir_scalar(sc);
                let out = if it == Type::I8 { s } else { self.b.cast(CastOp::Zext, it, s) };
                return Ok(Some(V::Scalar(out)));
            }
        }
        if sk == K::U8 && dst_ty == Tys::CHAR {
            let s = self.scalar(val, src_ty)?;
            return Ok(Some(V::Scalar(self.b.cast(CastOp::Zext, Type::I32, s))));
        }
        if sk == K::Char && dst_ty == Tys::U32 {
            let s = self.scalar(val, src_ty)?;
            return Ok(Some(V::Scalar(s)));
        }
        if dk == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(dst_ty))
            && let Some(&box_inner) = self.world.tys.args_of(dst_ty).first()
        {
            if self.world.tys.kind(box_inner) == K::Dyn
                && let Some((principal, _)) = self.world.dyn_principal_trait(self.world.tys.a(box_inner))
                && self.world.path_small(principal) == "core::error::Error"
                && let Some(res) = self.try_lower_into_box_dyn_error(val, src_ty, dst_ty, box_inner, expr)?
            {
                return Ok(Some(res));
            }
            if box_inner == Tys::STR
                && sk.is_ref()
                && self.world.tys.inner(src_ty) == Tys::STR
                && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
            {
                let (ptr, len) = self.pair(val, src_ty)?;
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let dangling = self.b.iconst(Type::Ptr, 1);
                let is_empty = self.b.icmp(IntCC::Eq, len, zero);
                let p_var = self.b.declare_var(Type::Ptr);
                self.b.def_var(p_var, dangling);
                let alloc_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_empty, done_bb, &[], alloc_bb, &[]);
                self.b.switch_to_block(alloc_bb);
                let buf = self.b.call(alloc_fn, &[len, one], &[Type::Ptr])[0];
                self.b.memcpy(buf, ptr, len);
                self.b.def_var(p_var, buf);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Pair(self.b.use_var(p_var), len)));
            }
            if self.world.tys.kind(box_inner) == K::Slice
                && sk.is_ref()
                && self.world.tys.kind(self.world.tys.inner(src_ty)) == K::Slice
                && self.world.tys.inner(box_inner) == self.world.tys.inner(self.world.tys.inner(src_ty))
                && self.is_bitwise_copy(self.world.tys.inner(box_inner))
                && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
            {
                let elem_ty = self.world.tys.inner(box_inner);
                let elem_lay = self.lay(elem_ty)?;
                let (ptr, len) = self.pair(val, src_ty)?;
                let zero = self.b.iconst(Type::I64, 0);
                let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                let p_var = self.b.declare_var(Type::Ptr);
                self.b.def_var(p_var, dangling);
                if elem_lay.size > 0 {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let bytes = self.b.binary(BinaryOp::Imul, len, es);
                    let is_empty = self.b.icmp(IntCC::Eq, bytes, zero);
                    let alloc_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(is_empty, done_bb, &[], alloc_bb, &[]);
                    self.b.switch_to_block(alloc_bb);
                    let buf = self.b.call(alloc_fn, &[bytes, align_v], &[Type::Ptr])[0];
                    self.b.memcpy(buf, ptr, bytes);
                    self.b.def_var(p_var, buf);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                }
                return Ok(Some(V::Pair(self.b.use_var(p_var), len)));
            }
        }
        if dk == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(dst_ty)).as_str(),
                "std::path::PathBuf" | "std::ffi::os_str::OsString"
            )
            && let Some((ptr, len, drop_p)) = self.extract_as_bytes_arg((val, src_ty), expr)?
            && let Some(str_def) = self.world.prelude_def("String", true)
        {
            let str_ty = self.world.tys.adt(str_def, &[]);
            if let Some(sv) = self.alloc_vec_from_slice(ptr, len, str_ty, expr)? {
                self.drop_temp_arg(drop_p)?;
                let sp = self.spill(sv, str_ty)?;
                let sa = self.place_addr(sp, str_ty, expr)?;
                return self.read(Place::Mem(sa, None), dst_ty).map(Some);
            }
        }
        if sk.is_ref()
            && self.world.tys.inner(src_ty) == Tys::STR
            && dk == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(dst_ty))
        {
            let (ptr, len) = self.pair(val, src_ty)?;
            return self.alloc_vec_from_slice(ptr, len, dst_ty, expr);
        }
        if sk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(src_ty)) == K::Slice
            && dk == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(dst_ty))
        {
            let slice_elem = self.world.tys.inner(self.world.tys.inner(src_ty));
            if self.world.tys.args_of(dst_ty).first().copied() == Some(slice_elem) {
                let (ptr, len) = self.pair(val, src_ty)?;
                return self.alloc_vec_from_slice(ptr, len, dst_ty, expr);
            }
        }
        if sk == K::Array && dk == K::Adt && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(dst_ty)) {
            let arr_elem = self.world.tys.inner(src_ty);
            if self.world.tys.args_of(dst_ty).first().copied() == Some(arr_elem) && self.is_bitwise_copy(arr_elem) {
                let count = self.world.tys.b(src_ty) as u64;
                let place = self.spill(val, src_ty)?;
                let addr = self.place_addr(place, src_ty, expr)?;
                let len = self.b.iconst(Type::I64, count as u128);
                return self.alloc_vec_from_slice(addr, len, dst_ty, expr);
            }
        }
        if dk == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(dst_ty))
            && self.world.tys.args_of(dst_ty) == [src_ty]
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(dst_ty), "Some")
        {
            return self.construct(dst_ty, some_v, &[val]).map(Some);
        }
        if sk.is_ref() && dk.is_ref() {
            let si = self.world.tys.inner(src_ty);
            let di = self.world.tys.inner(dst_ty);
            if si == di {
                return Ok(Some(val));
            }
            if self.world.tys.kind(si) == K::Adt
                && self.world.lang_def("owned_box") == Some(self.world.tys.a(si))
                && let Some(&bt) = self.world.tys.args_of(si).first()
                && bt == di
            {
                let addr = self.scalar(val, src_ty)?;
                return self.read(Place::Mem(addr, None), dst_ty).map(Some);
            }
            if self.world.tys.kind(si) == K::Adt
                && self.world.path_small(self.world.tys.a(si)) == "alloc::borrow::Cow"
                && let Some((p, l, elem_ty)) = self.extract_slice_pair(val, src_ty, si)?
                && (di == Tys::STR || (self.world.tys.kind(di) == K::Slice && self.world.tys.inner(di) == elem_ty))
            {
                return Ok(Some(V::Pair(p, l)));
            }
            if matches!(self.world.tys.kind(di), K::Slice | K::Str)
                && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(si)?
            {
                let addr = self.scalar(val, src_ty)?;
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return Ok(Some(V::Pair(ptr, len)));
            }
            let di_is_path_or_osstr = self.world.tys.kind(di) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(di)).as_str(),
                    "std::path::Path" | "std::ffi::os_str::OsStr"
                );
            let si_is_pathbuf_or_osstr = self.world.tys.kind(si) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(si)).as_str(),
                    "std::path::Path" | "std::ffi::os_str::OsStr"
                );
            if (si == Tys::STR || si_is_pathbuf_or_osstr)
                && (di == Tys::STR || di_is_path_or_osstr || (self.world.tys.kind(di) == K::Slice && self.world.tys.inner(di) == Tys::U8))
            {
                let (ptr, len) = self.pair(val, src_ty)?;
                return Ok(Some(V::Pair(ptr, len)));
            }
            if di_is_path_or_osstr
                && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(si)?
                && elem_ty == Tys::U8
            {
                let addr = self.scalar(val, src_ty)?;
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return Ok(Some(V::Pair(ptr, len)));
            }
        }
        Ok(None)
    }

    pub(super) fn try_lower_std_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if values.is_empty() || !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);

        if values.len() == 1
            && name == "into_iter"
            && let Some(val) = self.try_lower_into_iter_val(values[0].0, recv_ty, ret_ty)?
        {
            return Ok(Some(val));
        }
        if values.len() == 1
            && matches!(name.as_str(), "iter" | "iter_mut")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
            && let Some(val) = self.try_lower_into_iter_val(values[0].0, recv_ty, ret_ty)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "add"
            && rk == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(recv_ty))
            && ret_ty == recv_ty
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.inner(values[1].1) == Tys::STR
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(recv_ty)?
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(place, recv_ty, expr)?;
            let (src_ptr, src_len) = self.pair(values[1].0, values[1].1)?;
            if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, src_len)? {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                let zero = self.b.iconst(Type::I64, 0);
                let non_empty = self.b.icmp(IntCC::Ne, src_len, zero);
                let copy_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(non_empty, copy_bb, &[], done_bb, &[]);
                self.b.switch_to_block(copy_bb);
                let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                let dst = self.b.binary(BinaryOp::Iadd, ptr, len_p);
                self.b.memcpy(dst, src_ptr, src_len);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                let new_len = self.b.binary(BinaryOp::Iadd, len, src_len);
                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                return self.canonical_owned(addr, ret_ty).map(Some);
            }
        }
        if values.len() == 2
            && (name == "eq" || name == "ne")
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
            && let Some(val) = self.try_inline_eq(values[0], values[1], name == "ne", expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "cmp"
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::cmp::Ordering"
            && let Some(val) = self.try_inline_cmp(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "partial_cmp"
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && let Some(val) = self.try_inline_partial_cmp(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && name == "then_with"
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "core::cmp::Ordering"
            && ret_ty == recv_ty
        {
            let ord_def = self.world.tys.a(recv_ty);
            let equal_v = self
                .adt_variant_by_name(ord_def, "Equal")
                .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
            let rplace = self.spill(values[0].0, recv_ty)?;
            if let Some(is_eq) = self.variant_test(rplace, recv_ty, equal_v)? {
                let dest = self.dest(ret_ty)?;
                let eq_bb = self.b.create_block();
                let ne_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_eq, eq_bb, &[], ne_bb, &[]);
                self.b.switch_to_block(eq_bb);
                let fval = self.call_callable_val(values[1].0, values[1].1, &[], ret_ty, expr)?;
                if !self.dead() {
                    if let Some(d) = dest {
                        self.store(d, fval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(ne_bb);
                if self.needs_drop(values[1].1)? {
                    let fp = self.spill(values[1].0, values[1].1)?;
                    let fa = self.place_addr(fp, values[1].1, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(fa, values[1].1, pad)?;
                }
                if !self.dead() {
                    let orig = self.read(rplace, recv_ty)?;
                    if let Some(d) = dest {
                        self.store(d, orig, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if values.len() == 1
            && name == "get"
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "core::num::nonzero::NonZero"
            && self.world.tys.kind(ret_ty).is_int()
        {
            let v = self.scalar(values[0].0, recv_ty)?;
            return Ok(Some(V::Scalar(v)));
        }
        if values.len() == 1
            && name == "as_mut_vec"
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
        {
            return Ok(Some(values[0].0));
        }
        if values.len() == 1
            && name == "as_bytes"
            && rk.is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            return Ok(Some(V::Pair(p, l)));
        }
        if values.len() == 1
            && name == "as_bytes"
            && rk.is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "alloc::string::FromUtf8Error"
            && let Some((b_off, b_ty)) = self.field_offset_by_name(self.world.tys.inner(recv_ty), "bytes")?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(b_ty)?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let vptr = self.ptr_add(addr, b_off);
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            return Ok(Some(V::Pair(p, l)));
        }
        if values.len() == 1
            && matches!(name.as_str(), "valid_up_to" | "error_len")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
                "core::str::error::Utf8Error" | "core::str::Utf8Error"
            )
        {
            let ue_ty = self.world.tys.inner(recv_ty);
            let addr = self.scalar(values[0].0, recv_ty)?;
            if name == "valid_up_to"
                && ret_ty == Tys::USIZE
                && let Some((vu_off, _)) = self.field_offset_by_name(ue_ty, "valid_up_to")?
            {
                let v = self.b.load(Type::I64, MemFlags::aligned(8), addr, vu_off as i32);
                return Ok(Some(V::Scalar(v)));
            }
            if name == "error_len"
                && let Some((el_off, el_ty)) = self.field_offset_by_name(ue_ty, "error_len")?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.tys.a(ret_ty) == opt_def
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            {
                let el_addr = self.ptr_add(addr, el_off);
                let el_place = Place::Mem(el_addr, None);
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                if let Some(is_some) = self.variant_test(el_place, el_ty, some_v)? {
                    self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                } else {
                    self.b.jump(none_bb, &[]);
                }
                self.b.switch_to_block(some_bb);
                let fp = self.project_field_any(el_place, el_ty, some_v, 0, expr)?;
                let bv = self.read(fp, Tys::U8)?;
                let bs = self.scalar(bv, Tys::U8)?;
                let uz = self.b.cast(CastOp::Zext, Type::I64, bs);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(uz)])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if values.len() == 1
            && name == "to_mut"
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "alloc::borrow::Cow"
        {
            let cow_ty = self.world.tys.inner(recv_ty);
            let cow_def = self.world.tys.a(cow_ty);
            let own_ty = self.world.tys.inner(ret_ty);
            self.world.load_adt(cow_def);
            if let Some(bor_v) = self.adt_variant_by_name(cow_def, "Borrowed")
                && let Some(own_v) = self.adt_variant_by_name(cow_def, "Owned")
                && let Ok((bor_lay, bor_ftys)) = self.field_layout(cow_ty, bor_v)
                && let Ok((own_lay, own_ftys)) = self.field_layout(cow_ty, own_v)
                && bor_ftys.len() == 1
                && own_ftys.len() == 1
                && self.world.tys.kind(bor_ftys[0]).is_ref()
                && matches!(self.world.tys.kind(self.world.tys.inner(bor_ftys[0])), K::Str | K::Slice)
                && self.vec_field_offsets(own_ty)?.is_some()
                && self.alloc_import("__rust_alloc").is_some()
            {
                let cow_ptr = self.scalar(values[0].0, recv_ty)?;
                let cow_place = Place::Mem(cow_ptr, None);
                let bor_bb = self.b.create_block();
                let join = self.b.create_block();
                if let Some(is_own) = self.variant_test(cow_place, cow_ty, own_v)? {
                    self.b.brif(is_own, join, &[], bor_bb, &[]);
                } else {
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(bor_bb);
                let bp = self.ptr_add(cow_ptr, bor_lay.offsets[0]);
                let sp = self.b.load(Type::Ptr, MemFlags::aligned(8), bp, 0);
                let sl = self.b.load(Type::I64, MemFlags::aligned(8), bp, 8);
                if let Some(vec_v) = self.alloc_vec_from_slice(sp, sl, own_ty, expr)? {
                    let owned_cow = self.construct(cow_ty, own_v, &[vec_v])?;
                    self.store(cow_place, owned_cow, cow_ty)?;
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    let res_ptr = self.ptr_add(cow_ptr, own_lay.offsets[0]);
                    return Ok(Some(V::Scalar(res_ptr)));
                }
            }
        }
        if values.len() == 1
            && name == "as_slice"
            && rk.is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
        {
            let inner = self.world.tys.inner(recv_ty);
            if let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return Ok(Some(V::Pair(p, l)));
            }
            if let Some(vi) = self.vec_into_iter_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
                let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
                let pi = self.b.cast(CastOp::Bitcast, Type::I64, p);
                let ei = self.b.cast(CastOp::Bitcast, Type::I64, end);
                let diff = self.b.binary(BinaryOp::Isub, ei, pi);
                let elem_lay = self.lay(vi.elem_ty)?;
                let l = if elem_lay.size <= 1 {
                    diff
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    self.b.binary(BinaryOp::Udiv, diff, es)
                };
                return Ok(Some(V::Pair(p, l)));
            }
            if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                return Ok(Some(V::Pair(p, l)));
            }
        }
        if values.len() == 1
            && name == "size_hint"
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(vi) = self.vec_into_iter_offsets(self.world.tys.inner(recv_ty))?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
            let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let diff = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
            let elem_lay = self.lay(vi.elem_ty)?;
            let len = if elem_lay.size <= 1 {
                diff
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            let opt_ty = self.world.tys.arg(ret_ty, 1);
            let some_len = self.construct(opt_ty, some_v, &[V::Scalar(len)])?;
            return self.construct(ret_ty, NONE, &[V::Scalar(len), some_len]).map(Some);
        }
        if values.len() == 2
            && name == "zip"
            && rk == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(recv_ty))
            && self.world.tys.kind(values[1].1) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(values[1].1))
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let opt_def = self.world.tys.a(ret_ty);
            let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                return Ok(None);
            };
            let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                return Ok(None);
            };
            let a_ty = self.world.tys.arg(recv_ty, 0);
            let b_ty = self.world.tys.arg(values[1].1, 0);
            let tup_ty = self.world.tys.arg(ret_ty, 0);
            let ap = self.spill(values[0].0, recv_ty)?;
            let bp = self.spill(values[1].0, values[1].1)?;
            let a_is_some = self.variant_test(ap, recv_ty, some_v)?;
            let b_is_some = self.variant_test(bp, values[1].1, some_v)?;
            if let (Some(ac), Some(bc)) = (a_is_some, b_is_some) {
                let dest = self.dest(ret_ty)?;
                let both_ok = self.b.binary(BinaryOp::Band, ac, bc);
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(both_ok, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let av_p = self.project_field_any(ap, recv_ty, some_v, 0, expr)?;
                let av = self.read(av_p, a_ty)?;
                let bv_p = self.project_field_any(bp, values[1].1, some_v, 0, expr)?;
                let bv = self.read(bv_p, b_ty)?;
                let tv = self.construct(tup_ty, NONE, &[av, bv])?;
                let sv = self.construct(ret_ty, some_v, &[tv])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                if self.needs_drop(a_ty)? {
                    let da_bb = self.b.create_block();
                    let da_done = self.b.create_block();
                    self.b.brif(ac, da_bb, &[], da_done, &[]);
                    self.b.switch_to_block(da_bb);
                    let av_p = self.project_field_any(ap, recv_ty, some_v, 0, expr)?;
                    let av_a = self.place_addr(av_p, a_ty, expr)?;
                    self.drop_glue(av_a, a_ty, None)?;
                    if !self.dead() {
                        self.b.jump(da_done, &[]);
                    }
                    self.b.switch_to_block(da_done);
                }
                if self.needs_drop(b_ty)? {
                    let db_bb = self.b.create_block();
                    let db_done = self.b.create_block();
                    self.b.brif(bc, db_bb, &[], db_done, &[]);
                    self.b.switch_to_block(db_bb);
                    let bv_p = self.project_field_any(bp, values[1].1, some_v, 0, expr)?;
                    let bv_a = self.place_addr(bv_p, b_ty, expr)?;
                    self.drop_glue(bv_a, b_ty, None)?;
                    if !self.dead() {
                        self.b.jump(db_done, &[]);
                    }
                    self.b.switch_to_block(db_done);
                }
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if values.len() == 2
            && name == "zip"
            && let Some((a_off, b_off, idx_off, len_off, a_ty, b_ty)) = self.zip_iter_offsets(ret_ty)?
            && recv_ty == a_ty
            && let Some(b_val) = self.try_lower_into_iter_val(values[1].0, values[1].1, b_ty)?
        {
            if self.tra_iter_item_ty(a_ty)?.is_some() && self.tra_iter_item_ty(b_ty)?.is_some() {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let a_addr = if a_off == 0 {
                    slot
                } else {
                    let o = self.b.iconst(Type::Ptr, a_off as u128);
                    self.b.binary(BinaryOp::Iadd, slot, o)
                };
                let b_addr = if b_off == 0 {
                    slot
                } else {
                    let o = self.b.iconst(Type::Ptr, b_off as u128);
                    self.b.binary(BinaryOp::Iadd, slot, o)
                };
                self.store(Place::Mem(a_addr, None), values[0].0, a_ty)?;
                self.store(Place::Mem(b_addr, None), b_val, b_ty)?;
                let la = self.emit_tra_iter_len(a_addr, a_ty)?;
                let lb = self.emit_tra_iter_len(b_addr, b_ty)?;
                let a_lt_b = self.b.icmp(IntCC::Ult, la, lb);
                let min_len = self.b.select(a_lt_b, la, lb);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), zero, slot, idx_off as i32);
                self.b.store(MemFlags::aligned(8), min_len, slot, len_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
            if self.iter_item_ty(a_ty)?.is_some() && self.iter_item_ty(b_ty)?.is_some() {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let a_addr = self.ptr_add(slot, a_off);
                let b_addr = self.ptr_add(slot, b_off);
                self.store(Place::Mem(a_addr, None), values[0].0, a_ty)?;
                self.store(Place::Mem(b_addr, None), b_val, b_ty)?;
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), zero, slot, idx_off as i32);
                self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }

        if values.len() == 1 && matches!(name.as_str(), "iter" | "iter_mut") && rk.is_ref() && self.slice_iter_offsets(ret_ty)?.is_some() {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Slice {
                let (ptr, len) = self.pair(values[0].0, recv_ty)?;
                return self.construct_slice_iter(ptr, len, ret_ty);
            }
            if self.world.tys.kind(inner) == K::Array {
                let ptr = self.scalar(values[0].0, recv_ty)?;
                let len = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                return self.construct_slice_iter(ptr, len, ret_ty);
            }
            if let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return self.construct_slice_iter(ptr, len, ret_ty);
            }
        }

        if values.len() == 1
            && name == "enumerate"
            && let Some((iter_off, count_off, inner_ty)) = self.enumerate_iter_offsets(ret_ty)?
            && recv_ty == inner_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let iter_addr = if iter_off == 0 {
                slot
            } else {
                let off_p = self.b.iconst(Type::Ptr, iter_off as u128);
                self.b.binary(BinaryOp::Iadd, slot, off_p)
            };
            self.store(Place::Mem(iter_addr, None), values[0].0, inner_ty)?;
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, slot, count_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 2
            && name == "skip"
            && let Some(sk) = self.skip_iter_offsets(ret_ty)?
            && recv_ty == sk.inner_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let inner_ptr = self.ptr_add(slot, sk.iter_off);
            self.store(Place::Mem(inner_ptr, None), values[0].0, sk.inner_ty)?;
            let n_val = self.scalar(values[1].0, values[1].1)?;
            self.b.store(MemFlags::aligned(8), n_val, slot, sk.n_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 1
            && name == "rev"
            && let Some(rv) = self.rev_iter_offsets(ret_ty)?
            && recv_ty == rv.inner_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let inner_ptr = self.ptr_add(slot, rv.iter_off);
            self.store(Place::Mem(inner_ptr, None), values[0].0, rv.inner_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 2
            && name == "chain"
            && let Some(ch) = self.chain_iter_offsets(ret_ty)?
            && recv_ty == ch.a_ty
            && let Some(b_val) = self.try_lower_into_iter_val(values[1].0, values[1].1, ch.b_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
        {
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let a_ptr = self.ptr_add(slot, ch.a_off);
            let b_ptr = self.ptr_add(slot, ch.b_off);
            let opt_a = self.construct(ch.a_opt_ty, some_v, &[values[0].0])?;
            let opt_b = self.construct(ch.b_opt_ty, some_v, &[b_val])?;
            self.store(Place::Mem(a_ptr, None), opt_a, ch.a_opt_ty)?;
            self.store(Place::Mem(b_ptr, None), opt_b, ch.b_opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 1
            && name == "flatten"
            && let Some(fl) = self.flatten_iter_offsets(ret_ty)?
            && recv_ty == fl.outer_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
        {
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(opt_def, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let fuse_ptr = self.ptr_add(slot, fl.iter_off);
            let front_ptr = self.ptr_add(slot, fl.front_off);
            let back_ptr = self.ptr_add(slot, fl.back_off);
            let opt_o = self.construct(fl.fuse_opt_ty, some_v, &[values[0].0])?;
            let none_u1 = self.construct(fl.inner_opt_ty, none_v, &[])?;
            let none_u2 = self.construct(fl.inner_opt_ty, none_v, &[])?;
            self.store(Place::Mem(fuse_ptr, None), opt_o, fl.fuse_opt_ty)?;
            self.store(Place::Mem(front_ptr, None), none_u1, fl.inner_opt_ty)?;
            self.store(Place::Mem(back_ptr, None), none_u2, fl.inner_opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 2
            && name == "filter_map"
            && let Some(fm) = self.filter_map_iter_offsets(ret_ty)?
            && recv_ty == fm.iter_ty
            && values[1].1 == fm.f_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let ip = self.ptr_add(slot, fm.iter_off);
            let fp = self.ptr_add(slot, fm.f_off);
            self.store(Place::Mem(ip, None), values[0].0, fm.iter_ty)?;
            self.store(Place::Mem(fp, None), values[1].0, fm.f_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if values.len() == 2
            && name == "flat_map"
            && let Some(fl) = self.flatten_iter_offsets(ret_ty)?
            && let Some(m) = self.map_iter_offsets(fl.outer_ty)?
            && recv_ty == m.iter_ty
            && values[1].1 == m.f_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
        {
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(opt_def, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let map_lay = self.lay(fl.outer_ty)?;
            let map_slot = self.slot(map_lay.size.max(1), map_lay.align)?;
            let mi_ptr = self.ptr_add(map_slot, m.iter_off);
            let mf_ptr = self.ptr_add(map_slot, m.f_off);
            self.store(Place::Mem(mi_ptr, None), values[0].0, m.iter_ty)?;
            self.store(Place::Mem(mf_ptr, None), values[1].0, m.f_ty)?;
            let map_val = self.canonical_owned(map_slot, fl.outer_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let fuse_ptr = self.ptr_add(slot, fl.iter_off);
            let front_ptr = self.ptr_add(slot, fl.front_off);
            let back_ptr = self.ptr_add(slot, fl.back_off);
            let opt_o = self.construct(fl.fuse_opt_ty, some_v, &[map_val])?;
            let none_u1 = self.construct(fl.inner_opt_ty, none_v, &[])?;
            let none_u2 = self.construct(fl.inner_opt_ty, none_v, &[])?;
            self.store(Place::Mem(fuse_ptr, None), opt_o, fl.fuse_opt_ty)?;
            self.store(Place::Mem(front_ptr, None), none_u1, fl.inner_opt_ty)?;
            self.store(Place::Mem(back_ptr, None), none_u2, fl.inner_opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 1 && matches!(name.as_str(), "next" | "next_back") && rk == K::RefMut {
            let iter_ty = self.world.tys.inner(recv_ty);
            let iter_addr = self.scalar(values[0].0, recv_ty)?;
            let out = if name == "next" {
                self.emit_iter_next(iter_addr, iter_ty, ret_ty, expr)?
            } else {
                self.emit_iter_next_back(iter_addr, iter_ty, ret_ty, expr)?
            };
            if let Some(v) = out {
                return Ok(Some(v));
            }
        }

        if rk.is_ref() {
            let inner_ty = self.world.tys.inner(recv_ty);
            if let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(inner_ty)? {
                let is_string =
                    self.world.tys.kind(inner_ty) == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner_ty));
                let addr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        return Ok(Some(V::Scalar(len)));
                    }
                    "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, len, zero))));
                    }
                    "as_bytes"
                        if values.len() == 1
                            && is_string
                            && self.world.tys.kind(ret_ty).is_ref()
                            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
                            && self.world.tys.inner(self.world.tys.inner(ret_ty)) == Tys::U8 =>
                    {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        return Ok(Some(V::Pair(ptr, len)));
                    }
                    "pop" if values.len() == 1 && is_string => {
                        let Some(opt_def) = self.world.prelude_def("Option", true) else {
                            return Ok(None);
                        };
                        if self.world.tys.kind(ret_ty) != K::Adt
                            || self.world.tys.a(ret_ty) != opt_def
                            || self.world.tys.args_of(ret_ty) != [Tys::CHAR]
                        {
                            return Ok(None);
                        }
                        let (Some(some_v), Some(none_v)) =
                            (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                        else {
                            return Ok(None);
                        };
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        let one = self.b.iconst(Type::I64, 1);
                        let dest = self.dest(ret_ty)?;
                        let empty_bb = self.b.create_block();
                        let scan_hdr = self.b.create_block();
                        let scan_step = self.b.create_block();
                        let decode_bb = self.b.create_block();
                        let join = self.b.create_block();
                        let is_empty = self.b.icmp(IntCC::Eq, len, zero);
                        let iv = self.b.declare_var(Type::I64);
                        let last = self.b.binary(BinaryOp::Isub, len, one);
                        self.b.def_var(iv, last);
                        self.b.brif(is_empty, empty_bb, &[], scan_hdr, &[]);
                        self.b.switch_to_block(empty_bb);
                        let nv = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(scan_hdr);
                        let ci = self.b.use_var(iv);
                        let cip = self.b.cast(CastOp::Bitcast, Type::Ptr, ci);
                        let cbp = self.b.binary(BinaryOp::Iadd, ptr, cip);
                        let cb = self.b.load(Type::I8, MemFlags::aligned(1), cbp, 0);
                        let m = self.b.iconst(Type::I8, 0xc0);
                        let cont = self.b.iconst(Type::I8, 0x80);
                        let masked = self.b.binary(BinaryOp::Band, cb, m);
                        let is_cont = self.b.icmp(IntCC::Eq, masked, cont);
                        let gt0 = self.b.icmp(IntCC::Ugt, ci, zero);
                        let keep = self.b.binary(BinaryOp::Band, is_cont, gt0);
                        self.b.brif(keep, scan_step, &[], decode_bb, &[]);
                        self.b.switch_to_block(scan_step);
                        let prev = self.b.binary(BinaryOp::Isub, ci, one);
                        self.b.def_var(iv, prev);
                        self.b.jump(scan_hdr, &[]);
                        self.b.switch_to_block(decode_bb);
                        let start = self.b.use_var(iv);
                        self.b.store(MemFlags::aligned(8), start, addr, len_off as i32);
                        let ch_len = self.b.binary(BinaryOp::Isub, len, start);
                        let sp = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
                        let sbp = self.b.binary(BinaryOp::Iadd, ptr, sp);
                        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 0);
                        let b0_32 = self.b.cast(CastOp::Zext, Type::I32, b0);
                        let ch_var = self.b.declare_var(Type::I32);
                        self.b.def_var(ch_var, b0_32);
                        let d2 = self.b.create_block();
                        let d3 = self.b.create_block();
                        let d4 = self.b.create_block();
                        let d_done = self.b.create_block();
                        let c1 = self.b.iconst(Type::I64, 1);
                        let c2 = self.b.iconst(Type::I64, 2);
                        let c3 = self.b.iconst(Type::I64, 3);
                        let is1 = self.b.icmp(IntCC::Eq, ch_len, c1);
                        self.b.brif(is1, d_done, &[], d2, &[]);
                        self.b.switch_to_block(d2);
                        let is2 = self.b.icmp(IntCC::Eq, ch_len, c2);
                        let d2b = self.b.create_block();
                        self.b.brif(is2, d2b, &[], d3, &[]);
                        self.b.switch_to_block(d2b);
                        let b1 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 1);
                        let b1_32 = self.b.cast(CastOp::Zext, Type::I32, b1);
                        let m1f = self.b.iconst(Type::I32, 0x1f);
                        let m3f = self.b.iconst(Type::I32, 0x3f);
                        let s6 = self.b.iconst(Type::I32, 6);
                        let p0 = self.b.binary(BinaryOp::Band, b0_32, m1f);
                        let p0s = self.b.binary(BinaryOp::Ishl, p0, s6);
                        let p1 = self.b.binary(BinaryOp::Band, b1_32, m3f);
                        let v2 = self.b.binary(BinaryOp::Bor, p0s, p1);
                        self.b.def_var(ch_var, v2);
                        self.b.jump(d_done, &[]);
                        self.b.switch_to_block(d3);
                        let is3 = self.b.icmp(IntCC::Eq, ch_len, c3);
                        let d3b = self.b.create_block();
                        self.b.brif(is3, d3b, &[], d4, &[]);
                        self.b.switch_to_block(d3b);
                        let b1 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 1);
                        let b2 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 2);
                        let b1_32 = self.b.cast(CastOp::Zext, Type::I32, b1);
                        let b2_32 = self.b.cast(CastOp::Zext, Type::I32, b2);
                        let m0f = self.b.iconst(Type::I32, 0x0f);
                        let m3f = self.b.iconst(Type::I32, 0x3f);
                        let s12 = self.b.iconst(Type::I32, 12);
                        let s6 = self.b.iconst(Type::I32, 6);
                        let p0 = self.b.binary(BinaryOp::Band, b0_32, m0f);
                        let p0s = self.b.binary(BinaryOp::Ishl, p0, s12);
                        let p1 = self.b.binary(BinaryOp::Band, b1_32, m3f);
                        let p1s = self.b.binary(BinaryOp::Ishl, p1, s6);
                        let p2 = self.b.binary(BinaryOp::Band, b2_32, m3f);
                        let v3a = self.b.binary(BinaryOp::Bor, p0s, p1s);
                        let v3 = self.b.binary(BinaryOp::Bor, v3a, p2);
                        self.b.def_var(ch_var, v3);
                        self.b.jump(d_done, &[]);
                        self.b.switch_to_block(d4);
                        let b1 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 1);
                        let b2 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 2);
                        let b3 = self.b.load(Type::I8, MemFlags::aligned(1), sbp, 3);
                        let b1_32 = self.b.cast(CastOp::Zext, Type::I32, b1);
                        let b2_32 = self.b.cast(CastOp::Zext, Type::I32, b2);
                        let b3_32 = self.b.cast(CastOp::Zext, Type::I32, b3);
                        let m07 = self.b.iconst(Type::I32, 0x07);
                        let m3f = self.b.iconst(Type::I32, 0x3f);
                        let s18 = self.b.iconst(Type::I32, 18);
                        let s12 = self.b.iconst(Type::I32, 12);
                        let s6 = self.b.iconst(Type::I32, 6);
                        let p0 = self.b.binary(BinaryOp::Band, b0_32, m07);
                        let p0s = self.b.binary(BinaryOp::Ishl, p0, s18);
                        let p1 = self.b.binary(BinaryOp::Band, b1_32, m3f);
                        let p1s = self.b.binary(BinaryOp::Ishl, p1, s12);
                        let p2 = self.b.binary(BinaryOp::Band, b2_32, m3f);
                        let p2s = self.b.binary(BinaryOp::Ishl, p2, s6);
                        let p3 = self.b.binary(BinaryOp::Band, b3_32, m3f);
                        let v4a = self.b.binary(BinaryOp::Bor, p0s, p1s);
                        let v4b = self.b.binary(BinaryOp::Bor, v4a, p2s);
                        let v4 = self.b.binary(BinaryOp::Bor, v4b, p3);
                        self.b.def_var(ch_var, v4);
                        self.b.jump(d_done, &[]);
                        self.b.switch_to_block(d_done);
                        let ch_v = self.b.use_var(ch_var);
                        let sv = self.construct(ret_ty, some_v, &[V::Scalar(ch_v)])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                    "push"
                        if values.len() == 2
                            && ret_ty == Tys::UNIT
                            && !is_string
                            && (values[1].1 == elem_ty
                                || (self.world.tys.kind(elem_ty) == K::Ref
                                    && self.world.tys.kind(values[1].1) == K::RefMut
                                    && self.world.tys.inner(elem_ty) == self.world.tys.inner(values[1].1))) =>
                    {
                        let one = self.b.iconst(Type::I64, 1);
                        if !self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)? {
                            return Ok(None);
                        }
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let elem_lay = self.lay(elem_ty)?;
                        if elem_lay.size > 0 {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, len, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                            self.store(Place::Mem(dst, None), values[1].0, elem_ty)?;
                        }
                        let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        return Ok(Some(V::Zst));
                    }
                    "push" if values.len() == 2 && ret_ty == Tys::UNIT && is_string && values[1].1 == Tys::CHAR => {
                        let four = self.b.iconst(Type::I64, 4);
                        if !self.emit_vec_grow(addr, ptr_off, cap_off, len_off, Tys::U8, four)? {
                            return Ok(None);
                        }
                        let ch = self.scalar(values[1].0, Tys::CHAR)?;
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                        let dst = self.b.binary(BinaryOp::Iadd, ptr, len_p);
                        let lim1 = self.b.iconst(Type::I32, 0x80);
                        let lim2 = self.b.iconst(Type::I32, 0x800);
                        let lim3 = self.b.iconst(Type::I32, 0x10000);
                        let b1 = self.b.create_block();
                        let c2 = self.b.create_block();
                        let b2 = self.b.create_block();
                        let c3 = self.b.create_block();
                        let b3 = self.b.create_block();
                        let b4 = self.b.create_block();
                        let done = self.b.create_block();
                        let add_var = self.b.declare_var(Type::I64);
                        let lt1 = self.b.icmp(IntCC::Ult, ch, lim1);
                        self.b.brif(lt1, b1, &[], c2, &[]);
                        self.b.switch_to_block(b1);
                        let byte0 = self.b.cast(CastOp::Trunc, Type::I8, ch);
                        self.b.store(MemFlags::aligned(1), byte0, dst, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        self.b.def_var(add_var, one64);
                        self.b.jump(done, &[]);
                        self.b.switch_to_block(c2);
                        let lt2 = self.b.icmp(IntCC::Ult, ch, lim2);
                        self.b.brif(lt2, b2, &[], c3, &[]);
                        self.b.switch_to_block(b2);
                        let s6 = self.b.iconst(Type::I32, 6);
                        let m3f = self.b.iconst(Type::I32, 0x3f);
                        let c0 = self.b.iconst(Type::I32, 0xc0);
                        let h80 = self.b.iconst(Type::I32, 0x80);
                        let sh6 = self.b.binary(BinaryOp::Ushr, ch, s6);
                        let hi = self.b.binary(BinaryOp::Bor, sh6, c0);
                        let lo_m = self.b.binary(BinaryOp::Band, ch, m3f);
                        let lo = self.b.binary(BinaryOp::Bor, lo_m, h80);
                        let hi_b = self.b.cast(CastOp::Trunc, Type::I8, hi);
                        let lo_b = self.b.cast(CastOp::Trunc, Type::I8, lo);
                        self.b.store(MemFlags::aligned(1), hi_b, dst, 0);
                        self.b.store(MemFlags::aligned(1), lo_b, dst, 1);
                        let two64 = self.b.iconst(Type::I64, 2);
                        self.b.def_var(add_var, two64);
                        self.b.jump(done, &[]);
                        self.b.switch_to_block(c3);
                        let lt3 = self.b.icmp(IntCC::Ult, ch, lim3);
                        self.b.brif(lt3, b3, &[], b4, &[]);
                        self.b.switch_to_block(b3);
                        let s12 = self.b.iconst(Type::I32, 12);
                        let s6b = self.b.iconst(Type::I32, 6);
                        let m3fb = self.b.iconst(Type::I32, 0x3f);
                        let e0 = self.b.iconst(Type::I32, 0xe0);
                        let h80b = self.b.iconst(Type::I32, 0x80);
                        let t0 = self.b.binary(BinaryOp::Ushr, ch, s12);
                        let t0b = self.b.binary(BinaryOp::Bor, t0, e0);
                        let w0 = self.b.cast(CastOp::Trunc, Type::I8, t0b);
                        let t1 = self.b.binary(BinaryOp::Ushr, ch, s6b);
                        let t1m = self.b.binary(BinaryOp::Band, t1, m3fb);
                        let t1b = self.b.binary(BinaryOp::Bor, t1m, h80b);
                        let w1 = self.b.cast(CastOp::Trunc, Type::I8, t1b);
                        let t2m = self.b.binary(BinaryOp::Band, ch, m3fb);
                        let t2b = self.b.binary(BinaryOp::Bor, t2m, h80b);
                        let w2 = self.b.cast(CastOp::Trunc, Type::I8, t2b);
                        self.b.store(MemFlags::aligned(1), w0, dst, 0);
                        self.b.store(MemFlags::aligned(1), w1, dst, 1);
                        self.b.store(MemFlags::aligned(1), w2, dst, 2);
                        let three64 = self.b.iconst(Type::I64, 3);
                        self.b.def_var(add_var, three64);
                        self.b.jump(done, &[]);
                        self.b.switch_to_block(b4);
                        let s18 = self.b.iconst(Type::I32, 18);
                        let s12c = self.b.iconst(Type::I32, 12);
                        let s6c = self.b.iconst(Type::I32, 6);
                        let m3fc = self.b.iconst(Type::I32, 0x3f);
                        let f0 = self.b.iconst(Type::I32, 0xf0);
                        let h80c = self.b.iconst(Type::I32, 0x80);
                        let u0 = self.b.binary(BinaryOp::Ushr, ch, s18);
                        let u0b = self.b.binary(BinaryOp::Bor, u0, f0);
                        let q0 = self.b.cast(CastOp::Trunc, Type::I8, u0b);
                        let u1 = self.b.binary(BinaryOp::Ushr, ch, s12c);
                        let u1m = self.b.binary(BinaryOp::Band, u1, m3fc);
                        let u1b = self.b.binary(BinaryOp::Bor, u1m, h80c);
                        let q1 = self.b.cast(CastOp::Trunc, Type::I8, u1b);
                        let u2 = self.b.binary(BinaryOp::Ushr, ch, s6c);
                        let u2m = self.b.binary(BinaryOp::Band, u2, m3fc);
                        let u2b = self.b.binary(BinaryOp::Bor, u2m, h80c);
                        let q2 = self.b.cast(CastOp::Trunc, Type::I8, u2b);
                        let u3m = self.b.binary(BinaryOp::Band, ch, m3fc);
                        let u3b = self.b.binary(BinaryOp::Bor, u3m, h80c);
                        let q3 = self.b.cast(CastOp::Trunc, Type::I8, u3b);
                        self.b.store(MemFlags::aligned(1), q0, dst, 0);
                        self.b.store(MemFlags::aligned(1), q1, dst, 1);
                        self.b.store(MemFlags::aligned(1), q2, dst, 2);
                        self.b.store(MemFlags::aligned(1), q3, dst, 3);
                        let four64 = self.b.iconst(Type::I64, 4);
                        self.b.def_var(add_var, four64);
                        self.b.jump(done, &[]);
                        self.b.switch_to_block(done);
                        let added = self.b.use_var(add_var);
                        let new_len = self.b.binary(BinaryOp::Iadd, len, added);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        return Ok(Some(V::Zst));
                    }
                    "reserve" | "reserve_exact" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let add = self.scalar(values[1].0, Tys::USIZE)?;
                        if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, add)? {
                            return Ok(Some(V::Zst));
                        }
                    }
                    "extend_from_slice" | "push_str" | "add_assign" if values.len() == 2 && ret_ty == Tys::UNIT => {
                        if let V::Pair(src_ptr, src_len) = values[1].0 {
                            let is_copy = self.is_bitwise_copy(elem_ty);
                            let clone_method = if !is_copy {
                                self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                            } else {
                                None
                            };
                            if (is_copy || clone_method.is_some())
                                && self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, src_len)?
                            {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                let elem_lay = self.lay(elem_ty)?;
                                if elem_lay.size > 0 {
                                    let zero = self.b.iconst(Type::I64, 0);
                                    let non_empty = self.b.icmp(IntCC::Ne, src_len, zero);
                                    let copy_bb = self.b.create_block();
                                    let done_bb = self.b.create_block();
                                    self.b.brif(non_empty, copy_bb, &[], done_bb, &[]);
                                    self.b.switch_to_block(copy_bb);
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let dst_off = self.b.binary(BinaryOp::Imul, len, es);
                                    let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                                    let dst_base = self.b.binary(BinaryOp::Iadd, ptr, dst_off_p);
                                    if is_copy {
                                        let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
                                        self.b.memcpy(dst_base, src_ptr, bytes);
                                    } else {
                                        let clone_def = clone_method.expect("clone_def");
                                        let idx_var = self.b.declare_var(Type::I64);
                                        self.b.def_var(idx_var, zero);
                                        let head = self.b.create_block();
                                        let body = self.b.create_block();
                                        let after = self.b.create_block();
                                        self.b.jump(head, &[]);
                                        self.b.switch_to_block(head);
                                        let idx = self.b.use_var(idx_var);
                                        let more = self.b.icmp(IntCC::Ult, idx, src_len);
                                        self.b.brif(more, body, &[], after, &[]);
                                        self.b.switch_to_block(body);
                                        let off = self.b.binary(BinaryOp::Imul, idx, es);
                                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                        let s_el = self.b.binary(BinaryOp::Iadd, src_ptr, off_p);
                                        let d_el = self.b.binary(BinaryOp::Iadd, dst_base, off_p);
                                        let cloned = self.lower_clone_value(s_el, elem_ty, clone_def, expr)?;
                                        if !self.dead() {
                                            self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                                            let one = self.b.iconst(Type::I64, 1);
                                            let next = self.b.binary(BinaryOp::Iadd, idx, one);
                                            self.b.def_var(idx_var, next);
                                            self.b.jump(head, &[]);
                                        }
                                        self.b.switch_to_block(after);
                                    }
                                    self.b.jump(done_bb, &[]);
                                    self.b.switch_to_block(done_bb);
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, len, src_len);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                    "pop"
                        if values.len() == 1
                            && !is_string
                            && self.world.tys.kind(ret_ty) == K::Adt
                            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty)) =>
                    {
                        let opt_def = self.world.tys.a(ret_ty);
                        let some_v = self
                            .adt_variant_by_name(opt_def, "Some")
                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                        let none_v = self
                            .adt_variant_by_name(opt_def, "None")
                            .ok_or(Error::Unsupported("Option::None", expr))?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        let empty = self.b.icmp(IntCC::Eq, len, zero);
                        let dest = self.dest(ret_ty)?;
                        let none_bb = self.b.create_block();
                        let some_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(empty, none_bb, &[], some_bb, &[]);
                        self.b.switch_to_block(some_bb);
                        let one = self.b.iconst(Type::I64, 1);
                        let new_len = self.b.binary(BinaryOp::Isub, len, one);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let elem_lay = self.lay(elem_ty)?;
                        let elem_addr = if elem_lay.size == 0 {
                            ptr
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, new_len, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        let val = self.read(Place::Mem(elem_addr, None), elem_ty)?;
                        let sval = self.construct(ret_ty, some_v, &[val])?;
                        if let Some(d) = dest {
                            self.store(d, sval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(none_bb);
                        let nval = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                    "clear" if values.len() == 1 && ret_ty == Tys::UNIT => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.store(MemFlags::aligned(8), zero, addr, len_off as i32);
                        if self.needs_drop(elem_ty)? {
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let elem_lay = self.lay(elem_ty)?;
                            let idx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(idx_var, zero);
                            let head = self.b.create_block();
                            let body = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.jump(head, &[]);
                            self.b.switch_to_block(head);
                            let idx = self.b.use_var(idx_var);
                            let more = self.b.icmp(IntCC::Ult, idx, len);
                            self.b.brif(more, body, &[], done, &[]);
                            self.b.switch_to_block(body);
                            let one = self.b.iconst(Type::I64, 1);
                            let next = self.b.binary(BinaryOp::Iadd, idx, one);
                            self.b.def_var(idx_var, next);
                            let elem_addr = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, idx, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, ptr, off_p)
                            };
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(elem_addr, elem_ty, pad)?;
                            if !self.dead() {
                                self.b.jump(head, &[]);
                            }
                            self.b.switch_to_block(done);
                        }
                        return Ok(Some(V::Zst));
                    }
                    "truncate" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let new_len = self.scalar(values[1].0, Tys::USIZE)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let shrink = self.b.icmp(IntCC::Ult, new_len, len);
                        let shrink_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(shrink, shrink_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(shrink_bb);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        if self.needs_drop(elem_ty)? {
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let elem_lay = self.lay(elem_ty)?;
                            let idx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(idx_var, new_len);
                            let head = self.b.create_block();
                            let body = self.b.create_block();
                            self.b.jump(head, &[]);
                            self.b.switch_to_block(head);
                            let idx = self.b.use_var(idx_var);
                            let more = self.b.icmp(IntCC::Ult, idx, len);
                            self.b.brif(more, body, &[], done_bb, &[]);
                            self.b.switch_to_block(body);
                            let one = self.b.iconst(Type::I64, 1);
                            let next = self.b.binary(BinaryOp::Iadd, idx, one);
                            self.b.def_var(idx_var, next);
                            let elem_addr = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, idx, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, ptr, off_p)
                            };
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(elem_addr, elem_ty, pad)?;
                            if !self.dead() {
                                self.b.jump(head, &[]);
                            }
                        } else {
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Zst));
                    }
                    "shrink_to" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let elem_lay = self.lay(elem_ty)?;
                        if elem_lay.size == 0 {
                            return Ok(Some(V::Zst));
                        }
                        if let (Some(realloc_fn), Some(dealloc_fn)) =
                            (self.alloc_import("__rust_realloc"), self.alloc_import("__rust_dealloc"))
                        {
                            let min_cap = self.scalar(values[1].0, Tys::USIZE)?;
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let need_len = self.b.icmp(IntCC::Ugt, len, min_cap);
                            let target_cap = self.b.select(need_len, len, min_cap);
                            let should_shrink = self.b.icmp(IntCC::Ult, target_cap, cap);
                            let shrink_bb = self.b.create_block();
                            let free_bb = self.b.create_block();
                            let realloc_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(should_shrink, shrink_bb, &[], done_bb, &[]);

                            self.b.switch_to_block(shrink_bb);
                            let zero64 = self.b.iconst(Type::I64, 0);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                            let old_bytes = self.b.binary(BinaryOp::Imul, cap, es);
                            let is_zero = self.b.icmp(IntCC::Eq, target_cap, zero64);
                            self.b.brif(is_zero, free_bb, &[], realloc_bb, &[]);

                            self.b.switch_to_block(free_bb);
                            self.b.call(dealloc_fn, &[ptr, old_bytes, al], &[]);
                            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                            self.b.store(MemFlags::aligned(8), dangling, addr, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), zero64, addr, cap_off as i32);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(realloc_bb);
                            let new_bytes = self.b.binary(BinaryOp::Imul, target_cap, es);
                            let np = self.b.call(realloc_fn, &[ptr, old_bytes, al, new_bytes], &[Type::Ptr])[0];
                            self.b.store(MemFlags::aligned(8), np, addr, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), target_cap, addr, cap_off as i32);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(done_bb);
                            return Ok(Some(V::Zst));
                        }
                    }
                    "retain" if values.len() == 2 && rk == K::RefMut && ret_ty == Tys::UNIT && !is_string => {
                        let elem_lay = self.lay(elem_ty)?;
                        let f_ty = values[1].1;
                        let f_place = self.spill(values[1].0, f_ty)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let r_var = self.b.declare_var(Type::I64);
                        let w_var = self.b.declare_var(Type::I64);
                        self.b.def_var(r_var, zero64);
                        self.b.def_var(w_var, zero64);
                        let hdr = self.b.create_block();
                        let body = self.b.create_block();
                        let keep_bb = self.b.create_block();
                        let move_bb = self.b.create_block();
                        let inc_w_bb = self.b.create_block();
                        let drop_bb = self.b.create_block();
                        let step_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.jump(hdr, &[]);

                        self.b.switch_to_block(hdr);
                        let r = self.b.use_var(r_var);
                        let more = self.b.icmp(IntCC::Ult, r, len);
                        self.b.brif(more, body, &[], done_bb, &[]);

                        self.b.switch_to_block(body);
                        let rp = if elem_lay.size == 0 {
                            ptr
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, r, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        let eref = self.world.tys.reference(elem_ty, false);
                        let keep_v = if self.world.tys.kind(f_ty) == K::Closure {
                            self.call_closure_place_with_pad(f_place, f_ty, &[(V::Scalar(rp), eref)], None, expr)?
                        } else {
                            let fv = self.read(f_place, f_ty)?;
                            self.call_callable_val(fv, f_ty, &[(V::Scalar(rp), eref)], Tys::BOOL, expr)?
                        };
                        if !self.dead() {
                            let keep = self.scalar(keep_v, Tys::BOOL)?;
                            self.b.brif(keep, keep_bb, &[], drop_bb, &[]);
                        }

                        self.b.switch_to_block(keep_bb);
                        let w = self.b.use_var(w_var);
                        let need_mv = self.b.icmp(IntCC::Ne, w, r);
                        self.b.brif(need_mv, move_bb, &[], inc_w_bb, &[]);

                        self.b.switch_to_block(move_bb);
                        if elem_lay.size > 0 {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let w_off = self.b.binary(BinaryOp::Imul, w, es);
                            let w_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_off);
                            let wp = self.b.binary(BinaryOp::Iadd, ptr, w_off_p);
                            self.b.memcpy(wp, rp, es);
                        }
                        self.b.jump(inc_w_bb, &[]);

                        self.b.switch_to_block(inc_w_bb);
                        let nw = self.b.binary(BinaryOp::Iadd, w, one64);
                        self.b.def_var(w_var, nw);
                        self.b.jump(step_bb, &[]);

                        self.b.switch_to_block(drop_bb);
                        if self.needs_drop(elem_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(rp, elem_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(step_bb, &[]);
                        }

                        self.b.switch_to_block(step_bb);
                        let nr = self.b.binary(BinaryOp::Iadd, r, one64);
                        self.b.def_var(r_var, nr);
                        self.b.jump(hdr, &[]);

                        self.b.switch_to_block(done_bb);
                        let final_w = self.b.use_var(w_var);
                        self.b.store(MemFlags::aligned(8), final_w, addr, len_off as i32);
                        if self.needs_drop(f_ty)? {
                            let fa = self.place_addr(f_place, f_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(fa, f_ty, pad)?;
                        }
                        return Ok(Some(V::Zst));
                    }
                    "extend_from_within"
                        if values.len() == 2
                            && rk == K::RefMut
                            && ret_ty == Tys::UNIT
                            && !is_string
                            && self.is_bitwise_copy(elem_ty)
                            && self.world.tys.kind(values[1].1) == K::Adt
                            && self.world.lang_def("Range") == Some(self.world.tys.a(values[1].1))
                            && self.world.tys.args_of(values[1].1) == [Tys::USIZE] =>
                    {
                        let elem_lay = self.lay(elem_ty)?;
                        if let Some((s_off, _)) = self.adt_field_by_name(values[1].1, "start")?
                            && let Some((e_off, _)) = self.adt_field_by_name(values[1].1, "end")?
                        {
                            let rp = self.spill(values[1].0, values[1].1)?;
                            let ra = self.place_addr(rp, values[1].1, expr)?;
                            let start = self.b.load(Type::I64, MemFlags::aligned(8), ra, s_off as i32);
                            let end = self.b.load(Type::I64, MemFlags::aligned(8), ra, e_off as i32);
                            let count = self.b.binary(BinaryOp::Isub, end, start);
                            if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, count)? {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                if elem_lay.size > 0 {
                                    let zero64 = self.b.iconst(Type::I64, 0);
                                    let nz = self.b.icmp(IntCC::Ne, count, zero64);
                                    let cp_bb = self.b.create_block();
                                    let done_bb = self.b.create_block();
                                    self.b.brif(nz, cp_bb, &[], done_bb, &[]);
                                    self.b.switch_to_block(cp_bb);
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let s_bytes = self.b.binary(BinaryOp::Imul, start, es);
                                    let d_bytes = self.b.binary(BinaryOp::Imul, len, es);
                                    let n_bytes = self.b.binary(BinaryOp::Imul, count, es);
                                    let s_p = self.b.cast(CastOp::Bitcast, Type::Ptr, s_bytes);
                                    let d_p = self.b.cast(CastOp::Bitcast, Type::Ptr, d_bytes);
                                    let src = self.b.binary(BinaryOp::Iadd, ptr, s_p);
                                    let dst = self.b.binary(BinaryOp::Iadd, ptr, d_p);
                                    self.b.memcpy(dst, src, n_bytes);
                                    self.b.jump(done_bb, &[]);
                                    self.b.switch_to_block(done_bb);
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, len, count);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                    "insert_str"
                        if values.len() == 3
                            && is_string
                            && rk == K::RefMut
                            && values[1].1 == Tys::USIZE
                            && self.world.tys.kind(values[2].1).is_ref()
                            && self.world.tys.inner(values[2].1) == Tys::STR
                            && ret_ty == Tys::UNIT =>
                    {
                        let idx = self.scalar(values[1].0, Tys::USIZE)?;
                        let (sp, sl) = self.pair(values[2].0, values[2].1)?;
                        if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, Tys::U8, sl)? {
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let zero64 = self.b.iconst(Type::I64, 0);
                            let nz = self.b.icmp(IntCC::Ne, sl, zero64);
                            let do_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(nz, do_bb, &[], done_bb, &[]);
                            self.b.switch_to_block(do_bb);
                            let tail = self.b.binary(BinaryOp::Isub, len, idx);
                            let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                            let sl_p = self.b.cast(CastOp::Bitcast, Type::Ptr, sl);
                            let src_tail = self.b.binary(BinaryOp::Iadd, ptr, idx_p);
                            let dst_tail = self.b.binary(BinaryOp::Iadd, src_tail, sl_p);
                            let has_tail = self.b.icmp(IntCC::Ne, tail, zero64);
                            let mv_bb = self.b.create_block();
                            let cp_bb = self.b.create_block();
                            self.b.brif(has_tail, mv_bb, &[], cp_bb, &[]);
                            self.b.switch_to_block(mv_bb);
                            self.b.memmove(dst_tail, src_tail, tail);
                            self.b.jump(cp_bb, &[]);
                            self.b.switch_to_block(cp_bb);
                            self.b.memcpy(src_tail, sp, sl);
                            let new_len = self.b.binary(BinaryOp::Iadd, len, sl);
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            self.b.jump(done_bb, &[]);
                            self.b.switch_to_block(done_bb);
                            return Ok(Some(V::Zst));
                        }
                    }
                    "replace_range"
                        if values.len() == 3
                            && is_string
                            && rk == K::RefMut
                            && self.world.tys.kind(values[1].1) == K::Adt
                            && self.world.lang_def("Range") == Some(self.world.tys.a(values[1].1))
                            && self.world.tys.args_of(values[1].1) == [Tys::USIZE]
                            && self.world.tys.kind(values[2].1).is_ref()
                            && self.world.tys.inner(values[2].1) == Tys::STR
                            && ret_ty == Tys::UNIT =>
                    {
                        if let Some((s_off, _)) = self.adt_field_by_name(values[1].1, "start")?
                            && let Some((e_off, _)) = self.adt_field_by_name(values[1].1, "end")?
                        {
                            let rp = self.spill(values[1].0, values[1].1)?;
                            let ra = self.place_addr(rp, values[1].1, expr)?;
                            let start = self.b.load(Type::I64, MemFlags::aligned(8), ra, s_off as i32);
                            let end = self.b.load(Type::I64, MemFlags::aligned(8), ra, e_off as i32);
                            let (sp, sl) = self.pair(values[2].0, values[2].1)?;
                            let old_span = self.b.binary(BinaryOp::Isub, end, start);
                            let zero64 = self.b.iconst(Type::I64, 0);
                            let grows = self.b.icmp(IntCC::Ugt, sl, old_span);
                            let extra_raw = self.b.binary(BinaryOp::Isub, sl, old_span);
                            let extra = self.b.select(grows, extra_raw, zero64);
                            if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, Tys::U8, extra)? {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                let tail = self.b.binary(BinaryOp::Isub, len, end);
                                let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
                                let end_p = self.b.cast(CastOp::Bitcast, Type::Ptr, end);
                                let sl_p = self.b.cast(CastOp::Bitcast, Type::Ptr, sl);
                                let dst_start = self.b.binary(BinaryOp::Iadd, ptr, start_p);
                                let src_tail = self.b.binary(BinaryOp::Iadd, ptr, end_p);
                                let dst_tail = self.b.binary(BinaryOp::Iadd, dst_start, sl_p);
                                let has_tail = self.b.icmp(IntCC::Ne, tail, zero64);
                                let mv_bb = self.b.create_block();
                                let cp_chk = self.b.create_block();
                                let cp_bb = self.b.create_block();
                                let done_bb = self.b.create_block();
                                self.b.brif(has_tail, mv_bb, &[], cp_chk, &[]);
                                self.b.switch_to_block(mv_bb);
                                self.b.memmove(dst_tail, src_tail, tail);
                                self.b.jump(cp_chk, &[]);
                                self.b.switch_to_block(cp_chk);
                                let has_sl = self.b.icmp(IntCC::Ne, sl, zero64);
                                self.b.brif(has_sl, cp_bb, &[], done_bb, &[]);
                                self.b.switch_to_block(cp_bb);
                                self.b.memcpy(dst_start, sp, sl);
                                self.b.jump(done_bb, &[]);
                                self.b.switch_to_block(done_bb);
                                let rem = self.b.binary(BinaryOp::Isub, len, old_span);
                                let new_len = self.b.binary(BinaryOp::Iadd, rem, sl);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                    "swap_remove" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == elem_ty && !is_string => {
                        let elem_lay = self.lay(elem_ty)?;
                        let idx = self.scalar(values[1].0, Tys::USIZE)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let new_len = self.b.binary(BinaryOp::Isub, len, one64);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        if elem_lay.size == 0 {
                            return Ok(Some(V::Zst));
                        }
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let idx_off = self.b.binary(BinaryOp::Imul, idx, es);
                        let idx_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx_off);
                        let idx_ptr = self.b.binary(BinaryOp::Iadd, ptr, idx_off_p);
                        let out_slot = self.slot(elem_lay.size, elem_lay.align)?;
                        self.b.memcpy(out_slot, idx_ptr, es);
                        let need_swap = self.b.icmp(IntCC::Ult, idx, new_len);
                        let swap_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(need_swap, swap_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(swap_bb);
                        let last_off = self.b.binary(BinaryOp::Imul, new_len, es);
                        let last_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, last_off);
                        let last_ptr = self.b.binary(BinaryOp::Iadd, ptr, last_off_p);
                        self.b.memcpy(idx_ptr, last_ptr, es);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return self.read(Place::Mem(out_slot, None), elem_ty).map(Some);
                    }
                    "dedup" if values.len() == 1 && ret_ty == Tys::UNIT && !is_string => {
                        let elem_lay = self.lay(elem_ty)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let has_multi = self.b.icmp(IntCC::Ugt, len, one64);
                        let start_bb = self.b.create_block();
                        let hdr_bb = self.b.create_block();
                        let body_bb = self.b.create_block();
                        let dup_bb = self.b.create_block();
                        let keep_bb = self.b.create_block();
                        let step_bb = self.b.create_block();
                        let finish_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(has_multi, start_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(start_bb);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let read_var = self.b.declare_var(Type::I64);
                        let write_var = self.b.declare_var(Type::I64);
                        self.b.def_var(read_var, one64);
                        self.b.def_var(write_var, one64);
                        self.b.jump(hdr_bb, &[]);
                        self.b.switch_to_block(hdr_bb);
                        let r = self.b.use_var(read_var);
                        let more = self.b.icmp(IntCC::Ult, r, len);
                        self.b.brif(more, body_bb, &[], finish_bb, &[]);
                        self.b.switch_to_block(body_bb);
                        let w = self.b.use_var(write_var);
                        let wm1 = self.b.binary(BinaryOp::Isub, w, one64);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let (prev_ptr, cur_ptr) = if elem_lay.size == 0 {
                            (ptr, ptr)
                        } else {
                            let po = self.b.binary(BinaryOp::Imul, wm1, es);
                            let po_p = self.b.cast(CastOp::Bitcast, Type::Ptr, po);
                            let co = self.b.binary(BinaryOp::Imul, r, es);
                            let co_p = self.b.cast(CastOp::Bitcast, Type::Ptr, co);
                            (self.b.binary(BinaryOp::Iadd, ptr, po_p), self.b.binary(BinaryOp::Iadd, ptr, co_p))
                        };
                        let eq = self.emit_value_eq(Place::Mem(prev_ptr, None), Place::Mem(cur_ptr, None), elem_ty, expr)?;
                        self.b.brif(eq, dup_bb, &[], keep_bb, &[]);
                        self.b.switch_to_block(dup_bb);
                        if self.needs_drop(elem_ty)? {
                            self.drop_glue(cur_ptr, elem_ty, None)?;
                        }
                        self.b.jump(step_bb, &[]);
                        self.b.switch_to_block(keep_bb);
                        if elem_lay.size > 0 {
                            let need_mv = self.b.icmp(IntCC::Ne, w, r);
                            let mv_bb = self.b.create_block();
                            let mv_done = self.b.create_block();
                            self.b.brif(need_mv, mv_bb, &[], mv_done, &[]);
                            self.b.switch_to_block(mv_bb);
                            let wo = self.b.binary(BinaryOp::Imul, w, es);
                            let wo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, wo);
                            let dst_ptr = self.b.binary(BinaryOp::Iadd, ptr, wo_p);
                            self.b.memcpy(dst_ptr, cur_ptr, es);
                            self.b.jump(mv_done, &[]);
                            self.b.switch_to_block(mv_done);
                        }
                        let nw = self.b.binary(BinaryOp::Iadd, w, one64);
                        self.b.def_var(write_var, nw);
                        self.b.jump(step_bb, &[]);
                        self.b.switch_to_block(step_bb);
                        let nr = self.b.binary(BinaryOp::Iadd, r, one64);
                        self.b.def_var(read_var, nr);
                        self.b.jump(hdr_bb, &[]);
                        self.b.switch_to_block(finish_bb);
                        let final_w = self.b.use_var(write_var);
                        self.b.store(MemFlags::aligned(8), final_w, addr, len_off as i32);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Zst));
                    }
                    "clone_from"
                        if values.len() == 2
                            && self.world.tys.kind(values[1].1).is_ref()
                            && self.world.tys.inner(values[1].1) == inner_ty
                            && ret_ty == Tys::UNIT =>
                    {
                        let elem_lay = self.lay(elem_ty)?;
                        let is_copy = self.is_bitwise_copy(elem_ty);
                        let clone_method = if !is_copy {
                            self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                        } else {
                            None
                        };
                        let has_alloc = elem_lay.size == 0
                            || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some());
                        if (is_copy || clone_method.is_some()) && has_alloc {
                            let src_addr = self.scalar(values[1].0, values[1].1)?;
                            let old_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let zero = self.b.iconst(Type::I64, 0);
                            let one = self.b.iconst(Type::I64, 1);
                            if self.needs_drop(elem_ty)? {
                                let old_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                self.b.store(MemFlags::aligned(8), zero, addr, len_off as i32);
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let di_var = self.b.declare_var(Type::I64);
                                self.b.def_var(di_var, zero);
                                let dh = self.b.create_block();
                                let db = self.b.create_block();
                                let da = self.b.create_block();
                                self.b.jump(dh, &[]);
                                self.b.switch_to_block(dh);
                                let di = self.b.use_var(di_var);
                                let dmore = self.b.icmp(IntCC::Ult, di, old_len);
                                self.b.brif(dmore, db, &[], da, &[]);
                                self.b.switch_to_block(db);
                                let d_el = if elem_lay.size == 0 {
                                    old_ptr
                                } else {
                                    let doff = self.b.binary(BinaryOp::Imul, di, es);
                                    let doff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, doff);
                                    self.b.binary(BinaryOp::Iadd, old_ptr, doff_p)
                                };
                                self.drop_glue(d_el, elem_ty, None)?;
                                if !self.dead() {
                                    let dni = self.b.binary(BinaryOp::Iadd, di, one);
                                    self.b.def_var(di_var, dni);
                                    self.b.jump(dh, &[]);
                                }
                                self.b.switch_to_block(da);
                            } else {
                                self.b.store(MemFlags::aligned(8), zero, addr, len_off as i32);
                            }
                            let src_len = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, len_off as i32);
                            if elem_lay.size == 0 {
                                self.b.store(MemFlags::aligned(8), src_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                            let has_src = self.b.icmp(IntCC::Ne, src_len, zero);
                            let cp_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(has_src, cp_bb, &[], done_bb, &[]);
                            self.b.switch_to_block(cp_bb);
                            self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, src_len)?;
                            let dst_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), src_addr, ptr_off as i32);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            if is_copy {
                                let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
                                self.b.memcpy(dst_ptr, src_ptr, bytes);
                                self.b.store(MemFlags::aligned(8), src_len, addr, len_off as i32);
                            } else {
                                let clone_def = clone_method.expect("clone_def");
                                let ci_var = self.b.declare_var(Type::I64);
                                self.b.def_var(ci_var, zero);
                                let ch = self.b.create_block();
                                let cb = self.b.create_block();
                                let ca = self.b.create_block();
                                self.b.jump(ch, &[]);
                                self.b.switch_to_block(ch);
                                let ci = self.b.use_var(ci_var);
                                let cmore = self.b.icmp(IntCC::Ult, ci, src_len);
                                self.b.brif(cmore, cb, &[], ca, &[]);
                                self.b.switch_to_block(cb);
                                let off = self.b.binary(BinaryOp::Imul, ci, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                let s_el = self.b.binary(BinaryOp::Iadd, src_ptr, off_p);
                                let d_el = self.b.binary(BinaryOp::Iadd, dst_ptr, off_p);
                                let cloned = self.lower_clone_value(s_el, elem_ty, clone_def, expr)?;
                                if !self.dead() {
                                    self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                                    let cni = self.b.binary(BinaryOp::Iadd, ci, one);
                                    self.b.store(MemFlags::aligned(8), cni, addr, len_off as i32);
                                    self.b.def_var(ci_var, cni);
                                    self.b.jump(ch, &[]);
                                }
                                self.b.switch_to_block(ca);
                            }
                            self.b.jump(done_bb, &[]);
                            self.b.switch_to_block(done_bb);
                            return Ok(Some(V::Zst));
                        }
                    }
                    "remove" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == elem_ty && !is_string => {
                        let idx = self.scalar(values[1].0, Tys::USIZE)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let ok = self.b.icmp(IntCC::Ult, idx, len);
                        let ok_bb = self.b.create_block();
                        let fail_bb = self.b.create_block();
                        self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                        self.b.switch_to_block(fail_bb);
                        self.b.set_cold(fail_bb);
                        self.emit_panic_msg(None, "removal index (is out of bounds)", expr)?;
                        self.b.switch_to_block(ok_bb);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let elem_lay = self.lay(elem_ty)?;
                        let one = self.b.iconst(Type::I64, 1);
                        let new_len = self.b.binary(BinaryOp::Isub, len, one);
                        let out_place = if elem_lay.size == 0 {
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            return Ok(Some(V::Zst));
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, idx, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            let elem_ptr = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                            let out_val = self.read(Place::Mem(elem_ptr, None), elem_ty)?;
                            let out_p = self.spill(out_val, elem_ty)?;
                            let tail = self.b.binary(BinaryOp::Isub, new_len, idx);
                            let zero = self.b.iconst(Type::I64, 0);
                            let has_tail = self.b.icmp(IntCC::Ne, tail, zero);
                            let mv_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(has_tail, mv_bb, &[], done_bb, &[]);
                            self.b.switch_to_block(mv_bb);
                            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                            let src_off = self.b.binary(BinaryOp::Imul, next_idx, es);
                            let src_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_off);
                            let src_ptr = self.b.binary(BinaryOp::Iadd, ptr, src_off_p);
                            let mv_bytes = self.b.binary(BinaryOp::Imul, tail, es);
                            let memmove = self.ctx.get_or_declare_func(
                                self.module,
                                "memmove",
                                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                                Linkage::Import,
                                Visibility::Default,
                            );
                            self.b.call(memmove, &[elem_ptr, src_ptr, mv_bytes], &[Type::Ptr]);
                            self.b.jump(done_bb, &[]);
                            self.b.switch_to_block(done_bb);
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            out_p
                        };
                        return self.read(out_place, elem_ty).map(Some);
                    }
                    "set_len" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let new_len = self.scalar(values[1].0, Tys::USIZE)?;
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        return Ok(Some(V::Zst));
                    }
                    "resize"
                        if values.len() == 3
                            && values[1].1 == Tys::USIZE
                            && values[2].1 == elem_ty
                            && ret_ty == Tys::UNIT
                            && !is_string =>
                    {
                        let elem_lay = self.lay(elem_ty)?;
                        let is_copy = self.is_bitwise_copy(elem_ty);
                        let clone_method = if !is_copy {
                            self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                        } else {
                            None
                        };
                        let has_alloc = elem_lay.size == 0
                            || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some());
                        if (is_copy || clone_method.is_some()) && has_alloc {
                            let new_len = self.scalar(values[1].0, Tys::USIZE)?;
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let need_drop = self.needs_drop(elem_ty)?;
                            let val_slot = if elem_lay.size > 0 {
                                let s = self.slot(elem_lay.size, elem_lay.align)?;
                                self.store(Place::Mem(s, None), values[2].0, elem_ty)?;
                                Some(s)
                            } else {
                                None
                            };
                            let grow = self.b.icmp(IntCC::Ugt, new_len, len);
                            let grow_bb = self.b.create_block();
                            let shrink_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(grow, grow_bb, &[], shrink_bb, &[]);

                            self.b.switch_to_block(grow_bb);
                            let extra = self.b.binary(BinaryOp::Isub, new_len, len);
                            self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, extra)?;
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            if let Some(vs) = val_slot {
                                let one = self.b.iconst(Type::I64, 1);
                                let last_idx = self.b.binary(BinaryOp::Isub, new_len, one);
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let idx_var = self.b.declare_var(Type::I64);
                                self.b.def_var(idx_var, len);
                                let head = self.b.create_block();
                                let body = self.b.create_block();
                                let store_last = self.b.create_block();
                                self.b.jump(head, &[]);
                                self.b.switch_to_block(head);
                                let idx = self.b.use_var(idx_var);
                                let more = self.b.icmp(IntCC::Ult, idx, last_idx);
                                self.b.brif(more, body, &[], store_last, &[]);
                                self.b.switch_to_block(body);
                                let off = self.b.binary(BinaryOp::Imul, idx, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                let d_el = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                if is_copy {
                                    let v = self.read(Place::Mem(vs, None), elem_ty)?;
                                    self.store(Place::Mem(d_el, None), v, elem_ty)?;
                                } else {
                                    let clone_def = clone_method.expect("clone_def");
                                    let cloned = self.lower_clone_value(vs, elem_ty, clone_def, expr)?;
                                    if !self.dead() {
                                        self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                                    }
                                }
                                if !self.dead() {
                                    let next = self.b.binary(BinaryOp::Iadd, idx, one);
                                    self.b.def_var(idx_var, next);
                                    self.b.jump(head, &[]);
                                }
                                self.b.switch_to_block(store_last);
                                let loff = self.b.binary(BinaryOp::Imul, last_idx, es);
                                let loff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, loff);
                                let last_el = self.b.binary(BinaryOp::Iadd, ptr, loff_p);
                                let moved = self.read(Place::Mem(vs, None), elem_ty)?;
                                self.store(Place::Mem(last_el, None), moved, elem_ty)?;
                            }
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(shrink_bb);
                            let is_less = self.b.icmp(IntCC::Ult, new_len, len);
                            let trunc_bb = self.b.create_block();
                            let drop_val_bb = self.b.create_block();
                            self.b.brif(is_less, trunc_bb, &[], drop_val_bb, &[]);
                            self.b.switch_to_block(trunc_bb);
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            if need_drop {
                                let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let idx_var = self.b.declare_var(Type::I64);
                                self.b.def_var(idx_var, new_len);
                                let head = self.b.create_block();
                                let body = self.b.create_block();
                                self.b.jump(head, &[]);
                                self.b.switch_to_block(head);
                                let idx = self.b.use_var(idx_var);
                                let more = self.b.icmp(IntCC::Ult, idx, len);
                                self.b.brif(more, body, &[], drop_val_bb, &[]);
                                self.b.switch_to_block(body);
                                let one = self.b.iconst(Type::I64, 1);
                                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                                self.b.def_var(idx_var, next);
                                let elem_addr = if elem_lay.size == 0 {
                                    sptr
                                } else {
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let off = self.b.binary(BinaryOp::Imul, idx, es);
                                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                    self.b.binary(BinaryOp::Iadd, sptr, off_p)
                                };
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(elem_addr, elem_ty, pad)?;
                                if !self.dead() {
                                    self.b.jump(head, &[]);
                                }
                            } else {
                                self.b.jump(drop_val_bb, &[]);
                            }
                            self.b.switch_to_block(drop_val_bb);
                            if need_drop {
                                let daddr = match val_slot {
                                    Some(s) => s,
                                    None => self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128),
                                };
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(daddr, elem_ty, pad)?;
                            }
                            if !self.dead() {
                                self.b.jump(done_bb, &[]);
                            }
                            self.b.switch_to_block(done_bb);
                            return Ok(Some(V::Zst));
                        }
                    }
                    "resize_with" if values.len() == 3 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT && !is_string => {
                        let cb_ty = values[2].1;
                        let elem_lay = self.lay(elem_ty)?;
                        let cb_lay = self.lay(cb_ty)?;
                        let need_drop_elem = self.needs_drop(elem_ty)?;
                        let need_drop_cb = self.needs_drop(cb_ty)?;
                        let cb_slot = if cb_lay.size > 0 {
                            let s = self.slot(cb_lay.size, cb_lay.align.max(1))?;
                            self.store(Place::Mem(s, None), values[2].0, cb_ty)?;
                            Some(s)
                        } else {
                            None
                        };
                        let cb_val = match cb_slot {
                            Some(s) => V::Mem(s),
                            None => values[2].0,
                        };
                        let new_len = self.scalar(values[1].0, Tys::USIZE)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let is_grow = self.b.icmp(IntCC::Ugt, new_len, len);
                        let grow_bb = self.b.create_block();
                        let shrink_check_bb = self.b.create_block();
                        let trunc_bb = self.b.create_block();
                        let drop_cb_bb = self.b.create_block();
                        self.b.brif(is_grow, grow_bb, &[], shrink_check_bb, &[]);

                        self.b.switch_to_block(grow_bb);
                        let add = self.b.binary(BinaryOp::Isub, new_len, len);
                        if !self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, add)? {
                            return Ok(None);
                        }
                        let idx_var = self.b.declare_var(Type::I64);
                        self.b.def_var(idx_var, len);
                        let ghead = self.b.create_block();
                        let gbody = self.b.create_block();
                        self.b.jump(ghead, &[]);
                        self.b.switch_to_block(ghead);
                        let gidx = self.b.use_var(idx_var);
                        let gmore = self.b.icmp(IntCC::Ult, gidx, new_len);
                        self.b.brif(gmore, gbody, &[], drop_cb_bb, &[]);
                        self.b.switch_to_block(gbody);
                        let produced = self.call_callable_val(cb_val, cb_ty, &[], elem_ty, expr)?;
                        if !self.dead() {
                            if elem_lay.size > 0 {
                                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, gidx, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                let dst = self.b.binary(BinaryOp::Iadd, vptr, off_p);
                                self.store(Place::Mem(dst, None), produced, elem_ty)?;
                            }
                            let one = self.b.iconst(Type::I64, 1);
                            let next = self.b.binary(BinaryOp::Iadd, gidx, one);
                            self.b.store(MemFlags::aligned(8), next, addr, len_off as i32);
                            self.b.def_var(idx_var, next);
                            self.b.jump(ghead, &[]);
                        }

                        self.b.switch_to_block(shrink_check_bb);
                        let is_less = self.b.icmp(IntCC::Ult, new_len, len);
                        self.b.brif(is_less, trunc_bb, &[], drop_cb_bb, &[]);
                        self.b.switch_to_block(trunc_bb);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        if need_drop_elem {
                            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let tidx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(tidx_var, new_len);
                            let thead = self.b.create_block();
                            let tbody = self.b.create_block();
                            self.b.jump(thead, &[]);
                            self.b.switch_to_block(thead);
                            let tidx = self.b.use_var(tidx_var);
                            let tmore = self.b.icmp(IntCC::Ult, tidx, len);
                            self.b.brif(tmore, tbody, &[], drop_cb_bb, &[]);
                            self.b.switch_to_block(tbody);
                            let one = self.b.iconst(Type::I64, 1);
                            let next = self.b.binary(BinaryOp::Iadd, tidx, one);
                            self.b.def_var(tidx_var, next);
                            let elem_addr = if elem_lay.size == 0 {
                                sptr
                            } else {
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, tidx, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, sptr, off_p)
                            };
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(elem_addr, elem_ty, pad)?;
                            if !self.dead() {
                                self.b.jump(thead, &[]);
                            }
                        } else {
                            self.b.jump(drop_cb_bb, &[]);
                        }

                        self.b.switch_to_block(drop_cb_bb);
                        if need_drop_cb {
                            let daddr = match cb_slot {
                                Some(s) => s,
                                None => self.b.iconst(Type::Ptr, cb_lay.align.max(1) as u128),
                            };
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(daddr, cb_ty, pad)?;
                        }
                        return Ok(Some(V::Zst));
                    }
                    "split_off"
                        if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == self.world.tys.inner(recv_ty) && !is_string =>
                    {
                        let at = self.scalar(values[1].0, Tys::USIZE)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let oob = self.b.icmp(IntCC::Ugt, at, len);
                        let panic_bb = self.b.create_block();
                        let ok_bb = self.b.create_block();
                        self.b.brif(oob, panic_bb, &[], ok_bb, &[]);
                        self.b.switch_to_block(panic_bb);
                        self.b.set_cold(panic_bb);
                        self.emit_panic_msg(None, "split_off index out of bounds", expr)?;
                        self.b.switch_to_block(ok_bb);

                        let other_len = self.b.binary(BinaryOp::Isub, len, at);
                        self.b.store(MemFlags::aligned(8), at, addr, len_off as i32);
                        let elem_lay = self.lay(elem_ty)?;
                        let lay = self.lay(ret_ty)?;
                        let slot = self.slot(lay.size, lay.align)?;
                        let align_p = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                        if elem_lay.size == 0 {
                            let zero = self.b.iconst(Type::I64, 0);
                            self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
                            self.b.store(MemFlags::aligned(8), other_len, slot, len_off as i32);
                        } else {
                            let zero = self.b.iconst(Type::I64, 0);
                            let has_items = self.b.icmp(IntCC::Ne, other_len, zero);
                            let alloc_bb = self.b.create_block();
                            let empty_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(has_items, alloc_bb, &[], empty_bb, &[]);

                            self.b.switch_to_block(alloc_bb);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let bytes = self.b.binary(BinaryOp::Imul, other_len, es);
                            let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                            let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                                return Ok(None);
                            };
                            let new_ptr = self.b.call(alloc_fn, &[bytes, align_v], &[Type::Ptr])[0];
                            let self_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let src_off = self.b.binary(BinaryOp::Imul, at, es);
                            let src_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_off);
                            let src_ptr = self.b.binary(BinaryOp::Iadd, self_ptr, src_p);
                            self.b.memcpy(new_ptr, src_ptr, bytes);
                            self.b.store(MemFlags::aligned(8), new_ptr, slot, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), other_len, slot, cap_off as i32);
                            self.b.store(MemFlags::aligned(8), other_len, slot, len_off as i32);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(empty_bb);
                            self.b.store(MemFlags::aligned(8), align_p, slot, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
                            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(done_bb);
                        }
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                    "dedup_by" if values.len() == 2 && ret_ty == Tys::UNIT && !is_string => {
                        let cb_ty = values[1].1;
                        let elem_lay = self.lay(elem_ty)?;
                        let cb_lay = self.lay(cb_ty)?;
                        let need_drop_elem = self.needs_drop(elem_ty)?;
                        let need_drop_cb = self.needs_drop(cb_ty)?;
                        let cb_slot = if cb_lay.size > 0 {
                            let s = self.slot(cb_lay.size, cb_lay.align.max(1))?;
                            self.store(Place::Mem(s, None), values[1].0, cb_ty)?;
                            Some(s)
                        } else {
                            None
                        };
                        let cb_val = match cb_slot {
                            Some(s) => V::Mem(s),
                            None => values[1].0,
                        };
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let one = self.b.iconst(Type::I64, 1);
                        let has_pairs = self.b.icmp(IntCC::Ugt, len, one);
                        let loop_init = self.b.create_block();
                        let loop_hdr = self.b.create_block();
                        let loop_body = self.b.create_block();
                        let dup_bb = self.b.create_block();
                        let keep_bb = self.b.create_block();
                        let next_bb = self.b.create_block();
                        let finish_bb = self.b.create_block();
                        let drop_cb_bb = self.b.create_block();
                        self.b.brif(has_pairs, loop_init, &[], drop_cb_bb, &[]);

                        self.b.switch_to_block(loop_init);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let read_var = self.b.declare_var(Type::I64);
                        let write_var = self.b.declare_var(Type::I64);
                        self.b.def_var(read_var, one);
                        self.b.def_var(write_var, one);
                        self.b.jump(loop_hdr, &[]);

                        self.b.switch_to_block(loop_hdr);
                        let r_idx = self.b.use_var(read_var);
                        let more = self.b.icmp(IntCC::Ult, r_idx, len);
                        self.b.brif(more, loop_body, &[], finish_bb, &[]);

                        self.b.switch_to_block(loop_body);
                        let w_idx = self.b.use_var(write_var);
                        let prev_idx = self.b.binary(BinaryOp::Isub, w_idx, one);
                        let (cur_ptr, prev_ptr) = if elem_lay.size == 0 {
                            (ptr, ptr)
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let roff = self.b.binary(BinaryOp::Imul, r_idx, es);
                            let roff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, roff);
                            let cp = self.b.binary(BinaryOp::Iadd, ptr, roff_p);
                            let poff = self.b.binary(BinaryOp::Imul, prev_idx, es);
                            let poff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, poff);
                            let pp = self.b.binary(BinaryOp::Iadd, ptr, poff_p);
                            (cp, pp)
                        };
                        let mut_ref_ty = self.world.tys.reference(elem_ty, true);
                        let same_v = self.call_callable_val(
                            cb_val,
                            cb_ty,
                            &[(V::Scalar(cur_ptr), mut_ref_ty), (V::Scalar(prev_ptr), mut_ref_ty)],
                            Tys::BOOL,
                            expr,
                        )?;
                        let same = self.scalar(same_v, Tys::BOOL)?;
                        self.b.brif(same, dup_bb, &[], keep_bb, &[]);

                        self.b.switch_to_block(dup_bb);
                        if need_drop_elem {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(cur_ptr, elem_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(next_bb, &[]);
                        }

                        self.b.switch_to_block(keep_bb);
                        if elem_lay.size > 0 {
                            let diff = self.b.icmp(IntCC::Ne, w_idx, r_idx);
                            let cp_bb = self.b.create_block();
                            let after_cp = self.b.create_block();
                            self.b.brif(diff, cp_bb, &[], after_cp, &[]);
                            self.b.switch_to_block(cp_bb);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let woff = self.b.binary(BinaryOp::Imul, w_idx, es);
                            let woff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, woff);
                            let dst_p = self.b.binary(BinaryOp::Iadd, ptr, woff_p);
                            self.b.memcpy(dst_p, cur_ptr, es);
                            self.b.jump(after_cp, &[]);
                            self.b.switch_to_block(after_cp);
                        }
                        let nw = self.b.binary(BinaryOp::Iadd, w_idx, one);
                        self.b.def_var(write_var, nw);
                        self.b.jump(next_bb, &[]);

                        self.b.switch_to_block(next_bb);
                        let nr = self.b.binary(BinaryOp::Iadd, r_idx, one);
                        self.b.def_var(read_var, nr);
                        self.b.jump(loop_hdr, &[]);

                        self.b.switch_to_block(finish_bb);
                        let final_w = self.b.use_var(write_var);
                        self.b.store(MemFlags::aligned(8), final_w, addr, len_off as i32);
                        self.b.jump(drop_cb_bb, &[]);

                        self.b.switch_to_block(drop_cb_bb);
                        if need_drop_cb {
                            let daddr = match cb_slot {
                                Some(s) => s,
                                None => self.b.iconst(Type::Ptr, cb_lay.align.max(1) as u128),
                            };
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(daddr, cb_ty, pad)?;
                        }
                        return Ok(Some(V::Zst));
                    }
                    "dedup_by_key" if values.len() == 2 && ret_ty == Tys::UNIT && !is_string => {
                        let cb_ty = values[1].1;
                        let mut_ref_ty = self.world.tys.reference(elem_ty, true);
                        let key_ty_opt = if self.world.tys.kind(cb_ty) == K::Closure {
                            let id = self.world.tys.a(cb_ty) as usize;
                            let cargs = self.world.tys.args_small(cb_ty);
                            let raw_ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                            Some(self.world.normalize_deep(raw_ret))
                        } else if self.world.tys.kind(cb_ty) == K::FnPtr {
                            self.world.tys.args_of(cb_ty).last().copied()
                        } else {
                            None
                        };
                        if let Some(key_ty) = key_ty_opt {
                            let key_ref_ty = self.world.tys.reference(key_ty, false);
                            let elem_lay = self.lay(elem_ty)?;
                            let cb_lay = self.lay(cb_ty)?;
                            let key_lay = self.lay(key_ty)?;
                            let need_drop_elem = self.needs_drop(elem_ty)?;
                            let need_drop_cb = self.needs_drop(cb_ty)?;
                            let need_drop_key = self.needs_drop(key_ty)?;
                            let cb_slot = if cb_lay.size > 0 {
                                let s = self.slot(cb_lay.size, cb_lay.align.max(1))?;
                                self.store(Place::Mem(s, None), values[1].0, cb_ty)?;
                                Some(s)
                            } else {
                                None
                            };
                            let cb_val = match cb_slot {
                                Some(s) => V::Mem(s),
                                None => values[1].0,
                            };
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let one = self.b.iconst(Type::I64, 1);
                            let has_pairs = self.b.icmp(IntCC::Ugt, len, one);
                            let loop_init = self.b.create_block();
                            let loop_hdr = self.b.create_block();
                            let loop_body = self.b.create_block();
                            let dup_bb = self.b.create_block();
                            let keep_bb = self.b.create_block();
                            let next_bb = self.b.create_block();
                            let finish_bb = self.b.create_block();
                            let drop_cb_bb = self.b.create_block();
                            self.b.brif(has_pairs, loop_init, &[], drop_cb_bb, &[]);

                            self.b.switch_to_block(loop_init);
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let read_var = self.b.declare_var(Type::I64);
                            let write_var = self.b.declare_var(Type::I64);
                            self.b.def_var(read_var, one);
                            self.b.def_var(write_var, one);
                            let kcur_slot = self.slot(key_lay.size.max(1), key_lay.align.max(1))?;
                            let kprev_slot = self.slot(key_lay.size.max(1), key_lay.align.max(1))?;
                            self.b.jump(loop_hdr, &[]);

                            self.b.switch_to_block(loop_hdr);
                            let r_idx = self.b.use_var(read_var);
                            let more = self.b.icmp(IntCC::Ult, r_idx, len);
                            self.b.brif(more, loop_body, &[], finish_bb, &[]);

                            self.b.switch_to_block(loop_body);
                            let w_idx = self.b.use_var(write_var);
                            let prev_idx = self.b.binary(BinaryOp::Isub, w_idx, one);
                            let (cur_ptr, prev_ptr) = if elem_lay.size == 0 {
                                (ptr, ptr)
                            } else {
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let roff = self.b.binary(BinaryOp::Imul, r_idx, es);
                                let roff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, roff);
                                let cp = self.b.binary(BinaryOp::Iadd, ptr, roff_p);
                                let poff = self.b.binary(BinaryOp::Imul, prev_idx, es);
                                let poff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, poff);
                                let pp = self.b.binary(BinaryOp::Iadd, ptr, poff_p);
                                (cp, pp)
                            };
                            let kcur = self.call_callable_val(cb_val, cb_ty, &[(V::Scalar(cur_ptr), mut_ref_ty)], key_ty, expr)?;
                            self.store(Place::Mem(kcur_slot, None), kcur, key_ty)?;
                            let kprev = self.call_callable_val(cb_val, cb_ty, &[(V::Scalar(prev_ptr), mut_ref_ty)], key_ty, expr)?;
                            self.store(Place::Mem(kprev_slot, None), kprev, key_ty)?;
                            let same_v = if let Some(eq) =
                                self.try_inline_eq((V::Scalar(kcur_slot), key_ref_ty), (V::Scalar(kprev_slot), key_ref_ty), false, expr)?
                            {
                                eq
                            } else if let Some(eq_trait) = self.world.lang_def("eq")
                                && let Some(eq_m) = self.world.trait_method(eq_trait, "eq")
                                && let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(eq_m, &[key_ty, key_ty])
                            {
                                let args_t = self.world.tys.tuple(&impl_args);
                                let abi = self.abi_for(impl_fn, args_t, expr)?;
                                self.call_args(
                                    &abi,
                                    &[(V::Scalar(kcur_slot), key_ref_ty), (V::Scalar(kprev_slot), key_ref_ty)],
                                    Tys::BOOL,
                                )?
                            } else {
                                return Ok(None);
                            };
                            if need_drop_key {
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(kcur_slot, key_ty, pad)?;
                                if !self.dead() {
                                    self.drop_glue(kprev_slot, key_ty, pad)?;
                                }
                            }
                            let same = self.scalar(same_v, Tys::BOOL)?;
                            self.b.brif(same, dup_bb, &[], keep_bb, &[]);

                            self.b.switch_to_block(dup_bb);
                            if need_drop_elem {
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(cur_ptr, elem_ty, pad)?;
                            }
                            if !self.dead() {
                                self.b.jump(next_bb, &[]);
                            }

                            self.b.switch_to_block(keep_bb);
                            if elem_lay.size > 0 {
                                let diff = self.b.icmp(IntCC::Ne, w_idx, r_idx);
                                let cp_bb = self.b.create_block();
                                let after_cp = self.b.create_block();
                                self.b.brif(diff, cp_bb, &[], after_cp, &[]);
                                self.b.switch_to_block(cp_bb);
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let woff = self.b.binary(BinaryOp::Imul, w_idx, es);
                                let woff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, woff);
                                let dst_p = self.b.binary(BinaryOp::Iadd, ptr, woff_p);
                                self.b.memcpy(dst_p, cur_ptr, es);
                                self.b.jump(after_cp, &[]);
                                self.b.switch_to_block(after_cp);
                            }
                            let nw = self.b.binary(BinaryOp::Iadd, w_idx, one);
                            self.b.def_var(write_var, nw);
                            self.b.jump(next_bb, &[]);

                            self.b.switch_to_block(next_bb);
                            let nr = self.b.binary(BinaryOp::Iadd, r_idx, one);
                            self.b.def_var(read_var, nr);
                            self.b.jump(loop_hdr, &[]);

                            self.b.switch_to_block(finish_bb);
                            let final_w = self.b.use_var(write_var);
                            self.b.store(MemFlags::aligned(8), final_w, addr, len_off as i32);
                            self.b.jump(drop_cb_bb, &[]);

                            self.b.switch_to_block(drop_cb_bb);
                            if need_drop_cb {
                                let daddr = match cb_slot {
                                    Some(s) => s,
                                    None => self.b.iconst(Type::Ptr, cb_lay.align.max(1) as u128),
                                };
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(daddr, cb_ty, pad)?;
                            }
                            return Ok(Some(V::Zst));
                        }
                    }
                    "extend" if values.len() == 2 && ret_ty == Tys::UNIT && !is_string => {
                        let arg_ty = values[1].1;
                        let arg_k = self.world.tys.kind(arg_ty);
                        let elem_lay = self.lay(elem_ty)?;
                        if arg_k == K::Array && self.world.tys.inner(arg_ty) == elem_ty {
                            let count = self.world.tys.b(arg_ty) as u64;
                            let add = self.b.iconst(Type::I64, count as u128);
                            if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, add)? {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                if count > 0 && elem_lay.size > 0 {
                                    let arr_place = self.spill(values[1].0, arg_ty)?;
                                    let src_ptr = self.place_addr(arr_place, arg_ty, expr)?;
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let dst_off = self.b.binary(BinaryOp::Imul, len, es);
                                    let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                                    let dst_base = self.b.binary(BinaryOp::Iadd, ptr, dst_off_p);
                                    let bytes = self.b.iconst(Type::I64, (count * elem_lay.size) as u128);
                                    self.b.memcpy(dst_base, src_ptr, bytes);
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, len, add);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                        }
                        if let Some((sp_off, sc_off, sl_off, src_elem)) = self.vec_field_offsets(arg_ty)?
                            && src_elem == elem_ty
                        {
                            let dealloc_fn = if elem_lay.size > 0 {
                                self.alloc_import("__rust_dealloc")
                            } else {
                                None
                            };
                            if elem_lay.size == 0 || dealloc_fn.is_some() {
                                let src_place = self.spill(values[1].0, arg_ty)?;
                                let src_addr = self.place_addr(src_place, arg_ty, expr)?;
                                let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), src_addr, sp_off as i32);
                                let src_cap = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, sc_off as i32);
                                let src_len = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, sl_off as i32);
                                if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, src_len)? {
                                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                    if elem_lay.size > 0 {
                                        let zero = self.b.iconst(Type::I64, 0);
                                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                        let has_el = self.b.icmp(IntCC::Ne, src_len, zero);
                                        let cp_bb = self.b.create_block();
                                        let after_cp = self.b.create_block();
                                        self.b.brif(has_el, cp_bb, &[], after_cp, &[]);
                                        self.b.switch_to_block(cp_bb);
                                        let dst_off = self.b.binary(BinaryOp::Imul, len, es);
                                        let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                                        let dst_base = self.b.binary(BinaryOp::Iadd, ptr, dst_off_p);
                                        let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
                                        self.b.memcpy(dst_base, src_ptr, bytes);
                                        self.b.jump(after_cp, &[]);
                                        self.b.switch_to_block(after_cp);
                                        let has_cap = self.b.icmp(IntCC::Ne, src_cap, zero);
                                        let free_bb = self.b.create_block();
                                        let done_bb = self.b.create_block();
                                        self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                                        self.b.switch_to_block(free_bb);
                                        let old_bytes = self.b.binary(BinaryOp::Imul, src_cap, es);
                                        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                                        self.b.call(dealloc_fn.expect("dealloc"), &[src_ptr, old_bytes, align], &[]);
                                        self.b.jump(done_bb, &[]);
                                        self.b.switch_to_block(done_bb);
                                    }
                                    let new_len = self.b.binary(BinaryOp::Iadd, len, src_len);
                                    self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                    return Ok(Some(V::Zst));
                                }
                            }
                        }
                        let src_slice = if arg_k.is_ref() {
                            let inner = self.world.tys.inner(arg_ty);
                            if self.world.tys.kind(inner) == K::Slice && self.world.tys.inner(inner) == elem_ty {
                                let (p, l) = self.pair(values[1].0, arg_ty)?;
                                Some((p, l))
                            } else if self.world.tys.kind(inner) == K::Array && self.world.tys.inner(inner) == elem_ty {
                                let p = self.scalar(values[1].0, arg_ty)?;
                                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                                Some((p, l))
                            } else if let Some((sp_off, _, sl_off, se)) = self.vec_field_offsets(inner)?
                                && se == elem_ty
                            {
                                let sa = self.scalar(values[1].0, arg_ty)?;
                                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), sa, sp_off as i32);
                                let l = self.b.load(Type::I64, MemFlags::aligned(8), sa, sl_off as i32);
                                Some((p, l))
                            } else {
                                None
                            }
                        } else if let Some((sp_off, _, se, _)) = self.slice_iter_offsets(arg_ty)?
                            && se == elem_ty
                        {
                            let it_place = self.spill(values[1].0, arg_ty)?;
                            let it_addr = self.place_addr(it_place, arg_ty, expr)?;
                            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), it_addr, sp_off as i32);
                            let l = self.emit_tra_iter_len(it_addr, arg_ty)?;
                            Some((p, l))
                        } else {
                            None
                        };
                        if let Some((src_ptr, src_len)) = src_slice {
                            let is_copy = self.is_bitwise_copy(elem_ty);
                            let clone_method = if !is_copy {
                                self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                            } else {
                                None
                            };
                            if (is_copy || clone_method.is_some())
                                && self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, src_len)?
                            {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                if elem_lay.size > 0 {
                                    let zero = self.b.iconst(Type::I64, 0);
                                    let non_empty = self.b.icmp(IntCC::Ne, src_len, zero);
                                    let copy_bb = self.b.create_block();
                                    let done_bb = self.b.create_block();
                                    self.b.brif(non_empty, copy_bb, &[], done_bb, &[]);
                                    self.b.switch_to_block(copy_bb);
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let dst_off = self.b.binary(BinaryOp::Imul, len, es);
                                    let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                                    let dst_base = self.b.binary(BinaryOp::Iadd, ptr, dst_off_p);
                                    if is_copy {
                                        let bytes = self.b.binary(BinaryOp::Imul, src_len, es);
                                        self.b.memcpy(dst_base, src_ptr, bytes);
                                    } else {
                                        let clone_def = clone_method.expect("clone_def");
                                        let idx_var = self.b.declare_var(Type::I64);
                                        self.b.def_var(idx_var, zero);
                                        let head = self.b.create_block();
                                        let body = self.b.create_block();
                                        let after = self.b.create_block();
                                        self.b.jump(head, &[]);
                                        self.b.switch_to_block(head);
                                        let idx = self.b.use_var(idx_var);
                                        let more = self.b.icmp(IntCC::Ult, idx, src_len);
                                        self.b.brif(more, body, &[], after, &[]);
                                        self.b.switch_to_block(body);
                                        let off = self.b.binary(BinaryOp::Imul, idx, es);
                                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                        let s_el = self.b.binary(BinaryOp::Iadd, src_ptr, off_p);
                                        let d_el = self.b.binary(BinaryOp::Iadd, dst_base, off_p);
                                        let cloned = self.lower_clone_value(s_el, elem_ty, clone_def, expr)?;
                                        if !self.dead() {
                                            self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                                            let one = self.b.iconst(Type::I64, 1);
                                            let next = self.b.binary(BinaryOp::Iadd, idx, one);
                                            self.b.def_var(idx_var, next);
                                            self.b.jump(head, &[]);
                                        }
                                        self.b.switch_to_block(after);
                                    }
                                    self.b.jump(done_bb, &[]);
                                    self.b.switch_to_block(done_bb);
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, len, src_len);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                return Ok(Some(V::Zst));
                            }
                        }
                        if let Some(item_ty) = self.iter_item_ty(arg_ty)?
                            && item_ty == elem_ty
                            && let Some(opt_def) = self.world.prelude_def("Option", true)
                            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                            && (elem_lay.size == 0
                                || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some()))
                        {
                            let opt_ty = self.world.tys.adt(opt_def, &[elem_ty]);
                            let it_place = self.spill(values[1].0, arg_ty)?;
                            let it_addr = self.place_addr(it_place, arg_ty, expr)?;
                            let loop_bb = self.b.create_block();
                            let push_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.jump(loop_bb, &[]);
                            self.b.switch_to_block(loop_bb);
                            let Some(next_opt) = self.emit_iter_next(it_addr, arg_ty, opt_ty, expr)? else {
                                return Ok(None);
                            };
                            if !self.dead() {
                                let np = self.spill(next_opt, opt_ty)?;
                                let Some(is_some) = self.variant_test(np, opt_ty, some_v)? else {
                                    return Ok(None);
                                };
                                self.b.brif(is_some, push_bb, &[], done_bb, &[]);
                                self.b.switch_to_block(push_bb);
                                let item_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                                let item_v = self.read(item_p, elem_ty)?;
                                let one64 = self.b.iconst(Type::I64, 1);
                                self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one64)?;
                                let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                if elem_lay.size > 0 {
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let off = self.b.binary(BinaryOp::Imul, cur_len, es);
                                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                    let dst = self.b.binary(BinaryOp::Iadd, buf, off_p);
                                    self.store(Place::Mem(dst, None), item_v, elem_ty)?;
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, cur_len, one64);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                self.b.jump(loop_bb, &[]);
                            }
                            self.b.switch_to_block(done_bb);
                            if self.needs_drop(arg_ty)? {
                                self.drop_glue(it_addr, arg_ty, None)?;
                            }
                            return Ok(Some(V::Zst));
                        }
                        if arg_k == K::Adt
                            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(arg_ty))
                            && self.world.tys.args_of(arg_ty).len() == 1
                            && self.world.tys.arg(arg_ty, 0) == elem_ty
                        {
                            let can_grow = elem_lay.size == 0
                                || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some());
                            if can_grow {
                                let opt_def = self.world.tys.a(arg_ty);
                                let some_v = self
                                    .adt_variant_by_name(opt_def, "Some")
                                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                                let opt_place = self.spill(values[1].0, arg_ty)?;
                                if let Some(is_some) = self.variant_test(opt_place, arg_ty, some_v)? {
                                    let push_bb = self.b.create_block();
                                    let done_bb = self.b.create_block();
                                    self.b.brif(is_some, push_bb, &[], done_bb, &[]);
                                    self.b.switch_to_block(push_bb);
                                    let item_p = self.project_field_any(opt_place, arg_ty, some_v, 0, expr)?;
                                    let item_v = self.read(item_p, elem_ty)?;
                                    let one = self.b.iconst(Type::I64, 1);
                                    let _ = self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)?;
                                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                    if elem_lay.size > 0 {
                                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                        let off = self.b.binary(BinaryOp::Imul, len, es);
                                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                        let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                        self.store(Place::Mem(dst, None), item_v, elem_ty)?;
                                    }
                                    let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                                    self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                    self.b.jump(done_bb, &[]);
                                    self.b.switch_to_block(done_bb);
                                    return Ok(Some(V::Zst));
                                }
                            }
                        }
                        if let Some(item_ty) = self.iter_item_ty(arg_ty)?
                            && let Some(opt_def) = self.world.prelude_def("Option", true)
                        {
                            let deref_copy = self.world.tys.kind(item_ty).is_ref()
                                && self.world.tys.inner(item_ty) == elem_ty
                                && self.is_bitwise_copy(elem_ty);
                            let can_grow = elem_lay.size == 0
                                || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some());
                            if (item_ty == elem_ty || deref_copy) && can_grow {
                                let some_v = self
                                    .adt_variant_by_name(opt_def, "Some")
                                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                let it_place = self.spill(values[1].0, arg_ty)?;
                                let it_addr = self.place_addr(it_place, arg_ty, expr)?;
                                let loop_head = self.b.create_block();
                                let loop_body = self.b.create_block();
                                let loop_done = self.b.create_block();
                                self.b.jump(loop_head, &[]);
                                self.b.switch_to_block(loop_head);
                                let next_v = self.emit_iter_next(it_addr, arg_ty, opt_ty, expr)?.expect("extend iter verified");
                                let next_place = self.spill(next_v, opt_ty)?;
                                let is_some = self
                                    .variant_test(next_place, opt_ty, some_v)?
                                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                                self.b.brif(is_some, loop_body, &[], loop_done, &[]);
                                self.b.switch_to_block(loop_body);
                                let payload_p = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
                                let raw_item = self.read(payload_p, item_ty)?;
                                let elem_v = if deref_copy {
                                    let p = self.scalar(raw_item, item_ty)?;
                                    self.read(Place::Mem(p, None), elem_ty)?
                                } else {
                                    raw_item
                                };
                                let one = self.b.iconst(Type::I64, 1);
                                let _ = self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)?;
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                if elem_lay.size > 0 {
                                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                    let off = self.b.binary(BinaryOp::Imul, len, es);
                                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                    let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                    self.store(Place::Mem(dst, None), elem_v, elem_ty)?;
                                }
                                let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                self.b.jump(loop_head, &[]);
                                self.b.switch_to_block(loop_done);
                                if self.needs_drop(arg_ty)? {
                                    self.drop_glue(it_addr, arg_ty, None)?;
                                }
                                return Ok(Some(V::Zst));
                            }
                        }
                        if self.world.tys.kind(arg_ty) == K::Adt
                            && let Some(ii_trait) = self
                                .world
                                .prelude_def("IntoIterator", true)
                                .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
                            && let Some(ii_method) = self.world.trait_method(ii_trait, "into_iter")
                            && let Some((ii_fn, ii_list)) = self.world.resolve_trait_call(ii_method, &[arg_ty])
                            && let Some(iter_ty) = {
                                let raw_sig = if self.world.ext.def_src.contains_key(&ii_fn) {
                                    self.world.ext_def_ty(ii_fn)
                                } else {
                                    self.world.def_ty[ii_fn as usize]
                                };
                                if !raw_sig.is_none() && raw_sig != Tys::ERROR {
                                    let subst_sig = self.world.subst_ty(raw_sig, &ii_list);
                                    let subst_sig = self.world.normalize_deep(subst_sig);
                                    if self.world.tys.kind(subst_sig) == K::FnPtr {
                                        let rt = self.world.tys.args_of(subst_sig).last().copied().unwrap_or(Tys::ERROR);
                                        if !rt.is_none() && rt != Tys::ERROR && !self.world.tys.has_param(rt) {
                                            Some(rt)
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }
                            && let Some(opt_def) = self.world.prelude_def("Option", true)
                        {
                            let builtin_item = self.iter_item_ty(iter_ty)?;
                            let trait_next = if builtin_item.is_none()
                                && let Some((next_fn, next_args, it_item)) =
                                    self.concrete_iter_method(iter_ty, "core::iter::traits::iterator::Iterator", "next")
                                && !self.world.tys.has_param(it_item)
                            {
                                Some((it_item, next_fn, next_args))
                            } else {
                                None
                            };
                            let item_ty_opt = builtin_item.or_else(|| trait_next.map(|(t, _, _)| t));
                            let ii_args = self.world.tys.tuple(&ii_list);
                            let ii_ok = !self.world.ext.def_src.contains_key(&ii_fn) || self.world.ext_mono(ii_fn, ii_args).is_some();
                            let can_grow = elem_lay.size == 0
                                || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some());
                            if let Some(item_ty) = item_ty_opt
                                && ii_ok
                                && can_grow
                            {
                                let deref_copy = self.world.tys.kind(item_ty).is_ref()
                                    && self.world.tys.inner(item_ty) == elem_ty
                                    && self.is_bitwise_copy(elem_ty);
                                if item_ty == elem_ty || deref_copy {
                                    let ii_abi = self.abi_for(ii_fn, ii_args, expr)?;
                                    let iter_val = self.call_args(&ii_abi, &[values[1]], iter_ty)?;
                                    if !self.dead() {
                                        let some_v = self
                                            .adt_variant_by_name(opt_def, "Some")
                                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                                        let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                        let it_place = self.spill(iter_val, iter_ty)?;
                                        let it_addr = self.place_addr(it_place, iter_ty, expr)?;
                                        let loop_head = self.b.create_block();
                                        let loop_body = self.b.create_block();
                                        let loop_done = self.b.create_block();
                                        self.b.jump(loop_head, &[]);
                                        self.b.switch_to_block(loop_head);
                                        let next_v = if let Some((_, next_fn, next_args)) = trait_next {
                                            let iter_mut_ref = self.world.tys.reference(iter_ty, true);
                                            let next_abi = self.abi_for(next_fn, next_args, expr)?;
                                            self.call_args(&next_abi, &[(V::Scalar(it_addr), iter_mut_ref)], opt_ty)?
                                        } else {
                                            self.emit_iter_next(it_addr, iter_ty, opt_ty, expr)?.expect("extend iter verified")
                                        };
                                        if !self.dead() {
                                            let next_place = self.spill(next_v, opt_ty)?;
                                            let is_some = self
                                                .variant_test(next_place, opt_ty, some_v)?
                                                .ok_or(Error::Unsupported("Option::Some", expr))?;
                                            self.b.brif(is_some, loop_body, &[], loop_done, &[]);
                                            self.b.switch_to_block(loop_body);
                                            let payload_p = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
                                            let raw_item = self.read(payload_p, item_ty)?;
                                            let elem_v = if deref_copy {
                                                let p = self.scalar(raw_item, item_ty)?;
                                                self.read(Place::Mem(p, None), elem_ty)?
                                            } else {
                                                raw_item
                                            };
                                            let one = self.b.iconst(Type::I64, 1);
                                            let _ = self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)?;
                                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                            if elem_lay.size > 0 {
                                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                                let off = self.b.binary(BinaryOp::Imul, len, es);
                                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                                let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                                self.store(Place::Mem(dst, None), elem_v, elem_ty)?;
                                            }
                                            let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                            self.b.jump(loop_head, &[]);
                                        }
                                        self.b.switch_to_block(loop_done);
                                        if self.needs_drop(iter_ty)? {
                                            self.drop_glue(it_addr, iter_ty, None)?;
                                        }
                                    }
                                    return Ok(Some(V::Zst));
                                }
                            }
                        }
                    }
                    "extend" if values.len() == 2 && ret_ty == Tys::UNIT && is_string => {
                        let arg_ty = values[1].1;
                        if let Some(item_ty) = self.iter_item_ty(arg_ty)?
                            && let Some(opt_def) = self.world.prelude_def("Option", true)
                            && self.alloc_import("__rust_alloc").is_some()
                            && self.alloc_import("__rust_realloc").is_some()
                        {
                            let is_char = item_ty == Tys::CHAR;
                            let is_char_ref = self.world.tys.kind(item_ty).is_ref() && self.world.tys.inner(item_ty) == Tys::CHAR;
                            let is_str_ref = self.world.tys.kind(item_ty).is_ref() && self.world.tys.inner(item_ty) == Tys::STR;
                            let item_str_vec = if self.world.tys.kind(item_ty) == K::Adt
                                && self.world.prelude_def("String", true) == Some(self.world.tys.a(item_ty))
                            {
                                self.vec_field_offsets(item_ty)?
                            } else {
                                None
                            };
                            if is_char || is_char_ref || is_str_ref || item_str_vec.is_some() {
                                let some_v = self
                                    .adt_variant_by_name(opt_def, "Some")
                                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                let it_place = self.spill(values[1].0, arg_ty)?;
                                let it_addr = self.place_addr(it_place, arg_ty, expr)?;
                                let loop_head = self.b.create_block();
                                let loop_body = self.b.create_block();
                                let loop_done = self.b.create_block();
                                self.b.jump(loop_head, &[]);
                                self.b.switch_to_block(loop_head);
                                let next_v = self.emit_iter_next(it_addr, arg_ty, opt_ty, expr)?.expect("extend iter verified");
                                if !self.dead() {
                                    let next_place = self.spill(next_v, opt_ty)?;
                                    let is_some = self
                                        .variant_test(next_place, opt_ty, some_v)?
                                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                                    self.b.brif(is_some, loop_body, &[], loop_done, &[]);
                                    self.b.switch_to_block(loop_body);
                                    let payload_p = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
                                    let raw_item = self.read(payload_p, item_ty)?;
                                    let (sptr, slen, drop_addr) = if is_char || is_char_ref {
                                        let ch = if is_char {
                                            self.scalar(raw_item, Tys::CHAR)?
                                        } else {
                                            let cp = self.scalar(raw_item, item_ty)?;
                                            self.b.load(Type::I32, MemFlags::aligned(4), cp, 0)
                                        };
                                        let (bp, bl) = self.emit_encode_char_utf8(ch)?;
                                        (bp, bl, None)
                                    } else if is_str_ref {
                                        let (bp, bl) = self.pair(raw_item, item_ty)?;
                                        (bp, bl, None)
                                    } else {
                                        let (sp_off, _, sl_off, _) = item_str_vec.expect("checked");
                                        let sp_place = self.spill(raw_item, item_ty)?;
                                        let sp_addr = self.place_addr(sp_place, item_ty, expr)?;
                                        let bp = self.b.load(Type::Ptr, MemFlags::aligned(8), sp_addr, sp_off as i32);
                                        let bl = self.b.load(Type::I64, MemFlags::aligned(8), sp_addr, sl_off as i32);
                                        (bp, bl, Some(sp_addr))
                                    };
                                    let _ = self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, slen)?;
                                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                                    let zero = self.b.iconst(Type::I64, 0);
                                    let nz = self.b.icmp(IntCC::Ne, slen, zero);
                                    let cp_bb = self.b.create_block();
                                    let after_cp = self.b.create_block();
                                    self.b.brif(nz, cp_bb, &[], after_cp, &[]);
                                    self.b.switch_to_block(cp_bb);
                                    let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                                    let dst = self.b.binary(BinaryOp::Iadd, ptr, len_p);
                                    self.b.memcpy(dst, sptr, slen);
                                    self.b.jump(after_cp, &[]);
                                    self.b.switch_to_block(after_cp);
                                    let new_len = self.b.binary(BinaryOp::Iadd, len, slen);
                                    self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                                    if let Some(da) = drop_addr {
                                        self.drop_glue(da, item_ty, None)?;
                                    }
                                    if !self.dead() {
                                        self.b.jump(loop_head, &[]);
                                    }
                                }
                                self.b.switch_to_block(loop_done);
                                if self.needs_drop(arg_ty)? {
                                    self.drop_glue(it_addr, arg_ty, None)?;
                                }
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                    "clone" if values.len() == 1 && ret_ty == inner_ty => {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        return self.alloc_vec_from_slice(ptr, len, ret_ty, expr);
                    }
                    _ => {}
                }
            }
        }

        if rk.is_ref() {
            let inner_ty = self.world.tys.inner(recv_ty);
            if let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(inner_ty)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let elem_lay = self.lay(elem_ty)?;
                match name.as_str() {
                    "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        return Ok(Some(V::Scalar(len)));
                    }
                    "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        let empty = self.b.icmp(IntCC::Eq, len, zero);
                        return Ok(Some(V::Scalar(empty)));
                    }
                    "retain" if values.len() == 2 && rk == K::RefMut && ret_ty == Tys::UNIT => {
                        let f_ty = values[1].1;
                        let f_place = self.spill(values[1].0, f_ty)?;
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let cap_m1 = self.b.binary(BinaryOp::Isub, cap, one64);
                        let r_var = self.b.declare_var(Type::I64);
                        let w_var = self.b.declare_var(Type::I64);
                        self.b.def_var(r_var, zero64);
                        self.b.def_var(w_var, zero64);
                        let hdr = self.b.create_block();
                        let body = self.b.create_block();
                        let keep_bb = self.b.create_block();
                        let move_bb = self.b.create_block();
                        let inc_w_bb = self.b.create_block();
                        let drop_bb = self.b.create_block();
                        let step_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.jump(hdr, &[]);

                        self.b.switch_to_block(hdr);
                        let r = self.b.use_var(r_var);
                        let more = self.b.icmp(IntCC::Ult, r, len);
                        self.b.brif(more, body, &[], done_bb, &[]);

                        self.b.switch_to_block(body);
                        let rp = if elem_lay.size == 0 {
                            ptr
                        } else {
                            let h_r = self.b.binary(BinaryOp::Iadd, head, r);
                            let phys_r = self.b.binary(BinaryOp::Band, h_r, cap_m1);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, phys_r, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        let eref = self.world.tys.reference(elem_ty, false);
                        let keep_v = if self.world.tys.kind(f_ty) == K::Closure {
                            self.call_closure_place_with_pad(f_place, f_ty, &[(V::Scalar(rp), eref)], None, expr)?
                        } else {
                            let fv = self.read(f_place, f_ty)?;
                            self.call_callable_val(fv, f_ty, &[(V::Scalar(rp), eref)], Tys::BOOL, expr)?
                        };
                        if !self.dead() {
                            let keep = self.scalar(keep_v, Tys::BOOL)?;
                            self.b.brif(keep, keep_bb, &[], drop_bb, &[]);
                        }

                        self.b.switch_to_block(keep_bb);
                        let w = self.b.use_var(w_var);
                        let need_mv = self.b.icmp(IntCC::Ne, w, r);
                        self.b.brif(need_mv, move_bb, &[], inc_w_bb, &[]);

                        self.b.switch_to_block(move_bb);
                        if elem_lay.size > 0 {
                            let h_w = self.b.binary(BinaryOp::Iadd, head, w);
                            let phys_w = self.b.binary(BinaryOp::Band, h_w, cap_m1);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let woff = self.b.binary(BinaryOp::Imul, phys_w, es);
                            let woff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, woff);
                            let wp = self.b.binary(BinaryOp::Iadd, ptr, woff_p);
                            self.b.memcpy(wp, rp, es);
                        }
                        self.b.jump(inc_w_bb, &[]);

                        self.b.switch_to_block(inc_w_bb);
                        let nw = self.b.binary(BinaryOp::Iadd, w, one64);
                        self.b.def_var(w_var, nw);
                        self.b.jump(step_bb, &[]);

                        self.b.switch_to_block(drop_bb);
                        if self.needs_drop(elem_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(rp, elem_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(step_bb, &[]);
                        }

                        self.b.switch_to_block(step_bb);
                        let nr = self.b.binary(BinaryOp::Iadd, r, one64);
                        self.b.def_var(r_var, nr);
                        self.b.jump(hdr, &[]);

                        self.b.switch_to_block(done_bb);
                        let final_w = self.b.use_var(w_var);
                        self.b.store(MemFlags::aligned(8), final_w, addr, len_off as i32);
                        if self.needs_drop(f_ty)? {
                            let fa = self.place_addr(f_place, f_ty, expr)?;
                            let pad2 = self.cleanup_pad()?;
                            self.drop_glue(fa, f_ty, pad2)?;
                        }
                        return Ok(Some(V::Zst));
                    }
                    "clear" if values.len() == 1 && rk == K::RefMut && ret_ty == Tys::UNIT => {
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.store(MemFlags::aligned(8), zero, addr, len_off as i32);
                        self.b.store(MemFlags::aligned(8), zero, addr, head_off as i32);
                        if self.needs_drop(elem_ty)? {
                            let one = self.b.iconst(Type::I64, 1);
                            let idx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(idx_var, zero);
                            let loop_hdr = self.b.create_block();
                            let loop_body = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.jump(loop_hdr, &[]);
                            self.b.switch_to_block(loop_hdr);
                            let idx = self.b.use_var(idx_var);
                            let more = self.b.icmp(IntCC::Ult, idx, len);
                            self.b.brif(more, loop_body, &[], done, &[]);
                            self.b.switch_to_block(loop_body);
                            let elem_ptr = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let sum = self.b.binary(BinaryOp::Iadd, head, idx);
                                let wraps = self.b.icmp(IntCC::Uge, sum, cap);
                                let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                                let phys = self.b.select(wraps, wrapped, sum);
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, phys, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, ptr, off_p)
                            };
                            self.drop_glue(elem_ptr, elem_ty, None)?;
                            if !self.dead() {
                                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                                self.b.def_var(idx_var, next);
                                self.b.jump(loop_hdr, &[]);
                            }
                            self.b.switch_to_block(done);
                        }
                        return Ok(Some(V::Zst));
                    }
                    "iter" | "into_iter"
                        if values.len() == 1
                            && self.world.tys.kind(ret_ty) == K::Adt
                            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::collections::vec_deque::iter::Iter"
                            && let Some((i1_off, i1_ty)) = self.field_offset_by_name(ret_ty, "i1")?
                            && let Some((i2_off, i2_ty)) = self.field_offset_by_name(ret_ty, "i2")?
                            && let Some((p1_off, e1_off, _, _)) = self.slice_iter_offsets(i1_ty)?
                            && let Some((p2_off, e2_off, _, _)) = self.slice_iter_offsets(i2_ty)? =>
                    {
                        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let sum = self.b.binary(BinaryOp::Iadd, head, len);
                        let wraps = self.b.icmp(IntCC::Ugt, sum, cap);
                        let s1_end_idx = self.b.select(wraps, cap, sum);
                        let wrap_len = self.b.binary(BinaryOp::Isub, sum, cap);
                        let s2_len = self.b.select(wraps, wrap_len, zero64);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let (s1_ptr, s1_end, s2_ptr, s2_end) = if elem_lay.size == 0 {
                            let s1_len = self.b.binary(BinaryOp::Isub, s1_end_idx, head);
                            let s1_lp = self.b.cast(CastOp::Bitcast, Type::Ptr, s1_len);
                            let s2_lp = self.b.cast(CastOp::Bitcast, Type::Ptr, s2_len);
                            (
                                ptr,
                                self.b.binary(BinaryOp::Iadd, ptr, s1_lp),
                                ptr,
                                self.b.binary(BinaryOp::Iadd, ptr, s2_lp),
                            )
                        } else {
                            let h_off = self.b.binary(BinaryOp::Imul, head, es);
                            let e1_off_b = self.b.binary(BinaryOp::Imul, s1_end_idx, es);
                            let e2_off_b = self.b.binary(BinaryOp::Imul, s2_len, es);
                            let hp = self.b.cast(CastOp::Bitcast, Type::Ptr, h_off);
                            let e1p = self.b.cast(CastOp::Bitcast, Type::Ptr, e1_off_b);
                            let e2p = self.b.cast(CastOp::Bitcast, Type::Ptr, e2_off_b);
                            (
                                self.b.binary(BinaryOp::Iadd, ptr, hp),
                                self.b.binary(BinaryOp::Iadd, ptr, e1p),
                                ptr,
                                self.b.binary(BinaryOp::Iadd, ptr, e2p),
                            )
                        };
                        let lay = self.lay(ret_ty)?;
                        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                        self.b.store(MemFlags::aligned(8), s1_ptr, slot, (i1_off + p1_off) as i32);
                        self.b.store(MemFlags::aligned(8), s1_end, slot, (i1_off + e1_off) as i32);
                        self.b.store(MemFlags::aligned(8), s2_ptr, slot, (i2_off + p2_off) as i32);
                        self.b.store(MemFlags::aligned(8), s2_end, slot, (i2_off + e2_off) as i32);
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                    "clone" if values.len() == 1 && ret_ty == inner_ty => {
                        let alloc_fn = if elem_lay.size > 0 {
                            let Some(af) = self.alloc_import("__rust_alloc") else {
                                return Ok(None);
                            };
                            Some(af)
                        } else {
                            None
                        };
                        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let lay = self.lay(ret_ty)?;
                        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                        self.b.store(MemFlags::aligned(8), zero64, slot, head_off as i32);
                        self.b.store(MemFlags::aligned(8), len, slot, len_off as i32);
                        self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
                        self.b.store(MemFlags::aligned(8), zero64, slot, cap_off as i32);
                        if let Some(afn) = alloc_fn {
                            let has_len = self.b.icmp(IntCC::Ne, len, zero64);
                            let alloc_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(has_len, alloc_bb, &[], done_bb, &[]);
                            self.b.switch_to_block(alloc_bb);
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                            let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                            let new_ptr = self.b.call(afn, &[bytes, al], &[Type::Ptr])[0];
                            self.b.store(MemFlags::aligned(8), new_ptr, slot, ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
                            let cap_m1 = self.b.binary(BinaryOp::Isub, cap, one64);
                            let idx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(idx_var, zero64);
                            let lhdr = self.b.create_block();
                            let lbody = self.b.create_block();
                            self.b.jump(lhdr, &[]);
                            self.b.switch_to_block(lhdr);
                            let i = self.b.use_var(idx_var);
                            let more = self.b.icmp(IntCC::Ult, i, len);
                            self.b.brif(more, lbody, &[], done_bb, &[]);
                            self.b.switch_to_block(lbody);
                            let h_i = self.b.binary(BinaryOp::Iadd, head, i);
                            let phys = self.b.binary(BinaryOp::Band, h_i, cap_m1);
                            let s_off = self.b.binary(BinaryOp::Imul, phys, es);
                            let d_off = self.b.binary(BinaryOp::Imul, i, es);
                            let s_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, s_off);
                            let sp = self.b.binary(BinaryOp::Iadd, ptr, s_off_p);
                            let d_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, d_off);
                            let dp = self.b.binary(BinaryOp::Iadd, new_ptr, d_off_p);
                            if self.is_bitwise_copy(elem_ty) {
                                self.b.memcpy(dp, sp, es);
                            } else if let Some(clone_trait) = self.world.prelude_def("Clone", true)
                                && let Some(clone_def) = self.world.trait_method(clone_trait, "clone")
                            {
                                let eref = self.world.tys.reference(elem_ty, false);
                                let cv = if let Some(v) = self.try_lower_std_method(clone_def, &[(V::Scalar(sp), eref)], elem_ty, expr)? {
                                    v
                                } else {
                                    let cargs = self.world.tys.tuple(&[elem_ty]);
                                    let cabi = self.abi_for(clone_def, cargs, expr)?;
                                    self.call_args(&cabi, &[(V::Scalar(sp), eref)], elem_ty)?
                                };
                                if !self.dead() {
                                    self.store(Place::Mem(dp, None), cv, elem_ty)?;
                                }
                            } else {
                                return Ok(None);
                            }
                            if !self.dead() {
                                let ni = self.b.binary(BinaryOp::Iadd, i, one64);
                                self.b.def_var(idx_var, ni);
                                self.b.jump(lhdr, &[]);
                            }
                            self.b.switch_to_block(done_bb);
                        }
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                    "front" | "front_mut" | "back" | "back_mut"
                        if values.len() == 1
                            && self.world.tys.kind(ret_ty) == K::Adt
                            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty)) =>
                    {
                        let opt_def = self.world.tys.a(ret_ty);
                        if let (Some(some_v), Some(none_v)) =
                            (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                        {
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let zero = self.b.iconst(Type::I64, 0);
                            let is_empty = self.b.icmp(IntCC::Eq, len, zero);
                            let dest = self.dest(ret_ty)?;
                            let none_bb = self.b.create_block();
                            let some_bb = self.b.create_block();
                            let join = self.b.create_block();
                            self.b.brif(is_empty, none_bb, &[], some_bb, &[]);

                            self.b.switch_to_block(some_bb);
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                            let elem_ptr = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                                let phys = if matches!(name.as_str(), "front" | "front_mut") {
                                    head
                                } else {
                                    let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                                    let one = self.b.iconst(Type::I64, 1);
                                    let last = self.b.binary(BinaryOp::Isub, len, one);
                                    let sum = self.b.binary(BinaryOp::Iadd, head, last);
                                    let wraps = self.b.icmp(IntCC::Uge, sum, cap);
                                    let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                                    self.b.select(wraps, wrapped, sum)
                                };
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, phys, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, ptr, off_p)
                            };
                            let sv = self.construct(ret_ty, some_v, &[V::Scalar(elem_ptr)])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(none_bb);
                            let nv = self.construct(ret_ty, none_v, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(join);
                            return match dest {
                                Some(d) => self.read(d, ret_ty).map(Some),
                                None => Ok(Some(V::Zst)),
                            };
                        }
                    }
                    "push_back" | "push_front" if values.len() == 2 && rk == K::RefMut && values[1].1 == elem_ty && ret_ty == Tys::UNIT => {
                        if self.emit_vec_deque_grow_one(addr, head_off, len_off, ptr_off, cap_off, elem_ty)? {
                            let one = self.b.iconst(Type::I64, 1);
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            if elem_lay.size > 0 {
                                let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                                let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let phys = if name == "push_back" {
                                    let sum = self.b.binary(BinaryOp::Iadd, head, len);
                                    let wraps = self.b.icmp(IntCC::Uge, sum, cap);
                                    let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                                    self.b.select(wraps, wrapped, sum)
                                } else {
                                    let zero = self.b.iconst(Type::I64, 0);
                                    let at_zero = self.b.icmp(IntCC::Eq, head, zero);
                                    let cap_m1 = self.b.binary(BinaryOp::Isub, cap, one);
                                    let head_m1 = self.b.binary(BinaryOp::Isub, head, one);
                                    let new_head = self.b.select(at_zero, cap_m1, head_m1);
                                    self.b.store(MemFlags::aligned(8), new_head, addr, head_off as i32);
                                    new_head
                                };
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, phys, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                self.store(Place::Mem(dst, None), values[1].0, elem_ty)?;
                            }
                            let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            return Ok(Some(V::Zst));
                        }
                    }
                    "pop_front" | "pop_back"
                        if values.len() == 1
                            && rk == K::RefMut
                            && self.world.tys.kind(ret_ty) == K::Adt
                            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty)) =>
                    {
                        let opt_def = self.world.tys.a(ret_ty);
                        if let (Some(some_v), Some(none_v)) =
                            (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                        {
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                            let zero = self.b.iconst(Type::I64, 0);
                            let one = self.b.iconst(Type::I64, 1);
                            let is_empty = self.b.icmp(IntCC::Eq, len, zero);
                            let dest = self.dest(ret_ty)?;
                            let none_bb = self.b.create_block();
                            let some_bb = self.b.create_block();
                            let join = self.b.create_block();
                            self.b.brif(is_empty, none_bb, &[], some_bb, &[]);

                            self.b.switch_to_block(some_bb);
                            let new_len = self.b.binary(BinaryOp::Isub, len, one);
                            self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                            let val = if elem_lay.size == 0 {
                                V::Zst
                            } else {
                                let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
                                let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                                let phys = if name == "pop_front" {
                                    let next_h = self.b.binary(BinaryOp::Iadd, head, one);
                                    let wraps = self.b.icmp(IntCC::Uge, next_h, cap);
                                    let new_head = self.b.select(wraps, zero, next_h);
                                    self.b.store(MemFlags::aligned(8), new_head, addr, head_off as i32);
                                    head
                                } else {
                                    let sum = self.b.binary(BinaryOp::Iadd, head, new_len);
                                    let wraps = self.b.icmp(IntCC::Uge, sum, cap);
                                    let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                                    self.b.select(wraps, wrapped, sum)
                                };
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, phys, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                let src = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                                self.read(Place::Mem(src, None), elem_ty)?
                            };
                            let sv = self.construct(ret_ty, some_v, &[val])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(none_bb);
                            let nv = self.construct(ret_ty, none_v, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(join);
                            return match dest {
                                Some(d) => self.read(d, ret_ty).map(Some),
                                None => Ok(Some(V::Zst)),
                            };
                        }
                    }
                    _ => {}
                }
            }
        }

        if values.len() == 1 && name == "to_bits" {
            let f_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let fk = self.world.tys.kind(f_ty);
            if fk == K::F32 && ret_ty == Tys::U32 {
                let fv = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::F32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I32, fv))));
            }
            if fk == K::F64 && self.world.tys.kind(ret_ty) == K::U64 {
                let fv = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::F64, MemFlags::aligned(8), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I64, fv))));
            }
        }
        if values.len() == 1
            && name == "is_empty"
            && rk.is_ref()
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
        {
            let r_ty = self.world.tys.inner(recv_ty);
            let r_def = self.world.tys.a(r_ty);
            if self.world.lang_def("Range") == Some(r_def)
                && let Some(&idx_ty) = self.world.tys.args_of(r_ty).first()
                && self.world.tys.kind(idx_ty).is_int()
                && !matches!(self.world.tys.kind(idx_ty), K::I128 | K::U128)
                && let Some((s_off, _)) = self.adt_field_by_name(r_ty, "start")?
                && let Some((e_off, _)) = self.adt_field_by_name(r_ty, "end")?
            {
                let rp = self.scalar(values[0].0, recv_ty)?;
                let sp = self.ptr_add(rp, s_off);
                let ep = self.ptr_add(rp, e_off);
                let sv = self.read(Place::Mem(sp, None), idx_ty)?;
                let ev = self.read(Place::Mem(ep, None), idx_ty)?;
                let ss = self.scalar(sv, idx_ty)?;
                let es = self.scalar(ev, idx_ty)?;
                let cc = if self.world.tys.kind(idx_ty).is_signed() {
                    IntCC::Sge
                } else {
                    IntCC::Uge
                };
                return Ok(Some(V::Scalar(self.b.icmp(cc, ss, es))));
            }
            if self.world.lang_def("RangeInclusive") == Some(r_def)
                && let Some(&idx_ty) = self.world.tys.args_of(r_ty).first()
                && self.world.tys.kind(idx_ty).is_int()
                && !matches!(self.world.tys.kind(idx_ty), K::I128 | K::U128)
                && let Some((s_off, _)) = self.adt_field_by_name(r_ty, "start")?
                && let Some((e_off, _)) = self.adt_field_by_name(r_ty, "end")?
                && let Some((ex_off, _)) = self.adt_field_by_name(r_ty, "exhausted")?
            {
                let rp = self.scalar(values[0].0, recv_ty)?;
                let sp = self.ptr_add(rp, s_off);
                let ep = self.ptr_add(rp, e_off);
                let sv = self.read(Place::Mem(sp, None), idx_ty)?;
                let ev = self.read(Place::Mem(ep, None), idx_ty)?;
                let ss = self.scalar(sv, idx_ty)?;
                let es = self.scalar(ev, idx_ty)?;
                let ex = self.b.load(Type::I8, MemFlags::aligned(1), rp, ex_off as i32);
                let zero8 = self.b.iconst(Type::I8, 0);
                let is_ex = self.b.icmp(IntCC::Ne, ex, zero8);
                let cc = if self.world.tys.kind(idx_ty).is_signed() {
                    IntCC::Sgt
                } else {
                    IntCC::Ugt
                };
                let gt = self.b.icmp(cc, ss, es);
                return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, is_ex, gt))));
            }
        }
        if rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::cell::once::OnceCell"
        {
            let oc_ty = self.world.tys.inner(recv_ty);
            if let Some(&elem_ty) = self.world.tys.args_of(oc_ty).first()
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            {
                let opt_ty = self.world.tys.adt(opt_def, &[elem_ty]);
                let cell_addr = self.scalar(values[0].0, recv_ty)?;
                let opt_place = Place::Mem(cell_addr, None);
                if name == "get" && values.len() == 1 && self.world.tys.kind(ret_ty) == K::Adt && self.world.tys.a(ret_ty) == opt_def {
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(opt_place, opt_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let fp = self.project_field_any(opt_place, opt_ty, some_v, 0, expr)?;
                    let faddr = self.place_addr(fp, elem_ty, expr)?;
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(faddr)])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                if name == "get_or_init"
                    && values.len() == 2
                    && self.world.tys.kind(ret_ty) == K::Ref
                    && self.world.tys.inner(ret_ty) == elem_ty
                {
                    let cb_ty = values[1].1;
                    let cb_place = self.spill(values[1].0, cb_ty)?;
                    let hit_bb = self.b.create_block();
                    let init_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    if let Some(cond) = self.variant_test(opt_place, opt_ty, some_v)? {
                        self.b.brif(cond, hit_bb, &[], init_bb, &[]);
                    } else {
                        self.b.jump(hit_bb, &[]);
                    }
                    self.b.switch_to_block(hit_bb);
                    if self.needs_drop(cb_ty)? {
                        let ca = self.place_addr(cb_place, cb_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(ca, cb_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(init_bb);
                    let cb_val = self.read(cb_place, cb_ty)?;
                    let init_val = self.call_callable_val(cb_val, cb_ty, &[], elem_ty, expr)?;
                    if !self.dead() {
                        let sv = self.construct(opt_ty, some_v, &[init_val])?;
                        self.store(opt_place, sv, opt_ty)?;
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                    let fp = self.project_field_any(opt_place, opt_ty, some_v, 0, expr)?;
                    let faddr = self.place_addr(fp, elem_ty, expr)?;
                    return Ok(Some(V::Scalar(faddr)));
                }
            }
        }

        if values.len() == 1
            && matches!(name.as_str(), "file" | "line" | "column")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::panic::location::Location"
        {
            let loc_ty = self.world.tys.inner(recv_ty);
            let lp = self.scalar(values[0].0, recv_ty)?;
            if name == "file"
                && self.world.tys.kind(ret_ty).is_ref()
                && self.world.tys.inner(ret_ty) == Tys::STR
                && let Some((f_off, _)) = self.field_offset_by_name(loc_ty, "filename")?
            {
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, f_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), lp, (f_off + 8) as i32);
                return Ok(Some(V::Pair(p, l)));
            }
            if name == "line"
                && ret_ty == Tys::U32
                && let Some((l_off, _)) = self.field_offset_by_name(loc_ty, "line")?
            {
                let v = self.b.load(Type::I32, MemFlags::aligned(4), lp, l_off as i32);
                return Ok(Some(V::Scalar(v)));
            }
            if name == "column"
                && ret_ty == Tys::U32
                && let Some((c_off, _)) = self.field_offset_by_name(loc_ty, "col")?
            {
                let v = self.b.load(Type::I32, MemFlags::aligned(4), lp, c_off as i32);
                return Ok(Some(V::Scalar(v)));
            }
        }
        if values.len() == 1
            && name == "concat"
            && rk.is_ref()
            && let Some((out_ptr_off, out_cap_off, out_len_off, out_elem)) = self.vec_field_offsets(ret_ty)?
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
        {
            let r_inner = self.world.tys.inner(recv_ty);
            let src_slice = if self.world.tys.kind(r_inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(r_inner)))
            } else if self.world.tys.kind(r_inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(r_inner) as u128);
                Some((p, l, self.world.tys.inner(r_inner)))
            } else if let Some((po, _, lo, et)) = self.vec_field_offsets(r_inner)? {
                let a = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), a, po as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), a, lo as i32);
                Some((p, l, et))
            } else {
                None
            };
            if let Some((sptr, slen, item_ty)) = src_slice
                && (self.is_bitwise_copy(out_elem) || (!self.needs_drop(out_elem)? && matches!(self.lay(out_elem)?.repr, Repr::Scalar(_))))
            {
                let item_k = self.world.tys.kind(item_ty);
                let item_lay = self.lay(item_ty)?;
                let out_elem_lay = self.lay(out_elem)?;
                let is_str_item = (item_k.is_ref() && self.world.tys.inner(item_ty) == Tys::STR && out_elem == Tys::U8)
                    || (item_k == K::Adt
                        && self.world.prelude_def("String", true) == Some(self.world.tys.a(item_ty))
                        && out_elem == Tys::U8);
                let is_arr_item = item_k == K::Array && self.world.tys.inner(item_ty) == out_elem;
                let is_slice_item = item_k.is_ref()
                    && self.world.tys.kind(self.world.tys.inner(item_ty)) == K::Slice
                    && self.world.tys.inner(self.world.tys.inner(item_ty)) == out_elem;
                let is_vec_item = item_k == K::Adt
                    && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(item_ty))
                    && self.vec_field_offsets(item_ty)?.is_some_and(|(_, _, _, e)| e == out_elem);
                if is_str_item || is_arr_item || is_slice_item || is_vec_item {
                    let out_lay = self.lay(ret_ty)?;
                    let out_slot = self.slot(out_lay.size.max(1), out_lay.align.max(1))?;
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let dangling = self.b.iconst(Type::Ptr, out_elem_lay.align.max(1) as u128);
                    self.b.store(MemFlags::aligned(8), dangling, out_slot, out_ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), zero64, out_slot, out_cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero64, out_slot, out_len_off as i32);
                    let idx_var = self.b.declare_var(Type::I64);
                    self.b.def_var(idx_var, zero64);
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let done = self.b.create_block();
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    let i = self.b.use_var(idx_var);
                    let more = self.b.icmp(IntCC::Ult, i, slen);
                    self.b.brif(more, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let i_es = self.b.iconst(Type::I64, item_lay.size as u128);
                    let i_off = self.b.binary(BinaryOp::Imul, i, i_es);
                    let i_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i_off);
                    let i_ptr = self.b.binary(BinaryOp::Iadd, sptr, i_off_p);
                    let (ep, el) = if is_arr_item {
                        (i_ptr, self.b.iconst(Type::I64, self.world.tys.b(item_ty) as u128))
                    } else if item_k.is_ref() {
                        (
                            self.b.load(Type::Ptr, MemFlags::aligned(8), i_ptr, 0),
                            self.b.load(Type::I64, MemFlags::aligned(8), i_ptr, 8),
                        )
                    } else if let Some((ipo, _, ilo, _)) = self.vec_field_offsets(item_ty)? {
                        (
                            self.b.load(Type::Ptr, MemFlags::aligned(8), i_ptr, ipo as i32),
                            self.b.load(Type::I64, MemFlags::aligned(8), i_ptr, ilo as i32),
                        )
                    } else {
                        return Ok(None);
                    };
                    let _ = self.emit_vec_grow(out_slot, out_ptr_off, out_cap_off, out_len_off, out_elem, el)?;
                    let cur_p = self.b.load(Type::Ptr, MemFlags::aligned(8), out_slot, out_ptr_off as i32);
                    let cur_l = self.b.load(Type::I64, MemFlags::aligned(8), out_slot, out_len_off as i32);
                    if out_elem_lay.size > 0 {
                        let nz = self.b.icmp(IntCC::Ne, el, zero64);
                        let cp_bb = self.b.create_block();
                        let step_bb = self.b.create_block();
                        self.b.brif(nz, cp_bb, &[], step_bb, &[]);
                        self.b.switch_to_block(cp_bb);
                        let oes = self.b.iconst(Type::I64, out_elem_lay.size as u128);
                        let doff = self.b.binary(BinaryOp::Imul, cur_l, oes);
                        let dbytes = self.b.binary(BinaryOp::Imul, el, oes);
                        let doff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, doff);
                        let dst = self.b.binary(BinaryOp::Iadd, cur_p, doff_p);
                        self.b.memcpy(dst, ep, dbytes);
                        self.b.jump(step_bb, &[]);
                        self.b.switch_to_block(step_bb);
                    }
                    let nl = self.b.binary(BinaryOp::Iadd, cur_l, el);
                    self.b.store(MemFlags::aligned(8), nl, out_slot, out_len_off as i32);
                    let ni = self.b.binary(BinaryOp::Iadd, i, one64);
                    self.b.def_var(idx_var, ni);
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(done);
                    return self.canonical_owned(out_slot, ret_ty).map(Some);
                }
            }
        }
        if values.len() == 1
            && name == "align_to"
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Slice
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 3
        {
            let t_ty = self.world.tys.inner(self.world.tys.inner(recv_ty));
            let mid_ref = self.world.tys.arg(ret_ty, 1);
            if self.world.tys.kind(mid_ref).is_ref() && self.world.tys.kind(self.world.tys.inner(mid_ref)) == K::Slice {
                let u_ty = self.world.tys.inner(self.world.tys.inner(mid_ref));
                let t_lay = self.lay(t_ty)?;
                let u_lay = self.lay(u_ty)?;
                if t_lay.size > 0 && u_lay.size > 0 {
                    let (ptr, len) = self.pair(values[0].0, recv_ty)?;
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let t_sz = self.b.iconst(Type::I64, t_lay.size as u128);
                    let u_sz = self.b.iconst(Type::I64, u_lay.size as u128);
                    let u_al = self.b.iconst(Type::I64, u_lay.align.max(1) as u128);
                    let u_al_m1 = self.b.iconst(Type::I64, (u_lay.align.max(1) - 1) as u128);
                    let byte_len = self.b.binary(BinaryOp::Imul, len, t_sz);
                    let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
                    let mis = self.b.binary(BinaryOp::Band, ptr_i, u_al_m1);
                    let need_pre = self.b.icmp(IntCC::Ne, mis, zero64);
                    let diff_al = self.b.binary(BinaryOp::Isub, u_al, mis);
                    let pre_bytes_raw = self.b.select(need_pre, diff_al, zero64);
                    let fits_pre = self.b.icmp(IntCC::Ule, pre_bytes_raw, byte_len);
                    let pre_bytes = self.b.select(fits_pre, pre_bytes_raw, byte_len);
                    let rem_bytes = self.b.binary(BinaryOp::Isub, byte_len, pre_bytes);
                    let mid_len = self.b.binary(BinaryOp::Udiv, rem_bytes, u_sz);
                    let mid_bytes = self.b.binary(BinaryOp::Imul, mid_len, u_sz);
                    let suf_bytes = self.b.binary(BinaryOp::Isub, rem_bytes, mid_bytes);
                    let pre_len = self.b.binary(BinaryOp::Udiv, pre_bytes, t_sz);
                    let suf_len = self.b.binary(BinaryOp::Udiv, suf_bytes, t_sz);
                    let pre_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pre_bytes);
                    let mid_ptr = self.b.binary(BinaryOp::Iadd, ptr, pre_p);
                    let mid_p = self.b.cast(CastOp::Bitcast, Type::Ptr, mid_bytes);
                    let suf_ptr = self.b.binary(BinaryOp::Iadd, mid_ptr, mid_p);
                    let (tlay, _) = self.field_layout(ret_ty, NONE)?;
                    let tslot = self.slot(tlay.size.max(1), tlay.align.max(1))?;
                    let a0 = self.ptr_add(tslot, tlay.offsets[0]);
                    let a1 = self.ptr_add(tslot, tlay.offsets[1]);
                    let a2 = self.ptr_add(tslot, tlay.offsets[2]);
                    self.store(Place::Mem(a0, None), V::Pair(ptr, pre_len), self.world.tys.arg(ret_ty, 0))?;
                    self.store(Place::Mem(a1, None), V::Pair(mid_ptr, mid_len), mid_ref)?;
                    self.store(Place::Mem(a2, None), V::Pair(suf_ptr, suf_len), self.world.tys.arg(ret_ty, 2))?;
                    return self.canonical_owned(tslot, ret_ty).map(Some);
                }
            }
        }

        if values.len() == 1
            && name == "into_bytes"
            && rk == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(recv_ty))
            && self.vec_field_offsets(ret_ty)?.is_some()
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(place, recv_ty, expr)?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }

        if values.len() == 1
            && matches!(name.as_str(), "to_vec" | "to_owned" | "to_string")
            && rk.is_ref()
            && self.vec_field_offsets(ret_ty)?.is_some()
        {
            let mut rval = values[0].0;
            let mut rty = recv_ty;
            while self.world.tys.kind(rty).is_ref() && self.world.tys.kind(self.world.tys.inner(rty)).is_ref() {
                let p = self.scalar(rval, rty)?;
                rty = self.world.tys.inner(rty);
                rval = self.read(Place::Mem(p, None), rty)?;
            }
            let inner = self.world.tys.inner(rty);
            if matches!(self.world.tys.kind(inner), K::Slice | K::Str) {
                let (ptr, len) = self.pair(rval, rty)?;
                return self.alloc_vec_from_slice(ptr, len, ret_ty, expr);
            }
            if let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(rval, rty)?;
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                return self.alloc_vec_from_slice(ptr, len, ret_ty, expr);
            }
            if name == "to_string"
                && self.world.tys.kind(inner) == K::Adt
                && self.world.path_small(self.world.tys.a(inner)) == "alloc::borrow::Cow"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            {
                let cow_def = self.world.tys.a(inner);
                self.world.load_adt(cow_def);
                if let Some(bor_v) = self.adt_variant_by_name(cow_def, "Borrowed")
                    && let Some(own_v) = self.adt_variant_by_name(cow_def, "Owned")
                {
                    let (bor_lay, bor_ftys) = self.field_layout(inner, bor_v)?;
                    let (own_lay, own_ftys) = self.field_layout(inner, own_v)?;
                    if bor_ftys.len() == 1
                        && self.world.tys.kind(bor_ftys[0]).is_ref()
                        && self.world.tys.inner(bor_ftys[0]) == Tys::STR
                        && own_ftys.len() == 1
                        && self.alloc_import("__rust_alloc").is_some()
                        && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(ret_ty)?
                    {
                        let paddr = self.scalar(rval, rty)?;
                        let place = Place::Mem(paddr, None);
                        let dest = self.dest(ret_ty)?;
                        let own_bb = self.b.create_block();
                        let bor_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(is_own) = self.variant_test(place, inner, own_v)? {
                            self.b.brif(is_own, own_bb, &[], bor_bb, &[]);
                        } else {
                            self.b.jump(own_bb, &[]);
                        }
                        self.b.switch_to_block(own_bb);
                        let oaddr = self.ptr_add(paddr, own_lay.offsets[0]);
                        let optr = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, ptr_off as i32);
                        let olen = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, len_off as i32);
                        let Some(ov) = self.alloc_vec_from_slice(optr, olen, ret_ty, expr)? else {
                            return Ok(None);
                        };
                        if let Some(d) = dest {
                            self.store(d, ov, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(bor_bb);
                        let baddr = self.ptr_add(paddr, bor_lay.offsets[0]);
                        let bv = self.read(Place::Mem(baddr, None), bor_ftys[0])?;
                        let (bptr, blen) = self.pair(bv, bor_ftys[0])?;
                        let Some(sv) = self.alloc_vec_from_slice(bptr, blen, ret_ty, expr)? else {
                            return Ok(None);
                        };
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
            }
            if name == "to_string"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
                && let Some(v) = self.try_lower_display_to_string((rval, rty), ret_ty, expr)?
            {
                return Ok(Some(v));
            }
        }

        if values.len() == 1 && name == "len" && rk.is_ref() && ret_ty == Tys::USIZE {
            let mut bval = values[0].0;
            let mut bty = recv_ty;
            while self.world.tys.kind(bty).is_ref() && self.world.tys.kind(self.world.tys.inner(bty)).is_ref() {
                let p = self.scalar(bval, bty)?;
                let next_ty = self.world.tys.inner(bty);
                bval = self.read(Place::Mem(p, None), next_ty)?;
                bty = next_ty;
            }
            let box_ty = self.world.tys.inner(bty);
            if self.world.tys.kind(box_ty) == K::Adt
                && (self.world.lang_def("owned_box") == Some(self.world.tys.a(box_ty))
                    || self.world.path_small(self.world.tys.a(box_ty)) == "alloc::boxed::Box")
                && let Some(&box_inner) = self.world.tys.args_of(box_ty).first()
                && self.world.tys.kind(box_inner) == K::Adt
            {
                let box_adt = self.world.tys.a(box_inner);
                let box_args = self.world.tys.args_of(box_inner).to_vec();
                let mut found_len = None;
                if let Some(methods) = self.world.inherent.get(&box_adt) {
                    for &m in methods {
                        if self.world.name(m) == "len" {
                            found_len = Some(m);
                            break;
                        }
                    }
                }
                if let Some(len_def) = found_len {
                    let len_args = self.world.tys.tuple(&box_args);
                    if !self.world.ext.def_src.contains_key(&len_def) || self.world.ext_mono(len_def, len_args).is_some() {
                        let baddr = self.scalar(bval, bty)?;
                        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), baddr, 0);
                        let inner_ref = self.world.tys.reference(box_inner, false);
                        let abi = self.abi_for(len_def, len_args, expr)?;
                        return self.call_args(&abi, &[(V::Scalar(inner_ptr), inner_ref)], ret_ty).map(Some);
                    }
                }
            }
        }

        if values.len() == 1 && matches!(name.as_str(), "borrow" | "borrow_mut") && rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if let Some((cb_off, cv_off, cell_elem)) = self.ref_cell_offsets(inner)?
                && let Some((gv_off, gb_off, guard_elem, is_mut)) = self.ref_guard_offsets(ret_ty)?
                && self.world.normalize_deep(cell_elem) == self.world.normalize_deep(guard_elem)
                && is_mut == (name == "borrow_mut")
                && !self.is_truly_unsized(guard_elem)?
            {
                let cell_addr = self.scalar(values[0].0, recv_ty)?;
                let b_addr = if cb_off == 0 {
                    cell_addr
                } else {
                    let o = self.b.iconst(Type::Ptr, cb_off as u128);
                    self.b.binary(BinaryOp::Iadd, cell_addr, o)
                };
                let v_addr = if cv_off == 0 {
                    cell_addr
                } else {
                    let o = self.b.iconst(Type::Ptr, cv_off as u128);
                    self.b.binary(BinaryOp::Iadd, cell_addr, o)
                };
                let cur = self.b.load(Type::I64, MemFlags::aligned(8), b_addr, 0);
                let zero = self.b.iconst(Type::I64, 0);
                let ok_bb = self.b.create_block();
                let fail_bb = self.b.create_block();
                if is_mut {
                    let free = self.b.icmp(IntCC::Eq, cur, zero);
                    self.b.brif(free, ok_bb, &[], fail_bb, &[]);
                    self.b.switch_to_block(fail_bb);
                    self.b.set_cold(fail_bb);
                    self.emit_panic_msg(None, "already borrowed", expr)?;
                    self.b.switch_to_block(ok_bb);
                    let neg_one = self.b.iconst(Type::I64, (-1i64 as u64) as u128);
                    self.b.store(MemFlags::aligned(8), neg_one, b_addr, 0);
                } else {
                    let one = self.b.iconst(Type::I64, 1);
                    let next = self.b.binary(BinaryOp::Iadd, cur, one);
                    let ok = self.b.icmp(IntCC::Sgt, next, zero);
                    self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                    self.b.switch_to_block(fail_bb);
                    self.b.set_cold(fail_bb);
                    self.emit_panic_msg(None, "already mutably borrowed", expr)?;
                    self.b.switch_to_block(ok_bb);
                    self.b.store(MemFlags::aligned(8), next, b_addr, 0);
                }
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                self.b.store(MemFlags::aligned(8), v_addr, slot, gv_off as i32);
                self.b.store(MemFlags::aligned(8), b_addr, slot, gb_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }

        if values.len() == 1
            && matches!(name.as_str(), "try_borrow" | "try_borrow_mut")
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
        {
            let res_args = self.world.tys.args_of(ret_ty).to_vec();
            let inner = self.world.tys.inner(recv_ty);
            if res_args.len() == 2
                && let Some((cb_off, cv_off, cell_elem)) = self.ref_cell_offsets(inner)?
                && let Some((gv_off, gb_off, guard_elem, is_mut)) = self.ref_guard_offsets(res_args[0])?
                && self.world.normalize_deep(cell_elem) == self.world.normalize_deep(guard_elem)
                && is_mut == (name == "try_borrow_mut")
                && !self.is_truly_unsized(guard_elem)?
            {
                let res_def = self.world.tys.a(ret_ty);
                let ok_ty = res_args[0];
                let err_ty = res_args[1];
                let err_lay = self.lay(err_ty)?;
                if err_lay.size == 0
                    && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                    && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                {
                    let cell_addr = self.scalar(values[0].0, recv_ty)?;
                    let b_addr = self.ptr_add(cell_addr, cb_off);
                    let v_addr = self.ptr_add(cell_addr, cv_off);
                    let cur = self.b.load(Type::I64, MemFlags::aligned(8), b_addr, 0);
                    let zero = self.b.iconst(Type::I64, 0);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if is_mut {
                        let free = self.b.icmp(IntCC::Eq, cur, zero);
                        self.b.brif(free, ok_bb, &[], err_bb, &[]);
                        self.b.switch_to_block(ok_bb);
                        let neg_one = self.b.iconst(Type::I64, (-1i64 as u64) as u128);
                        self.b.store(MemFlags::aligned(8), neg_one, b_addr, 0);
                    } else {
                        let one = self.b.iconst(Type::I64, 1);
                        let next = self.b.binary(BinaryOp::Iadd, cur, one);
                        let ok = self.b.icmp(IntCC::Sgt, next, zero);
                        self.b.brif(ok, ok_bb, &[], err_bb, &[]);
                        self.b.switch_to_block(ok_bb);
                        self.b.store(MemFlags::aligned(8), next, b_addr, 0);
                    }
                    let glay = self.lay(ok_ty)?;
                    let gslot = self.slot(glay.size.max(1), glay.align)?;
                    self.b.store(MemFlags::aligned(8), v_addr, gslot, gv_off as i32);
                    self.b.store(MemFlags::aligned(8), b_addr, gslot, gb_off as i32);
                    let gv = self.canonical_owned(gslot, ok_ty)?;
                    let ok_val = self.construct(ret_ty, ok_v, &[gv])?;
                    if let Some(d) = dest {
                        self.store(d, ok_val, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    let err_val = self.construct(ret_ty, err_v, &[V::Zst])?;
                    if let Some(d) = dest {
                        self.store(d, err_val, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if values.len() == 1
            && name == "into_boxed_slice"
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(recv_ty)?
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::boxed::Box"
        {
            let elem_lay = self.lay(elem_ty)?;
            let vp = self.spill(values[0].0, recv_ty)?;
            let va = self.place_addr(vp, recv_ty, expr)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), va, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), va, cap_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), va, len_off as i32);
            if elem_lay.size == 0 {
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                return Ok(Some(V::Pair(dangling, len)));
            }
            if let (Some(realloc_fn), Some(dealloc_fn)) = (self.alloc_import("__rust_realloc"), self.alloc_import("__rust_dealloc")) {
                let zero64 = self.b.iconst(Type::I64, 0);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let out_ptr = self.b.declare_var(Type::Ptr);
                self.b.def_var(out_ptr, ptr);
                let eq_cap = self.b.icmp(IntCC::Eq, len, cap);
                let shrink_bb = self.b.create_block();
                let empty_bb = self.b.create_block();
                let realloc_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(eq_cap, done_bb, &[], shrink_bb, &[]);

                self.b.switch_to_block(shrink_bb);
                let is_empty = self.b.icmp(IntCC::Eq, len, zero64);
                self.b.brif(is_empty, empty_bb, &[], realloc_bb, &[]);

                self.b.switch_to_block(empty_bb);
                let old_bytes = self.b.binary(BinaryOp::Imul, cap, es);
                self.b.call(dealloc_fn, &[ptr, old_bytes, al], &[]);
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                self.b.def_var(out_ptr, dangling);
                self.b.jump(done_bb, &[]);

                self.b.switch_to_block(realloc_bb);
                let old_bytes2 = self.b.binary(BinaryOp::Imul, cap, es);
                let new_bytes = self.b.binary(BinaryOp::Imul, len, es);
                let np = self.b.call(realloc_fn, &[ptr, old_bytes2, al, new_bytes], &[Type::Ptr])[0];
                self.b.def_var(out_ptr, np);
                self.b.jump(done_bb, &[]);

                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Pair(self.b.use_var(out_ptr), len)));
            }
        }

        if values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::ffi::c_str::CStr"
        {
            if name == "as_ptr" && self.world.tys.kind(ret_ty).is_ptr() {
                let (ptr, _) = self.pair(values[0].0, recv_ty)?;
                return Ok(Some(V::Scalar(ptr)));
            }
            if name == "to_bytes" && self.world.tys.kind(ret_ty).is_ref() {
                let (ptr, len) = self.pair(values[0].0, recv_ty)?;
                let one64 = self.b.iconst(Type::I64, 1);
                let blen = self.b.binary(BinaryOp::Isub, len, one64);
                return Ok(Some(V::Pair(ptr, blen)));
            }
            if name == "to_bytes_with_nul" && self.world.tys.kind(ret_ty).is_ref() {
                let (ptr, len) = self.pair(values[0].0, recv_ty)?;
                return Ok(Some(V::Pair(ptr, len)));
            }
        }

        if values.len() == 1
            && name == "len"
            && ret_ty == Tys::USIZE
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "alloc::boxed::Box"
        {
            let box_ty = self.world.tys.inner(recv_ty);
            let box_inner = self.world.tys.arg(box_ty, 0);
            if matches!(self.world.tys.kind(box_inner), K::Slice | K::Str) {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Scalar(len)));
            }
        }

        if values.len() == 2 && name == "write_volatile" && rk.is_ptr() && ret_ty == Tys::UNIT {
            let dst = self.scalar(values[0].0, recv_ty)?;
            self.store(Place::Mem(dst, None), values[1].0, values[1].1)?;
            return Ok(Some(V::Zst));
        }

        if !self.world.exported
            && values.len() == 1
            && name == "type_id"
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::any::TypeId"
        {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) != K::Dyn {
                let (lo, hi) = self.type_id_u128(inner);
                let lop = self.b.iconst(Type::Ptr, lo as u128);
                let hip = self.b.iconst(Type::Ptr, hi as u128);
                return Ok(Some(V::Pair(lop, hip)));
            }
        }

        if !self.world.exported
            && values.len() == 1
            && matches!(name.as_str(), "downcast_ref" | "downcast_mut" | "is")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Dyn
            && self
                .world
                .dyn_principal_trait(self.world.tys.a(self.world.tys.inner(recv_ty)))
                .is_some_and(|(td, _)| self.world.path_small(td) == "core::any::Any")
        {
            let target_ty = if name == "is" {
                let cargs = self.node_args(expr);
                if cargs.is_none() || self.world.tys.args_of(cargs).is_empty() {
                    None
                } else {
                    Some(self.world.tys.args_of(cargs)[0])
                }
            } else if self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 1
                && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)).is_ref()
            {
                Some(self.world.tys.inner(self.world.tys.arg(ret_ty, 0)))
            } else {
                None
            };
            if let Some(t_ty) = target_ty {
                let (data_ptr, vtable_ptr) = self.pair(values[0].0, recv_ty)?;
                let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, 24);
                let tid_sig = Signature::new(&[Type::Ptr], &[Type::Ptr, Type::Ptr]);
                let sig_id = self.module.add_sig(tid_sig);
                let res_vals = self.b.call_indirect(sig_id, fn_ptr, &[data_ptr], &[Type::Ptr, Type::Ptr]);
                let (want_lo, want_hi) = self.type_id_u128(t_ty);
                let wlo = self.b.iconst(Type::Ptr, want_lo as u128);
                let whi = self.b.iconst(Type::Ptr, want_hi as u128);
                let eq_lo = self.b.icmp(IntCC::Eq, res_vals[0], wlo);
                let eq_hi = self.b.icmp(IntCC::Eq, res_vals[1], whi);
                let eq = self.b.binary(BinaryOp::Band, eq_lo, eq_hi);
                if name == "is" {
                    return Ok(Some(V::Scalar(eq)));
                }
                let opt_def = self.world.tys.a(ret_ty);
                if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                {
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(eq, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(data_ptr)])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if values.len() == 1 && name == "into_inner" && rk == K::Adt {
            let p = self.world.path_small(self.world.tys.a(recv_ty));
            if matches!(p.as_str(), "core::cell::UnsafeCell" | "core::cell::Cell" | "core::cell::RefCell")
                && let Some((v_off, v_ty)) = self.adt_field_by_name(recv_ty, "value")?
            {
                let place = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(place, recv_ty, expr)?;
                let v_addr = self.ptr_add(addr, v_off);
                if v_ty == ret_ty {
                    return self.read(Place::Mem(v_addr, None), ret_ty).map(Some);
                }
                if let Some((iv_off, iv_ty)) = self.adt_field_by_name(v_ty, "value")?
                    && iv_ty == ret_ty
                {
                    let iv_addr = self.ptr_add(v_addr, iv_off);
                    return self.read(Place::Mem(iv_addr, None), ret_ty).map(Some);
                }
            }
        }

        if values.len() == 1 && matches!(name.as_str(), "deref" | "deref_mut") && rk.is_ref() && self.world.tys.kind(ret_ty).is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if let Some((v_off, _, _, _)) = self.ref_guard_offsets(inner)? {
                let guard_addr = self.scalar(values[0].0, recv_ty)?;
                let v_addr = if v_off == 0 {
                    guard_addr
                } else {
                    let o = self.b.iconst(Type::Ptr, v_off as u128);
                    self.b.binary(BinaryOp::Iadd, guard_addr, o)
                };
                return self.read(Place::Mem(v_addr, None), ret_ty).map(Some);
            }
            if name == "deref"
                && self.world.tys.kind(inner) == K::Adt
                && self.world.path_small(self.world.tys.a(inner)) == "alloc::borrow::Cow"
                && let Some((p, l, _)) = self.extract_slice_pair(values[0].0, recv_ty, inner)?
            {
                let ret_inner = self.world.tys.inner(ret_ty);
                if ret_inner == Tys::STR || self.world.tys.kind(ret_inner) == K::Slice {
                    return Ok(Some(V::Pair(p, l)));
                }
            }
        }

        if values.len() == 1
            && matches!(name.as_str(), "assume_init_ref" | "assume_init_mut" | "as_ptr" | "as_mut_ptr")
            && rk.is_ref()
            && (self.world.tys.kind(ret_ty).is_ref() || self.world.tys.kind(ret_ty).is_ptr())
        {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Adt
                && self.world.path_eq(self.world.tys.a(inner), "core::mem::maybe_uninit::MaybeUninit")
                && self.world.tys.args_of(inner).last() == Some(&self.world.tys.inner(ret_ty))
            {
                return Ok(Some(values[0].0));
            }
        }
        if values.len() == 1
            && name == "assume_init"
            && rk == K::Adt
            && self
                .world
                .path_eq(self.world.tys.a(recv_ty), "core::mem::maybe_uninit::MaybeUninit")
            && self.world.tys.args_of(recv_ty).last() == Some(&ret_ty)
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(place, recv_ty, expr)?;
            return self.read(Place::Mem(addr, None), ret_ty).map(Some);
        }

        if values.len() == 2 && name == "write" && rk == K::RefMut && self.world.tys.kind(ret_ty) == K::RefMut {
            let inner = self.world.tys.inner(recv_ty);
            let elem_ty = self.world.tys.inner(ret_ty);
            if self.world.tys.kind(inner) == K::Adt
                && self.world.path_small(self.world.tys.a(inner)) == "core::mem::maybe_uninit::MaybeUninit"
                && self.world.tys.args_of(inner).last() == Some(&elem_ty)
                && values[1].1 == elem_ty
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                self.store(Place::Mem(addr, None), values[1].0, elem_ty)?;
                return Ok(Some(V::Scalar(addr)));
            }
        }

        if values.len() == 2
            && name == "select_nth_unstable"
            && rk == K::RefMut
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 3
        {
            let inner = self.world.tys.inner(recv_ty);
            let slice_info = if self.world.tys.kind(inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(inner)))
            } else if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Some((p, l, self.world.tys.inner(inner)))
            } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Some((p, l, elem_ty))
            } else {
                None
            };
            if let Some((ptr, len, elem_ty)) = slice_info
                && self.is_inline_total_ord(elem_ty)
            {
                let elem_lay = self.lay(elem_ty)?;
                if elem_lay.size > 0 {
                    self.emit_heapsort(ptr, len, elem_ty, expr)?;
                }
                let idx = self.scalar(values[1].0, Tys::USIZE)?;
                let one64 = self.b.iconst(Type::I64, 1);
                let idx1 = self.b.binary(BinaryOp::Iadd, idx, one64);
                let right_len = self.b.binary(BinaryOp::Isub, len, idx1);
                let (mid_ptr, right_ptr) = if elem_lay.size == 0 {
                    (ptr, ptr)
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let mo = self.b.binary(BinaryOp::Imul, idx, es);
                    let mo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, mo);
                    let ro = self.b.binary(BinaryOp::Imul, idx1, es);
                    let ro_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ro);
                    (self.b.binary(BinaryOp::Iadd, ptr, mo_p), self.b.binary(BinaryOp::Iadd, ptr, ro_p))
                };
                return self
                    .construct(ret_ty, 0, &[V::Pair(ptr, idx), V::Scalar(mid_ptr), V::Pair(right_ptr, right_len)])
                    .map(Some);
            }
        }

        if values.len() == 1 && matches!(name.as_str(), "sort" | "sort_unstable") && rk == K::RefMut && ret_ty == Tys::UNIT {
            let inner = self.world.tys.inner(recv_ty);
            let slice_info = if self.world.tys.kind(inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(inner)))
            } else if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Some((p, l, self.world.tys.inner(inner)))
            } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Some((p, l, elem_ty))
            } else {
                None
            };
            if let Some((ptr, len, elem_ty)) = slice_info {
                let elem_lay = self.lay(elem_ty)?;
                if elem_lay.size == 0 {
                    return Ok(Some(V::Zst));
                }
                if name == "sort_unstable" {
                    self.emit_heapsort(ptr, len, elem_ty, expr)?;
                } else {
                    self.emit_insertion_sort(ptr, len, elem_ty, expr)?;
                }
                return Ok(Some(V::Zst));
            }
        }

        if values.len() == 1 && name == "reverse" && rk == K::RefMut && ret_ty == Tys::UNIT {
            let inner = self.world.tys.inner(recv_ty);
            let slice_info = if self.world.tys.kind(inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(inner)))
            } else if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Some((p, l, self.world.tys.inner(inner)))
            } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Some((p, l, elem_ty))
            } else {
                None
            };
            if let Some((ptr, len, elem_ty)) = slice_info {
                let elem_lay = self.lay(elem_ty)?;
                if elem_lay.size == 0 {
                    return Ok(Some(V::Zst));
                }
                let tmp = self.slot(elem_lay.size, elem_lay.align)?;
                let elem_sz = self.b.iconst(Type::I64, elem_lay.size as u128);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let non_empty = self.b.icmp(IntCC::Ugt, len, one);
                let init_bb = self.b.create_block();
                let hdr_bb = self.b.create_block();
                let body_bb = self.b.create_block();
                let exit_bb = self.b.create_block();
                self.b.brif(non_empty, init_bb, &[], exit_bb, &[]);
                self.b.switch_to_block(init_bb);
                let lo_var = self.b.declare_var(Type::I64);
                let hi_var = self.b.declare_var(Type::I64);
                let last = self.b.binary(BinaryOp::Isub, len, one);
                self.b.def_var(lo_var, zero);
                self.b.def_var(hi_var, last);
                self.b.jump(hdr_bb, &[]);
                self.b.switch_to_block(hdr_bb);
                let lo = self.b.use_var(lo_var);
                let hi = self.b.use_var(hi_var);
                let more = self.b.icmp(IntCC::Ult, lo, hi);
                self.b.brif(more, body_bb, &[], exit_bb, &[]);
                self.b.switch_to_block(body_bb);
                let mul_a = self.b.binary(BinaryOp::Imul, lo, elem_sz);
                let off_a = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_a);
                let ptr_a = self.b.binary(BinaryOp::Iadd, ptr, off_a);
                let mul_b = self.b.binary(BinaryOp::Imul, hi, elem_sz);
                let off_b = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_b);
                let ptr_b = self.b.binary(BinaryOp::Iadd, ptr, off_b);
                self.b.memcpy(tmp, ptr_a, elem_sz);
                self.b.memcpy(ptr_a, ptr_b, elem_sz);
                self.b.memcpy(ptr_b, tmp, elem_sz);
                let nlo = self.b.binary(BinaryOp::Iadd, lo, one);
                let nhi = self.b.binary(BinaryOp::Isub, hi, one);
                self.b.def_var(lo_var, nlo);
                self.b.def_var(hi_var, nhi);
                self.b.jump(hdr_bb, &[]);
                self.b.switch_to_block(exit_bb);
                return Ok(Some(V::Zst));
            }
        }

        if values.len() == 1
            && matches!(name.as_str(), "first" | "first_mut" | "last" | "last_mut")
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
        {
            let inner = self.world.tys.inner(recv_ty);
            let slice_info = if self.world.tys.kind(inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(inner)))
            } else if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Some((p, l, self.world.tys.inner(inner)))
            } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Some((p, l, elem_ty))
            } else {
                None
            };
            if let Some((ptr, len, elem_ty)) = slice_info {
                let opt_def = self.world.tys.a(ret_ty);
                let some_v = self
                    .adt_variant_by_name(opt_def, "Some")
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let none_v = self
                    .adt_variant_by_name(opt_def, "None")
                    .ok_or(Error::Unsupported("Option::None", expr))?;
                let zero = self.b.iconst(Type::I64, 0);
                let empty = self.b.icmp(IntCC::Eq, len, zero);
                let dest = self.dest(ret_ty)?;
                let none_bb = self.b.create_block();
                let some_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(empty, none_bb, &[], some_bb, &[]);
                self.b.switch_to_block(some_bb);
                let elem_ptr = if name == "first" || name == "first_mut" {
                    ptr
                } else {
                    let elem_lay = self.lay(elem_ty)?;
                    if elem_lay.size == 0 {
                        ptr
                    } else {
                        let one = self.b.iconst(Type::I64, 1);
                        let last_i = self.b.binary(BinaryOp::Isub, len, one);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, last_i, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    }
                };
                let sval = self.construct(ret_ty, some_v, &[V::Scalar(elem_ptr)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "get" | "get_mut" | "get_unchecked" | "get_unchecked_mut")
            && rk.is_ref()
            && values[1].1 == Tys::USIZE
        {
            let inner = self.world.tys.inner(recv_ty);
            let slice_info = if self.world.tys.kind(inner) == K::Slice {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                Some((p, l, self.world.tys.inner(inner)))
            } else if self.world.tys.kind(inner) == K::Array {
                let p = self.scalar(values[0].0, recv_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Some((p, l, self.world.tys.inner(inner)))
            } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Some((p, l, elem_ty))
            } else {
                None
            };
            if let Some((ptr, len, elem_ty)) = slice_info {
                let idx = self.scalar(values[1].0, Tys::USIZE)?;
                let elem_lay = self.lay(elem_ty)?;
                if matches!(name.as_str(), "get_unchecked" | "get_unchecked_mut")
                    && self.world.tys.kind(ret_ty).is_ref()
                    && self.world.tys.inner(ret_ty) == elem_ty
                {
                    let elem_ptr = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, idx, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    return Ok(Some(V::Scalar(elem_ptr)));
                }
                if matches!(name.as_str(), "get" | "get_mut")
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                    && self
                        .world
                        .tys
                        .args_of(ret_ty)
                        .last()
                        .copied()
                        .is_some_and(|t| self.world.tys.kind(t).is_ref() && self.world.tys.inner(t) == elem_ty)
                {
                    let opt_def = self.world.tys.a(ret_ty);
                    let some_v = self
                        .adt_variant_by_name(opt_def, "Some")
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    let none_v = self
                        .adt_variant_by_name(opt_def, "None")
                        .ok_or(Error::Unsupported("Option::None", expr))?;
                    let in_bounds = self.b.icmp(IntCC::Ult, idx, len);
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(in_bounds, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let elem_ptr = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, idx, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    let sval = self.construct(ret_ty, some_v, &[V::Scalar(elem_ptr)])?;
                    if let Some(d) = dest {
                        self.store(d, sval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let nval = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "get" | "get_mut")
            && rk.is_ref()
            && self.world.tys.kind(values[1].1) == K::Adt
            && let Some(val) = self.try_lower_slice_range_get(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }
        if values.len() == 2
            && matches!(name.as_str(), "get_unchecked" | "get_unchecked_mut")
            && rk.is_ref()
            && self.world.tys.kind(values[1].1) == K::Adt
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some(val) = self.try_lower_slice_range_get_unchecked(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(val));
        }

        if let Some(val) = self.try_lower_option_result_method(&name, values, ret_ty, expr)? {
            return Ok(Some(val));
        }

        if rk.is_ptr() {
            let pointee = self.world.tys.inner(recv_ty);
            let rlay = self.lay(recv_ty)?;
            if matches!(rlay.repr, Repr::Scalar(_)) {
                let ptr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "cast" if values.len() == 1 && self.world.tys.kind(ret_ty).is_ptr() => {
                        return Ok(Some(V::Scalar(ptr)));
                    }
                    "is_null" if values.len() == 1 && ret_ty == Tys::BOOL => {
                        let zero = self.b.iconst(Type::Ptr, 0);
                        return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, ptr, zero))));
                    }
                    "offset_from" if values.len() == 2 && ret_ty == Tys::ISIZE && self.world.tys.kind(values[1].1).is_ptr() => {
                        let play = self.lay(pointee)?;
                        if play.size > 0 {
                            let origin = self.scalar(values[1].0, values[1].1)?;
                            let i1 = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
                            let i2 = self.b.cast(CastOp::Bitcast, Type::I64, origin);
                            let diff = self.b.binary(BinaryOp::Isub, i1, i2);
                            let out = if play.size == 1 {
                                diff
                            } else {
                                let es = self.b.iconst(Type::I64, play.size as u128);
                                self.b.binary(BinaryOp::Sdiv, diff, es)
                            };
                            return Ok(Some(V::Scalar(out)));
                        }
                    }
                    "add" | "wrapping_add" | "sub" | "wrapping_sub" | "offset"
                        if values.len() == 2 && self.world.tys.kind(ret_ty).is_ptr() =>
                    {
                        let count = self.scalar(values[1].0, values[1].1)?;
                        let play = self.lay(pointee)?;
                        if play.size == 0 {
                            return Ok(Some(V::Scalar(ptr)));
                        }
                        let es = self.b.iconst(Type::I64, play.size as u128);
                        let bytes = self.b.binary(BinaryOp::Imul, count, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, bytes);
                        let res = if name.contains("sub") {
                            self.b.binary(BinaryOp::Isub, ptr, off_p)
                        } else {
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        return Ok(Some(V::Scalar(res)));
                    }
                    "read" | "read_unaligned" | "read_volatile" if values.len() == 1 && ret_ty == pointee => {
                        return self.read(Place::Mem(ptr, None), ret_ty).map(Some);
                    }
                    "write" | "write_unaligned" | "write_volatile" if values.len() == 2 && ret_ty == Tys::UNIT => {
                        self.store(Place::Mem(ptr, None), values[1].0, values[1].1)?;
                        return Ok(Some(V::Zst));
                    }
                    _ => {}
                }
            }
        }

        if values.len() == 1
            && matches!(name.as_str(), "into" | "as_ref" | "as_mut")
            && let Some(val) = self.try_lower_conversion(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }

        if values.len() == 1
            && name == "try_into"
            && let Some(val) = self.try_lower_slice_try_into_array(values[0].0, values[0].1, ret_ty, expr)?
        {
            return Ok(Some(val));
        }

        if values.len() == 1
            && name == "clone"
            && rk.is_ref()
            && (self.is_clone_trait_method(def) || self.world.ext.def_src.contains_key(&def))
        {
            let mut cur_v = values[0].0;
            let mut cur_t = recv_ty;
            while self.world.tys.kind(cur_t).is_ref()
                && self.world.tys.inner(cur_t) != ret_ty
                && self.world.tys.kind(self.world.tys.inner(cur_t)).is_ref()
            {
                let p = self.scalar(cur_v, cur_t)?;
                cur_t = self.world.tys.inner(cur_t);
                cur_v = self.read(Place::Mem(p, None), cur_t)?;
            }
            if self.world.tys.kind(cur_t).is_ref() && self.world.tys.inner(cur_t) == ret_ty {
                let clone_def = self
                    .world
                    .lang_def("clone")
                    .and_then(|t| self.world.trait_method(t, "clone"))
                    .unwrap_or(def);
                let ptr = self.scalar(cur_v, cur_t)?;
                if let Some(val) = self.try_lower_clone_std(ptr, ret_ty, clone_def, expr)? {
                    return Ok(Some(val));
                }
            }
        }

        if values.len() == 2 && name == "copy_from_slice" && rk == K::RefMut && ret_ty == Tys::UNIT {
            let dst_inner = self.world.tys.inner(recv_ty);
            let dst_info = self.extract_slice_pair(values[0].0, recv_ty, dst_inner)?;
            let src_info = if self.world.tys.kind(values[1].1).is_ref() {
                let src_inner = self.world.tys.inner(values[1].1);
                self.extract_slice_pair(values[1].0, values[1].1, src_inner)?
            } else {
                None
            };
            if let (Some((dptr, dlen, delem)), Some((sptr, slen, selem))) = (dst_info, src_info)
                && delem == selem
            {
                let same_len = self.b.icmp(IntCC::Eq, dlen, slen);
                let ok_bb = self.b.create_block();
                let fail_bb = self.b.create_block();
                self.b.brif(same_len, ok_bb, &[], fail_bb, &[]);
                self.b.switch_to_block(fail_bb);
                self.b.set_cold(fail_bb);
                self.emit_panic_msg(None, "source slice length does not match destination slice length", expr)?;
                self.b.switch_to_block(ok_bb);
                let elem_lay = self.lay(delem)?;
                if elem_lay.size > 0 {
                    let zero = self.b.iconst(Type::I64, 0);
                    let non_empty = self.b.icmp(IntCC::Ne, dlen, zero);
                    let cp_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(non_empty, cp_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(cp_bb);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let bytes = self.b.binary(BinaryOp::Imul, dlen, es);
                    self.b.memcpy(dptr, sptr, bytes);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                }
                return Ok(Some(V::Zst));
            }
        }

        if values.len() == 2 && name == "fill" && rk == K::RefMut && ret_ty == Tys::UNIT {
            let dst_inner = self.world.tys.inner(recv_ty);
            if let Some((dptr, dlen, elem_ty)) = self.extract_slice_pair(values[0].0, recv_ty, dst_inner)?
                && values[1].1 == elem_ty
            {
                let elem_lay = self.lay(elem_ty)?;
                let is_copy = self.is_bitwise_copy(elem_ty);
                let clone_method = if !is_copy {
                    self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                } else {
                    None
                };
                if is_copy || clone_method.is_some() {
                    let need_drop = self.needs_drop(elem_ty)?;
                    let val_slot = if elem_lay.size > 0 {
                        let s = self.slot(elem_lay.size, elem_lay.align)?;
                        self.store(Place::Mem(s, None), values[1].0, elem_ty)?;
                        Some(s)
                    } else {
                        None
                    };
                    let zero = self.b.iconst(Type::I64, 0);
                    let empty = self.b.icmp(IntCC::Eq, dlen, zero);
                    let empty_bb = self.b.create_block();
                    let non_empty_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(empty, empty_bb, &[], non_empty_bb, &[]);
                    self.b.switch_to_block(empty_bb);
                    if need_drop {
                        let daddr = match val_slot {
                            Some(s) => s,
                            None => self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128),
                        };
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(daddr, elem_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(non_empty_bb);
                    if let Some(vs) = val_slot {
                        let one = self.b.iconst(Type::I64, 1);
                        let last_idx = self.b.binary(BinaryOp::Isub, dlen, one);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let idx_var = self.b.declare_var(Type::I64);
                        self.b.def_var(idx_var, zero);
                        let head = self.b.create_block();
                        let body = self.b.create_block();
                        let store_last = self.b.create_block();
                        self.b.jump(head, &[]);
                        self.b.switch_to_block(head);
                        let idx = self.b.use_var(idx_var);
                        let more = self.b.icmp(IntCC::Ult, idx, last_idx);
                        self.b.brif(more, body, &[], store_last, &[]);
                        self.b.switch_to_block(body);
                        let off = self.b.binary(BinaryOp::Imul, idx, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        let d_el = self.b.binary(BinaryOp::Iadd, dptr, off_p);
                        if need_drop {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(d_el, elem_ty, pad)?;
                        }
                        if !self.dead() {
                            if is_copy {
                                let v = self.read(Place::Mem(vs, None), elem_ty)?;
                                self.store(Place::Mem(d_el, None), v, elem_ty)?;
                            } else {
                                let clone_def = clone_method.expect("clone_def");
                                let cloned = self.lower_clone_value(vs, elem_ty, clone_def, expr)?;
                                if !self.dead() {
                                    self.store(Place::Mem(d_el, None), cloned, elem_ty)?;
                                }
                            }
                        }
                        if !self.dead() {
                            let next = self.b.binary(BinaryOp::Iadd, idx, one);
                            self.b.def_var(idx_var, next);
                            self.b.jump(head, &[]);
                        }
                        self.b.switch_to_block(store_last);
                        let loff = self.b.binary(BinaryOp::Imul, last_idx, es);
                        let loff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, loff);
                        let last_el = self.b.binary(BinaryOp::Iadd, dptr, loff_p);
                        if need_drop {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(last_el, elem_ty, pad)?;
                        }
                        if !self.dead() {
                            let moved = self.read(Place::Mem(vs, None), elem_ty)?;
                            self.store(Place::Mem(last_el, None), moved, elem_ty)?;
                            self.b.jump(done_bb, &[]);
                        }
                    } else {
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                    return Ok(Some(V::Zst));
                }
            }
        }

        if values.len() == 2
            && name == "is_sorted_by_key"
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) != Tys::STR
            && ret_ty == Tys::BOOL
        {
            let inner = self.world.tys.inner(recv_ty);
            let cb_ty = values[1].1;
            let cb_k = self.world.tys.kind(cb_ty);
            if matches!(cb_k, K::Closure | K::FnPtr | K::FnDef)
                && let Some(key_ty) = self.callable_unary_ret_ty(cb_ty)
                && self.is_inline_total_ord(key_ty)
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let Some(gt_v) = self.adt_variant_by_name(ord_def, "Greater")
                && let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, recv_ty, inner)?
            {
                let ord_ty = self.world.tys.adt(ord_def, &[]);
                let elem_lay = self.lay(elem_ty)?;
                let key_lay = self.lay(key_ty)?;
                let elem_ref_ty = self.world.tys.reference(elem_ty, false);
                let cb_place = self.spill(values[1].0, cb_ty)?;
                let res_var = self.b.declare_var(Type::I8);
                let true_v = self.b.iconst(Type::I8, 1);
                let false_v = self.b.iconst(Type::I8, 0);
                self.b.def_var(res_var, true_v);
                let one64 = self.b.iconst(Type::I64, 1);
                let has_pair = self.b.icmp(IntCC::Ugt, len, one64);
                let init_bb = self.b.create_block();
                let hdr_bb = self.b.create_block();
                let body_bb = self.b.create_block();
                let fail_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let end_loop_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_pair, init_bb, &[], done_bb, &[]);
                self.b.switch_to_block(init_bb);
                let prev_slot = self.slot(key_lay.size.max(1), key_lay.align)?;
                let cur_slot = self.slot(key_lay.size.max(1), key_lay.align)?;
                let first_arg = (V::Scalar(ptr), elem_ref_ty);
                let first_k = match cb_k {
                    K::Closure => self.call_closure_place(cb_place, cb_ty, &[first_arg], expr)?,
                    K::FnPtr => {
                        let fv = self.read(cb_place, cb_ty)?;
                        self.call_fn_ptr_values(fv, cb_ty, &[first_arg], key_ty, expr)?
                    }
                    K::FnDef => {
                        let fdef = self.world.tys.a(cb_ty);
                        let fargs = self.world.tys.args_small(cb_ty);
                        if let Some(v) = self.try_lower_std_call(fdef, &[first_arg], key_ty, expr)? {
                            v
                        } else {
                            let fargs_ty = self.world.tys.tuple(&fargs);
                            let abi = self.abi_for(fdef, fargs_ty, expr)?;
                            self.call_args(&abi, &[first_arg], key_ty)?
                        }
                    }
                    _ => unreachable!(),
                };
                let idx_var = self.b.declare_var(Type::I64);
                if !self.dead() {
                    self.store(Place::Mem(prev_slot, None), first_k, key_ty)?;
                    self.b.def_var(idx_var, one64);
                    self.b.jump(hdr_bb, &[]);
                }
                self.b.switch_to_block(hdr_bb);
                let i = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, i, len);
                self.b.brif(more, body_bb, &[], end_loop_bb, &[]);
                self.b.switch_to_block(body_bb);
                let ep = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, i, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                let cur_arg = (V::Scalar(ep), elem_ref_ty);
                let cur_k = match cb_k {
                    K::Closure => self.call_closure_place(cb_place, cb_ty, &[cur_arg], expr)?,
                    K::FnPtr => {
                        let fv = self.read(cb_place, cb_ty)?;
                        self.call_fn_ptr_values(fv, cb_ty, &[cur_arg], key_ty, expr)?
                    }
                    K::FnDef => {
                        let fdef = self.world.tys.a(cb_ty);
                        let fargs = self.world.tys.args_small(cb_ty);
                        if let Some(v) = self.try_lower_std_call(fdef, &[cur_arg], key_ty, expr)? {
                            v
                        } else {
                            let fargs_ty = self.world.tys.tuple(&fargs);
                            let abi = self.abi_for(fdef, fargs_ty, expr)?;
                            self.call_args(&abi, &[cur_arg], key_ty)?
                        }
                    }
                    _ => unreachable!(),
                };
                if !self.dead() {
                    self.store(Place::Mem(cur_slot, None), cur_k, key_ty)?;
                    let cv = self.emit_value_cmp(Place::Mem(prev_slot, None), Place::Mem(cur_slot, None), key_ty, ord_ty, expr)?;
                    let cp = self.spill(cv, ord_ty)?;
                    let is_gt = self
                        .variant_test(cp, ord_ty, gt_v)?
                        .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
                    self.b.brif(is_gt, fail_bb, &[], step_bb, &[]);
                }
                self.b.switch_to_block(fail_bb);
                if self.needs_drop(key_ty)? {
                    self.drop_glue(prev_slot, key_ty, None)?;
                    self.drop_glue(cur_slot, key_ty, None)?;
                }
                self.b.def_var(res_var, false_v);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(step_bb);
                if self.needs_drop(key_ty)? {
                    self.drop_glue(prev_slot, key_ty, None)?;
                }
                if key_lay.size > 0 {
                    let ks = self.b.iconst(Type::I64, key_lay.size as u128);
                    self.b.memcpy(prev_slot, cur_slot, ks);
                }
                let ni = self.b.binary(BinaryOp::Iadd, i, one64);
                self.b.def_var(idx_var, ni);
                self.b.jump(hdr_bb, &[]);
                self.b.switch_to_block(end_loop_bb);
                if self.needs_drop(key_ty)? {
                    self.drop_glue(prev_slot, key_ty, None)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                if self.needs_drop(cb_ty)? {
                    let ca = self.place_addr(cb_place, cb_ty, expr)?;
                    self.drop_glue(ca, cb_ty, None)?;
                }
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }

        if values.len() == 1 && name == "is_sorted" && rk.is_ref() && self.world.tys.inner(recv_ty) != Tys::STR && ret_ty == Tys::BOOL {
            let inner = self.world.tys.inner(recv_ty);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, recv_ty, inner)?
                && self.is_inline_total_ord(elem_ty)
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let Some(gt_v) = self.adt_variant_by_name(ord_def, "Greater")
            {
                let ord_ty = self.world.tys.adt(ord_def, &[]);
                let elem_lay = self.lay(elem_ty)?;
                let res_var = self.b.declare_var(Type::I8);
                let true_v = self.b.iconst(Type::I8, 1);
                let false_v = self.b.iconst(Type::I8, 0);
                self.b.def_var(res_var, true_v);
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let has_pair = self.b.icmp(IntCC::Ugt, len, one64);
                let init_bb = self.b.create_block();
                let hdr_bb = self.b.create_block();
                let body_bb = self.b.create_block();
                let fail_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_pair, init_bb, &[], done_bb, &[]);
                self.b.switch_to_block(init_bb);
                let limit = self.b.binary(BinaryOp::Isub, len, one64);
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero64);
                self.b.jump(hdr_bb, &[]);
                self.b.switch_to_block(hdr_bb);
                let i = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, i, limit);
                self.b.brif(more, body_bb, &[], done_bb, &[]);
                self.b.switch_to_block(body_bb);
                let ni = self.b.binary(BinaryOp::Iadd, i, one64);
                let (lp, rp) = if elem_lay.size == 0 {
                    (ptr, ptr)
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let lo = self.b.binary(BinaryOp::Imul, i, es);
                    let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo);
                    let ro = self.b.binary(BinaryOp::Imul, ni, es);
                    let ro_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ro);
                    (self.b.binary(BinaryOp::Iadd, ptr, lo_p), self.b.binary(BinaryOp::Iadd, ptr, ro_p))
                };
                let cv = self.emit_value_cmp(Place::Mem(lp, None), Place::Mem(rp, None), elem_ty, ord_ty, expr)?;
                let cp = self.spill(cv, ord_ty)?;
                let is_gt = self
                    .variant_test(cp, ord_ty, gt_v)?
                    .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
                self.b.brif(is_gt, fail_bb, &[], step_bb, &[]);
                self.b.switch_to_block(fail_bb);
                self.b.def_var(res_var, false_v);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(step_bb);
                self.b.def_var(idx_var, ni);
                self.b.jump(hdr_bb, &[]);
                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }

        if values.len() == 2
            && name == "map"
            && rk == K::Array
            && self.world.tys.kind(ret_ty) == K::Array
            && self.world.tys.b(recv_ty) == self.world.tys.b(ret_ty)
        {
            let cb_ty = values[1].1;
            let cb_k = self.world.tys.kind(cb_ty);
            if matches!(cb_k, K::Closure | K::FnPtr | K::FnDef) {
                let src_elem = self.world.tys.inner(recv_ty);
                let dst_elem = self.world.tys.inner(ret_ty);
                let count = self.world.tys.b(recv_ty) as u64;
                let src_lay = self.lay(src_elem)?;
                let dst_lay = self.lay(dst_elem)?;
                let out_lay = self.lay(ret_ty)?;
                let src_place = self.spill(values[0].0, recv_ty)?;
                let src_base = self.place_addr(src_place, recv_ty, expr)?;
                let cb_place = self.spill(values[1].0, cb_ty)?;
                let out_slot = self.slot(out_lay.size.max(1), out_lay.align)?;
                if count > 0 {
                    let idx_var = self.b.declare_var(Type::I64);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let cnt_v = self.b.iconst(Type::I64, count as u128);
                    self.b.def_var(idx_var, zero64);
                    let loop_bb = self.b.create_block();
                    let body_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.jump(loop_bb, &[]);
                    self.b.switch_to_block(loop_bb);
                    let idx = self.b.use_var(idx_var);
                    let more = self.b.icmp(IntCC::Ult, idx, cnt_v);
                    self.b.brif(more, body_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(body_bb);
                    let sp = if src_lay.size == 0 {
                        src_base
                    } else {
                        let ses = self.b.iconst(Type::I64, src_lay.size as u128);
                        let so = self.b.binary(BinaryOp::Imul, idx, ses);
                        let so_p = self.b.cast(CastOp::Bitcast, Type::Ptr, so);
                        self.b.binary(BinaryOp::Iadd, src_base, so_p)
                    };
                    let elem_v = self.read(Place::Mem(sp, None), src_elem)?;
                    let arg = (elem_v, src_elem);
                    let out_v = match cb_k {
                        K::Closure => self.call_closure_place(cb_place, cb_ty, &[arg], expr)?,
                        K::FnPtr => {
                            let fv = self.read(cb_place, cb_ty)?;
                            self.call_fn_ptr_values(fv, cb_ty, &[arg], dst_elem, expr)?
                        }
                        K::FnDef => {
                            let fdef = self.world.tys.a(cb_ty);
                            let fargs = self.world.tys.args_small(cb_ty);
                            if let Some(v) = self.try_lower_std_call(fdef, &[arg], dst_elem, expr)? {
                                v
                            } else {
                                let fargs_ty = self.world.tys.tuple(&fargs);
                                let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                self.call_args(&abi, &[arg], dst_elem)?
                            }
                        }
                        _ => unreachable!(),
                    };
                    if !self.dead() {
                        if dst_lay.size > 0 {
                            let des = self.b.iconst(Type::I64, dst_lay.size as u128);
                            let doff = self.b.binary(BinaryOp::Imul, idx, des);
                            let doff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, doff);
                            let dp = self.b.binary(BinaryOp::Iadd, out_slot, doff_p);
                            self.store(Place::Mem(dp, None), out_v, dst_elem)?;
                        }
                        let one64 = self.b.iconst(Type::I64, 1);
                        let ni = self.b.binary(BinaryOp::Iadd, idx, one64);
                        self.b.def_var(idx_var, ni);
                        self.b.jump(loop_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                }
                if self.needs_drop(cb_ty)? {
                    let ca = self.place_addr(cb_place, cb_ty, expr)?;
                    self.drop_glue(ca, cb_ty, None)?;
                }
                return self.canonical_owned(out_slot, ret_ty).map(Some);
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "get_or_insert" | "get_or_insert_with")
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::RefMut
        {
            let inner = self.world.tys.inner(recv_ty);
            let elem_ty = self.world.tys.inner(ret_ty);
            if self.world.tys.kind(inner) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(inner))
                && self.world.tys.args_of(inner) == [elem_ty]
                && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(inner), "Some")
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let opt_place = Place::Mem(addr, None);
                if let Some(is_some) = self.variant_test(opt_place, inner, some_v)? {
                    let init_bb = self.b.create_block();
                    let keep_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(is_some, keep_bb, &[], init_bb, &[]);

                    self.b.switch_to_block(keep_bb);
                    if self.needs_drop(values[1].1)? {
                        let p = self.spill(values[1].0, values[1].1)?;
                        let a = self.place_addr(p, values[1].1, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(a, values[1].1, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(done_bb, &[]);
                    }

                    self.b.switch_to_block(init_bb);
                    let new_v = if name == "get_or_insert" {
                        values[1].0
                    } else {
                        self.call_callable_val(values[1].0, values[1].1, &[], elem_ty, expr)?
                    };
                    if !self.dead() {
                        let sv = self.construct(inner, some_v, &[new_v])?;
                        self.store(opt_place, sv, inner)?;
                        self.b.jump(done_bb, &[]);
                    }

                    self.b.switch_to_block(done_bb);
                    let fp = self.project_field_any(opt_place, inner, some_v, 0, expr)?;
                    let faddr = self.place_addr(fp, elem_ty, expr)?;
                    return Ok(Some(V::Scalar(faddr)));
                }
            }
        }

        if values.len() == 1 && matches!(name.as_str(), "is_some" | "is_none") && rk.is_ref() && ret_ty == Tys::BOOL {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(inner))
                && let Some(vname) = self.adt_variant_by_name(self.world.tys.a(inner), if name == "is_some" { "Some" } else { "None" })
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                if let Some(cond) = self.variant_test(Place::Mem(addr, None), inner, vname)? {
                    return Ok(Some(V::Scalar(cond)));
                }
            }
        }

        if values.len() == 2
            && name == "contains"
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) != Tys::STR
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
        {
            let inner = self.world.tys.inner(recv_ty);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, recv_ty, inner)?
                && self.world.tys.inner(values[1].1) == elem_ty
                && let Some(eq_trait) = self.world.lang_def("eq")
                && let Some(eq_def) = self.world.trait_method(eq_trait, "eq")
            {
                let elem_lay = self.lay(elem_ty)?;
                let res_var = self.b.declare_var(Type::I8);
                let false_v = self.b.iconst(Type::I8, 0);
                let true_v = self.b.iconst(Type::I8, 1);
                self.b.def_var(res_var, false_v);
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.def_var(idx_var, zero);
                let head = self.b.create_block();
                let body = self.b.create_block();
                let found = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(head, &[]);
                self.b.switch_to_block(head);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let elem_ptr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, idx, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                let elem_ref = self.world.tys.reference(elem_ty, false);
                let eq_res = if let Some(inlined) = self.try_inline_eq((V::Scalar(elem_ptr), elem_ref), values[1], false, expr)? {
                    self.scalar(inlined, Tys::BOOL)?
                } else {
                    let eq_args = self.world.tys.tuple(&[elem_ty, elem_ty]);
                    let abi = self.abi_for(eq_def, eq_args, expr)?;
                    let v = self.call_args(&abi, &[(V::Scalar(elem_ptr), elem_ref), values[1]], Tys::BOOL)?;
                    self.scalar(v, Tys::BOOL)?
                };
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next);
                self.b.brif(eq_res, found, &[], head, &[]);
                self.b.switch_to_block(found);
                self.b.def_var(res_var, true_v);
                self.b.jump(done, &[]);
                self.b.switch_to_block(done);
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "find" | "rfind")
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty) == [Tys::USIZE]
            && let Some(pat) = self.classify_str_pattern(values[1], expr)?
        {
            let opt_def = self.world.tys.a(ret_ty);
            if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) {
                let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
                let dest = self.dest(ret_ty)?;
                let found_var = self.b.declare_var(Type::I64);
                let found_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                match &pat {
                    StrPat::Bytes(nptr, nlen) => {
                        let memcmp = self.ctx.get_or_declare_func(
                            self.module,
                            "memcmp",
                            Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                            Linkage::Import,
                            Visibility::Default,
                        );
                        let zero32 = self.b.iconst(Type::I32, 0);
                        let empty_needle_bb = self.b.create_block();
                        let check_len_bb = self.b.create_block();
                        let loop_init = self.b.create_block();
                        let loop_hdr = self.b.create_block();
                        let loop_body = self.b.create_block();
                        let next_bb = self.b.create_block();
                        let idx_var = self.b.declare_var(Type::I64);
                        let n_empty = self.b.icmp(IntCC::Eq, *nlen, zero64);
                        self.b.brif(n_empty, empty_needle_bb, &[], check_len_bb, &[]);

                        self.b.switch_to_block(empty_needle_bb);
                        let empty_pos = if name == "rfind" { hlen } else { zero64 };
                        self.b.def_var(found_var, empty_pos);
                        self.b.jump(found_bb, &[]);

                        self.b.switch_to_block(check_len_bb);
                        let fits = self.b.icmp(IntCC::Uge, hlen, *nlen);
                        self.b.brif(fits, loop_init, &[], none_bb, &[]);

                        self.b.switch_to_block(loop_init);
                        let max_i = self.b.binary(BinaryOp::Isub, hlen, *nlen);
                        if name == "rfind" {
                            self.b.def_var(idx_var, max_i);
                        } else {
                            self.b.def_var(idx_var, zero64);
                        }
                        self.b.jump(loop_hdr, &[]);

                        self.b.switch_to_block(loop_hdr);
                        let cur_i = self.b.use_var(idx_var);
                        let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_i);
                        let cmp_p = self.b.binary(BinaryOp::Iadd, hptr, ip);
                        let c = self.b.call(memcmp, &[cmp_p, *nptr, *nlen], &[Type::I32])[0];
                        let eq = self.b.icmp(IntCC::Eq, c, zero32);
                        self.b.brif(eq, loop_body, &[], next_bb, &[]);

                        self.b.switch_to_block(loop_body);
                        self.b.def_var(found_var, cur_i);
                        self.b.jump(found_bb, &[]);

                        self.b.switch_to_block(next_bb);
                        if name == "rfind" {
                            let at_zero = self.b.icmp(IntCC::Eq, cur_i, zero64);
                            let dec_bb = self.b.create_block();
                            self.b.brif(at_zero, none_bb, &[], dec_bb, &[]);
                            self.b.switch_to_block(dec_bb);
                            let ni = self.b.binary(BinaryOp::Isub, cur_i, one64);
                            self.b.def_var(idx_var, ni);
                            self.b.jump(loop_hdr, &[]);
                        } else {
                            let at_end = self.b.icmp(IntCC::Eq, cur_i, max_i);
                            let inc_bb = self.b.create_block();
                            self.b.brif(at_end, none_bb, &[], inc_bb, &[]);
                            self.b.switch_to_block(inc_bb);
                            let ni = self.b.binary(BinaryOp::Iadd, cur_i, one64);
                            self.b.def_var(idx_var, ni);
                            self.b.jump(loop_hdr, &[]);
                        }
                    }
                    cpat => {
                        let pos_var = self.b.declare_var(Type::I64);
                        let loop_hdr = self.b.create_block();
                        let loop_body = self.b.create_block();
                        let step_bb = self.b.create_block();
                        if name == "rfind" {
                            self.b.def_var(pos_var, hlen);
                        } else {
                            self.b.def_var(pos_var, zero64);
                        }
                        self.b.jump(loop_hdr, &[]);
                        self.b.switch_to_block(loop_hdr);
                        let pos = self.b.use_var(pos_var);
                        let more = if name == "rfind" {
                            self.b.icmp(IntCC::Ugt, pos, zero64)
                        } else {
                            self.b.icmp(IntCC::Ult, pos, hlen)
                        };
                        self.b.brif(more, loop_body, &[], none_bb, &[]);
                        self.b.switch_to_block(loop_body);
                        let (cstart, ch, next_pos) = if name == "rfind" {
                            let (cs, c) = self.emit_decode_utf8_char_back(hptr, pos);
                            (cs, c, cs)
                        } else {
                            let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
                            let p0 = self.b.binary(BinaryOp::Iadd, hptr, pp);
                            let (c, w) = self.emit_decode_utf8_char(p0);
                            let np = self.b.binary(BinaryOp::Iadd, pos, w);
                            (pos, c, np)
                        };
                        let next_var = self.b.declare_var(Type::I64);
                        self.b.def_var(next_var, next_pos);
                        self.b.def_var(found_var, cstart);
                        let matched = self.emit_match_char_pat(ch, cpat, expr)?;
                        if !self.dead() {
                            self.b.brif(matched, found_bb, &[], step_bb, &[]);
                            self.b.switch_to_block(step_bb);
                            let nv = self.b.use_var(next_var);
                            self.b.def_var(pos_var, nv);
                            self.b.jump(loop_hdr, &[]);
                        }
                    }
                }

                self.b.switch_to_block(found_bb);
                let fv = self.b.use_var(found_var);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(fv)])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(join);
                self.emit_drop_str_pat(&pat)?;
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "starts_with" | "ends_with" | "contains")
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && ret_ty == Tys::BOOL
            && let Some(pat) = self.classify_str_pattern(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            match &pat {
                StrPat::Bytes(nptr, nlen) => {
                    let out = self.emit_str_search(hptr, hlen, *nptr, *nlen, name.as_str());
                    return Ok(Some(V::Scalar(out)));
                }
                cpat => {
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let f8 = self.b.iconst(Type::I8, 0);
                    let t8 = self.b.iconst(Type::I8, 1);
                    let res_var = self.b.declare_var(Type::I8);
                    self.b.def_var(res_var, f8);
                    let done_bb = self.b.create_block();
                    if name == "starts_with" || name == "ends_with" {
                        let non_empty = self.b.icmp(IntCC::Ne, hlen, zero64);
                        let check_bb = self.b.create_block();
                        self.b.brif(non_empty, check_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(check_bb);
                        let ch = if name == "starts_with" {
                            self.emit_decode_utf8_char(hptr).0
                        } else {
                            self.emit_decode_utf8_char_back(hptr, hlen).1
                        };
                        let m = self.emit_match_char_pat(ch, cpat, expr)?;
                        if !self.dead() {
                            self.b.def_var(res_var, m);
                            self.b.jump(done_bb, &[]);
                        }
                    } else {
                        let pos_var = self.b.declare_var(Type::I64);
                        self.b.def_var(pos_var, zero64);
                        let hdr = self.b.create_block();
                        let body = self.b.create_block();
                        let hit = self.b.create_block();
                        let step = self.b.create_block();
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(hdr);
                        let pos = self.b.use_var(pos_var);
                        let more = self.b.icmp(IntCC::Ult, pos, hlen);
                        self.b.brif(more, body, &[], done_bb, &[]);
                        self.b.switch_to_block(body);
                        let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
                        let p0 = self.b.binary(BinaryOp::Iadd, hptr, pp);
                        let (ch, w) = self.emit_decode_utf8_char(p0);
                        let next_pos = self.b.binary(BinaryOp::Iadd, pos, w);
                        let next_var = self.b.declare_var(Type::I64);
                        self.b.def_var(next_var, next_pos);
                        let m = self.emit_match_char_pat(ch, cpat, expr)?;
                        if !self.dead() {
                            self.b.brif(m, hit, &[], step, &[]);
                            self.b.switch_to_block(hit);
                            self.b.def_var(res_var, t8);
                            self.b.jump(done_bb, &[]);
                            self.b.switch_to_block(step);
                            let nv = self.b.use_var(next_var);
                            self.b.def_var(pos_var, nv);
                            self.b.jump(hdr, &[]);
                        }
                    }
                    self.b.switch_to_block(done_bb);
                    self.emit_drop_str_pat(&pat)?;
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "trim_start_matches" | "trim_end_matches" | "trim_matches")
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.inner(ret_ty) == Tys::STR
            && let Some(pat) = self.classify_str_pattern(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let do_start = matches!(name.as_str(), "trim_start_matches" | "trim_matches");
            let do_end = matches!(name.as_str(), "trim_end_matches" | "trim_matches");
            let ptr_var = self.b.declare_var(Type::Ptr);
            let len_var = self.b.declare_var(Type::I64);
            self.b.def_var(ptr_var, hptr);
            self.b.def_var(len_var, hlen);
            let zero64 = self.b.iconst(Type::I64, 0);
            match &pat {
                StrPat::Bytes(nptr, nlen) => {
                    let memcmp = self.ctx.get_or_declare_func(
                        self.module,
                        "memcmp",
                        Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let zero32 = self.b.iconst(Type::I32, 0);
                    for is_start in [true, false] {
                        if (is_start && !do_start) || (!is_start && !do_end) {
                            continue;
                        }
                        let non_empty = self.b.icmp(IntCC::Ne, *nlen, zero64);
                        let hdr = self.b.create_block();
                        let cmp_bb = self.b.create_block();
                        let step_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(non_empty, hdr, &[], done_bb, &[]);
                        self.b.switch_to_block(hdr);
                        let cur_len = self.b.use_var(len_var);
                        let fits = self.b.icmp(IntCC::Uge, cur_len, *nlen);
                        self.b.brif(fits, cmp_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(cmp_bb);
                        let cur_ptr = self.b.use_var(ptr_var);
                        let cmp_ptr = if is_start {
                            cur_ptr
                        } else {
                            let diff = self.b.binary(BinaryOp::Isub, cur_len, *nlen);
                            let diff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, diff);
                            self.b.binary(BinaryOp::Iadd, cur_ptr, diff_p)
                        };
                        let c = self.b.call(memcmp, &[cmp_ptr, *nptr, *nlen], &[Type::I32])[0];
                        let eq = self.b.icmp(IntCC::Eq, c, zero32);
                        self.b.brif(eq, step_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(step_bb);
                        let next_len = self.b.binary(BinaryOp::Isub, cur_len, *nlen);
                        self.b.def_var(len_var, next_len);
                        if is_start {
                            let nlen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, *nlen);
                            let next_ptr = self.b.binary(BinaryOp::Iadd, cur_ptr, nlen_p);
                            self.b.def_var(ptr_var, next_ptr);
                        }
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(done_bb);
                    }
                }
                cpat => {
                    for is_start in [true, false] {
                        if (is_start && !do_start) || (!is_start && !do_end) {
                            continue;
                        }
                        let hdr = self.b.create_block();
                        let body = self.b.create_block();
                        let step = self.b.create_block();
                        let done = self.b.create_block();
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(hdr);
                        let cur_len = self.b.use_var(len_var);
                        let more = self.b.icmp(IntCC::Ugt, cur_len, zero64);
                        self.b.brif(more, body, &[], done, &[]);
                        self.b.switch_to_block(body);
                        let cur_ptr = self.b.use_var(ptr_var);
                        let (ch, next_ptr, next_len) = if is_start {
                            let (c, w) = self.emit_decode_utf8_char(cur_ptr);
                            let wp = self.b.cast(CastOp::Bitcast, Type::Ptr, w);
                            let np = self.b.binary(BinaryOp::Iadd, cur_ptr, wp);
                            let nl = self.b.binary(BinaryOp::Isub, cur_len, w);
                            (c, np, nl)
                        } else {
                            let (cs, c) = self.emit_decode_utf8_char_back(cur_ptr, cur_len);
                            (c, cur_ptr, cs)
                        };
                        let np_var = self.b.declare_var(Type::Ptr);
                        let nl_var = self.b.declare_var(Type::I64);
                        self.b.def_var(np_var, next_ptr);
                        self.b.def_var(nl_var, next_len);
                        let m = self.emit_match_char_pat(ch, cpat, expr)?;
                        if !self.dead() {
                            self.b.brif(m, step, &[], done, &[]);
                            self.b.switch_to_block(step);
                            let npv = self.b.use_var(np_var);
                            let nlv = self.b.use_var(nl_var);
                            self.b.def_var(ptr_var, npv);
                            self.b.def_var(len_var, nlv);
                            self.b.jump(hdr, &[]);
                        }
                        self.b.switch_to_block(done);
                    }
                    self.emit_drop_str_pat(&pat)?;
                }
            }
            return Ok(Some(V::Pair(self.b.use_var(ptr_var), self.b.use_var(len_var))));
        }

        if values.len() == 2
            && matches!(name.as_str(), "strip_prefix" | "strip_suffix")
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let Some(pat) = self.classify_str_pattern(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let opt_def = self.world.tys.a(ret_ty);
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(opt_def, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let rem_ptr_var = self.b.declare_var(Type::Ptr);
            let rem_len_var = self.b.declare_var(Type::I64);
            match &pat {
                StrPat::Bytes(nptr, nlen) => {
                    let op = if name == "strip_prefix" { "starts_with" } else { "ends_with" };
                    let matched = self.emit_str_search(hptr, hlen, *nptr, *nlen, op);
                    let rem_len = self.b.binary(BinaryOp::Isub, hlen, *nlen);
                    let rem_ptr = if name == "strip_prefix" {
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, *nlen);
                        self.b.binary(BinaryOp::Iadd, hptr, off_p)
                    } else {
                        hptr
                    };
                    self.b.def_var(rem_ptr_var, rem_ptr);
                    self.b.def_var(rem_len_var, rem_len);
                    self.b.brif(matched, some_bb, &[], none_bb, &[]);
                }
                cpat => {
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let non_empty = self.b.icmp(IntCC::Ne, hlen, zero64);
                    let check_bb = self.b.create_block();
                    self.b.brif(non_empty, check_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(check_bb);
                    let (ch, rp, rl) = if name == "strip_prefix" {
                        let (c, w) = self.emit_decode_utf8_char(hptr);
                        let wp = self.b.cast(CastOp::Bitcast, Type::Ptr, w);
                        let np = self.b.binary(BinaryOp::Iadd, hptr, wp);
                        let nl = self.b.binary(BinaryOp::Isub, hlen, w);
                        (c, np, nl)
                    } else {
                        let (cs, c) = self.emit_decode_utf8_char_back(hptr, hlen);
                        (c, hptr, cs)
                    };
                    self.b.def_var(rem_ptr_var, rp);
                    self.b.def_var(rem_len_var, rl);
                    let m = self.emit_match_char_pat(ch, cpat, expr)?;
                    if !self.dead() {
                        self.b.brif(m, some_bb, &[], none_bb, &[]);
                    }
                }
            }
            self.b.switch_to_block(some_bb);
            let rpv = self.b.use_var(rem_ptr_var);
            let rlv = self.b.use_var(rem_len_var);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(rpv, rlv)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            self.emit_drop_str_pat(&pat)?;
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if values.len() == 2
            && matches!(name.as_str(), "strip_prefix" | "strip_suffix")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Slice
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.kind(values[1].1).is_ref()
        {
            let slice_inner = self.world.tys.inner(recv_ty);
            let elem_ty = self.world.tys.inner(slice_inner);
            let pat_inner = self.world.tys.inner(values[1].1);
            let pat_pair = if self.world.tys.kind(pat_inner) == K::Slice && self.world.tys.inner(pat_inner) == elem_ty {
                let (pp, pl) = self.pair(values[1].0, values[1].1)?;
                Some((pp, pl))
            } else if self.world.tys.kind(pat_inner) == K::Array && self.world.tys.inner(pat_inner) == elem_ty {
                let pp = self.scalar(values[1].0, values[1].1)?;
                let pl = self.b.iconst(Type::I64, self.world.tys.b(pat_inner) as u128);
                Some((pp, pl))
            } else {
                None
            };
            if let Some((pptr, plen)) = pat_pair
                && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)).is_ref()
                && self.world.tys.inner(self.world.tys.arg(ret_ty, 0)) == slice_inner
            {
                let elem_lay = self.lay(elem_ty)?;
                let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
                let opt_def = self.world.tys.a(ret_ty);
                let some_v = self
                    .adt_variant_by_name(opt_def, "Some")
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let none_v = self
                    .adt_variant_by_name(opt_def, "None")
                    .ok_or(Error::Unsupported("Option::None", expr))?;
                let dest = self.dest(ret_ty)?;
                let len_ok = self.b.icmp(IntCC::Uge, hlen, plen);
                let cmp_bb = self.b.create_block();
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(len_ok, cmp_bb, &[], none_bb, &[]);

                self.b.switch_to_block(cmp_bb);
                let rem_len = self.b.binary(BinaryOp::Isub, hlen, plen);
                let cmp_hptr = if name == "strip_prefix" || elem_lay.size == 0 {
                    hptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, rem_len, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, hptr, off_p)
                };
                if elem_lay.size == 0 {
                    self.b.jump(some_bb, &[]);
                } else if elem_ty == Tys::U8 {
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let has_b = self.b.icmp(IntCC::Ne, plen, zero64);
                    let do_mc = self.b.create_block();
                    self.b.brif(has_b, do_mc, &[], some_bb, &[]);
                    self.b.switch_to_block(do_mc);
                    let memcmp = self.ctx.get_or_declare_func(
                        self.module,
                        "memcmp",
                        Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let c = self.b.call(memcmp, &[cmp_hptr, pptr, plen], &[Type::I32])[0];
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let eq = self.b.icmp(IntCC::Eq, c, zero32);
                    self.b.brif(eq, some_bb, &[], none_bb, &[]);
                } else if self.is_bitwise_copy(elem_ty)
                    && matches!(
                        self.world.tys.kind(elem_ty),
                        K::Bool | K::Char | K::I8 | K::I16 | K::I32 | K::I64 | K::Isize | K::U8 | K::U16 | K::U32 | K::U64 | K::Usize
                    )
                {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let nbytes = self.b.binary(BinaryOp::Imul, plen, es);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let has_b = self.b.icmp(IntCC::Ne, nbytes, zero64);
                    let do_mc = self.b.create_block();
                    self.b.brif(has_b, do_mc, &[], some_bb, &[]);
                    self.b.switch_to_block(do_mc);
                    let memcmp = self.ctx.get_or_declare_func(
                        self.module,
                        "memcmp",
                        Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let c = self.b.call(memcmp, &[cmp_hptr, pptr, nbytes], &[Type::I32])[0];
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let eq = self.b.icmp(IntCC::Eq, c, zero32);
                    self.b.brif(eq, some_bb, &[], none_bb, &[]);
                } else {
                    let idx_var = self.b.declare_var(Type::I64);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    self.b.def_var(idx_var, zero64);
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let step = self.b.create_block();
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    let idx = self.b.use_var(idx_var);
                    let more = self.b.icmp(IntCC::Ult, idx, plen);
                    self.b.brif(more, body, &[], some_bb, &[]);
                    self.b.switch_to_block(body);
                    let boff = self.b.binary(BinaryOp::Imul, idx, es);
                    let boff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, boff);
                    let la = self.b.binary(BinaryOp::Iadd, cmp_hptr, boff_p);
                    let ra = self.b.binary(BinaryOp::Iadd, pptr, boff_p);
                    let eref = self.world.tys.reference(elem_ty, false);
                    let eq_val = if let Some(v) = self.try_inline_eq((V::Scalar(la), eref), (V::Scalar(ra), eref), false, expr)? {
                        self.scalar(v, Tys::BOOL)?
                    } else if let Some(peq_t) = self.world.lang_def("eq")
                        && let Some(eq_fn) = self.world.trait_method(peq_t, "eq")
                    {
                        let eargs = self.world.tys.tuple(&[elem_ty, elem_ty]);
                        let eabi = self.abi_for(eq_fn, eargs, expr)?;
                        let v = self.call_args(&eabi, &[(V::Scalar(la), eref), (V::Scalar(ra), eref)], Tys::BOOL)?;
                        self.scalar(v, Tys::BOOL)?
                    } else {
                        return Ok(None);
                    };
                    self.b.brif(eq_val, step, &[], none_bb, &[]);
                    self.b.switch_to_block(step);
                    let nidx = self.b.binary(BinaryOp::Iadd, idx, one64);
                    self.b.def_var(idx_var, nidx);
                    self.b.jump(hdr, &[]);
                }

                self.b.switch_to_block(some_bb);
                let rem_ptr = if name == "strip_prefix" && elem_lay.size > 0 {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, plen, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, hptr, off_p)
                } else {
                    hptr
                };
                let sval = self.construct(ret_ty, some_v, &[V::Pair(rem_ptr, rem_len)])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "split_at" | "split_at_mut")
            && values[1].1 == Tys::USIZE
            && rk.is_ref()
            && (self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Slice || self.world.tys.inner(recv_ty) == Tys::STR)
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 2
        {
            let slice_inner = self.world.tys.inner(recv_ty);
            let elem_ty = if slice_inner == Tys::STR {
                Tys::U8
            } else {
                self.world.tys.inner(slice_inner)
            };
            let elem_lay = self.lay(elem_ty)?;
            let (ptr, len) = self.pair(values[0].0, recv_ty)?;
            let mid = self.scalar(values[1].0, Tys::USIZE)?;
            let ok = self.b.icmp(IntCC::Ule, mid, len);
            let ok_bb = self.b.create_block();
            let fail_bb = self.b.create_block();
            self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
            self.b.switch_to_block(fail_bb);
            self.b.set_cold(fail_bb);
            self.emit_panic_msg(None, "mid > len", expr)?;
            self.b.switch_to_block(ok_bb);
            let rptr = if elem_lay.size == 0 {
                ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, mid, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, ptr, off_p)
            };
            let rlen = self.b.binary(BinaryOp::Isub, len, mid);
            let tlay = self.lay(ret_ty)?;
            let slot = self.slot(tlay.size.max(1), tlay.align)?;
            let (flay, ftys) = self.field_layout(ret_ty, NONE)?;
            let p0 = self.ptr_add(slot, flay.offsets[0]);
            self.store(Place::Mem(p0, None), V::Pair(ptr, mid), ftys[0])?;
            let p1 = self.ptr_add(slot, flay.offsets[1]);
            self.store(Place::Mem(p1, None), V::Pair(rptr, rlen), ftys[1])?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 1
            && matches!(name.as_str(), "as_flattened" | "as_flattened_mut")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Slice
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
        {
            let outer_elem = self.world.tys.inner(self.world.tys.inner(recv_ty));
            let ret_elem = self.world.tys.inner(self.world.tys.inner(ret_ty));
            if self.world.tys.kind(outer_elem) == K::Array && self.world.tys.inner(outer_elem) == ret_elem {
                let n = self.world.tys.b(outer_elem) as u64;
                let (ptr, len) = self.pair(values[0].0, recv_ty)?;
                let n_v = self.b.iconst(Type::I64, n as u128);
                let flat_len = self.b.binary(BinaryOp::Imul, len, n_v);
                return Ok(Some(V::Pair(ptr, flat_len)));
            }
        }

        if values.len() == 1 && name == "len_utf16" && rk == K::Char && ret_ty == Tys::USIZE {
            let c = self.scalar(values[0].0, Tys::CHAR)?;
            let limit = self.b.iconst(Type::I32, 0x10000);
            let is_surr = self.b.icmp(IntCC::Uge, c, limit);
            let two = self.b.iconst(Type::I64, 2);
            let one = self.b.iconst(Type::I64, 1);
            return Ok(Some(V::Scalar(self.b.select(is_surr, two, one))));
        }
        if values.len() == 1 && name == "parse" && rk.is_ref() {
            let norm_ret = self.world.normalize_deep(ret_ty);
            if self.world.tys.kind(norm_ret) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(norm_ret))
                && self.world.tys.args_of(norm_ret).len() == 2
                && let Some((sp, sl, None)) = self.extract_as_bytes_arg(values[0], expr)?
            {
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ok_ty = self.world.normalize_deep(self.world.tys.arg(norm_ret, 0));
                if ok_ty == Tys::BOOL {
                    let res_def = self.world.tys.a(norm_ret);
                    if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) {
                        let dest = self.dest(norm_ret)?;
                        let len4 = self.b.iconst(Type::I64, 4);
                        let len5 = self.b.iconst(Type::I64, 5);
                        let is_l4 = self.b.icmp(IntCC::Eq, sl, len4);
                        let chk_true = self.b.create_block();
                        let chk_l5 = self.b.create_block();
                        let chk_false = self.b.create_block();
                        let ok_t = self.b.create_block();
                        let ok_f = self.b.create_block();
                        let err_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(is_l4, chk_true, &[], chk_l5, &[]);
                        self.b.switch_to_block(chk_true);
                        let w4 = self.b.load(Type::I32, MemFlags::aligned(1), sp, 0);
                        let true_w = self.b.iconst(Type::I32, u32::from_le_bytes(*b"true") as u128);
                        let eq_true = self.b.icmp(IntCC::Eq, w4, true_w);
                        self.b.brif(eq_true, ok_t, &[], err_bb, &[]);
                        self.b.switch_to_block(chk_l5);
                        let is_l5 = self.b.icmp(IntCC::Eq, sl, len5);
                        self.b.brif(is_l5, chk_false, &[], err_bb, &[]);
                        self.b.switch_to_block(chk_false);
                        let wf = self.b.load(Type::I32, MemFlags::aligned(1), sp, 0);
                        let fals_w = self.b.iconst(Type::I32, u32::from_le_bytes(*b"fals") as u128);
                        let eq_fals = self.b.icmp(IntCC::Eq, wf, fals_w);
                        let chk_e = self.b.create_block();
                        self.b.brif(eq_fals, chk_e, &[], err_bb, &[]);
                        self.b.switch_to_block(chk_e);
                        let b4 = self.b.load(Type::I8, MemFlags::aligned(1), sp, 4);
                        let ch_e = self.b.iconst(Type::I8, b'e' as u128);
                        let eq_e = self.b.icmp(IntCC::Eq, b4, ch_e);
                        self.b.brif(eq_e, ok_f, &[], err_bb, &[]);
                        self.b.switch_to_block(ok_t);
                        let one8 = self.b.iconst(Type::I8, 1);
                        let vt = self.construct(norm_ret, ok_v, &[V::Scalar(one8)])?;
                        if let Some(d) = dest {
                            self.store(d, vt, norm_ret)?;
                        }
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(ok_f);
                        let zero8 = self.b.iconst(Type::I8, 0);
                        let vf = self.construct(norm_ret, ok_v, &[V::Scalar(zero8)])?;
                        if let Some(d) = dest {
                            self.store(d, vf, norm_ret)?;
                        }
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(err_bb);
                        let err_ty = self.world.tys.arg(norm_ret, 1);
                        let err_val = self.lower_zero_value(err_ty)?;
                        let ve = self.construct(norm_ret, err_v, &[err_val])?;
                        if let Some(d) = dest {
                            self.store(d, ve, norm_ret)?;
                        }
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return match dest {
                            Some(d) => self.read(d, norm_ret).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
                if self.world.tys.kind(ok_ty) == K::Adt
                    && self.world.prelude_def("String", true) == Some(self.world.tys.a(ok_ty))
                    && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(norm_ret), "Ok")
                    && let Some(sv) = self.alloc_vec_from_slice(sp, sl, ok_ty, expr)?
                {
                    return self.construct(norm_ret, ok_v, &[sv]).map(Some);
                }
                if let Some(v) = self.try_lower_str_parse_int(V::Pair(sp, sl), str_ref, norm_ret, expr)? {
                    return Ok(Some(v));
                }
                if let Some(fs_trait) = self
                    .world
                    .path_def("core::str::traits::FromStr")
                    .or_else(|| self.world.path_def("core::str::FromStr"))
                    && let Some(fs_fn) = self.world.trait_method(fs_trait, "from_str")
                    && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(fs_fn, &[ok_ty])
                {
                    let rargs = self.world.tys.tuple(&rlist);
                    if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                        let abi = self.abi_for(impl_fn, rargs, expr)?;
                        return self.call_args(&abi, &[values[0]], norm_ret).map(Some);
                    }
                }
            }
        }

        if values.len() == 2
            && matches!(name.as_str(), "split_once" | "rsplit_once")
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let Some(pat) = self.classify_str_pattern(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let opt_def = self.world.tys.a(ret_ty);
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(opt_def, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let str_ref = self.world.tys.reference(Tys::STR, false);
            let tup_ty = self.world.tys.tuple(&[str_ref, str_ref]);
            let dest = self.dest(ret_ty)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let found_start = self.b.declare_var(Type::I64);
            let found_end = self.b.declare_var(Type::I64);
            self.b.def_var(found_start, zero64);
            self.b.def_var(found_end, zero64);
            let found_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            match &pat {
                StrPat::Bytes(nptr, nlen) => {
                    let memcmp = self.ctx.get_or_declare_func(
                        self.module,
                        "memcmp",
                        Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let fits = self.b.icmp(IntCC::Ule, *nlen, hlen);
                    let check_empty = self.b.create_block();
                    let search_init = self.b.create_block();
                    let head = self.b.create_block();
                    let body = self.b.create_block();
                    self.b.brif(fits, check_empty, &[], none_bb, &[]);
                    self.b.switch_to_block(check_empty);
                    let is_empty = self.b.icmp(IntCC::Eq, *nlen, zero64);
                    if name == "rsplit_once" {
                        self.b.def_var(found_start, hlen);
                        self.b.def_var(found_end, hlen);
                    }
                    self.b.brif(is_empty, found_bb, &[], search_init, &[]);
                    self.b.switch_to_block(search_init);
                    let limit = self.b.binary(BinaryOp::Isub, hlen, *nlen);
                    let idx_var = self.b.declare_var(Type::I64);
                    if name == "rsplit_once" {
                        self.b.def_var(idx_var, limit);
                    } else {
                        self.b.def_var(idx_var, zero64);
                    }
                    self.b.jump(head, &[]);
                    self.b.switch_to_block(head);
                    let idx = self.b.use_var(idx_var);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                    let at = self.b.binary(BinaryOp::Iadd, hptr, off_p);
                    let c = self.b.call(memcmp, &[at, *nptr, *nlen], &[Type::I32])[0];
                    let eq = self.b.icmp(IntCC::Eq, c, zero32);
                    let after = self.b.binary(BinaryOp::Iadd, idx, *nlen);
                    self.b.def_var(found_start, idx);
                    self.b.def_var(found_end, after);
                    self.b.brif(eq, found_bb, &[], body, &[]);
                    self.b.switch_to_block(body);
                    if name == "rsplit_once" {
                        let at_zero = self.b.icmp(IntCC::Eq, idx, zero64);
                        let dec_bb = self.b.create_block();
                        self.b.brif(at_zero, none_bb, &[], dec_bb, &[]);
                        self.b.switch_to_block(dec_bb);
                        let next = self.b.binary(BinaryOp::Isub, idx, one64);
                        self.b.def_var(idx_var, next);
                        self.b.jump(head, &[]);
                    } else {
                        let at_end = self.b.icmp(IntCC::Eq, idx, limit);
                        let inc_bb = self.b.create_block();
                        self.b.brif(at_end, none_bb, &[], inc_bb, &[]);
                        self.b.switch_to_block(inc_bb);
                        let next = self.b.binary(BinaryOp::Iadd, idx, one64);
                        self.b.def_var(idx_var, next);
                        self.b.jump(head, &[]);
                    }
                }
                cpat => {
                    let pos_var = self.b.declare_var(Type::I64);
                    let head = self.b.create_block();
                    let body = self.b.create_block();
                    let step = self.b.create_block();
                    if name == "rsplit_once" {
                        self.b.def_var(pos_var, hlen);
                    } else {
                        self.b.def_var(pos_var, zero64);
                    }
                    self.b.jump(head, &[]);
                    self.b.switch_to_block(head);
                    let pos = self.b.use_var(pos_var);
                    let more = if name == "rsplit_once" {
                        self.b.icmp(IntCC::Ugt, pos, zero64)
                    } else {
                        self.b.icmp(IntCC::Ult, pos, hlen)
                    };
                    self.b.brif(more, body, &[], none_bb, &[]);
                    self.b.switch_to_block(body);
                    let (cs, ce, ch, next_pos) = if name == "rsplit_once" {
                        let (s, c) = self.emit_decode_utf8_char_back(hptr, pos);
                        (s, pos, c, s)
                    } else {
                        let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
                        let p0 = self.b.binary(BinaryOp::Iadd, hptr, pp);
                        let (c, w) = self.emit_decode_utf8_char(p0);
                        let e = self.b.binary(BinaryOp::Iadd, pos, w);
                        (pos, e, c, e)
                    };
                    let np_var = self.b.declare_var(Type::I64);
                    self.b.def_var(np_var, next_pos);
                    self.b.def_var(found_start, cs);
                    self.b.def_var(found_end, ce);
                    let m = self.emit_match_char_pat(ch, cpat, expr)?;
                    if !self.dead() {
                        self.b.brif(m, found_bb, &[], step, &[]);
                        self.b.switch_to_block(step);
                        let npv = self.b.use_var(np_var);
                        self.b.def_var(pos_var, npv);
                        self.b.jump(head, &[]);
                    }
                }
            }
            self.b.switch_to_block(found_bb);
            let pos = self.b.use_var(found_start);
            let after_off = self.b.use_var(found_end);
            let after_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, after_off);
            let right_ptr = self.b.binary(BinaryOp::Iadd, hptr, after_off_p);
            let right_len = self.b.binary(BinaryOp::Isub, hlen, after_off);
            let tup = self.construct(tup_ty, NONE, &[V::Pair(hptr, pos), V::Pair(right_ptr, right_len)])?;
            let sval = self.construct(ret_ty, some_v, &[tup])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            self.emit_drop_str_pat(&pat)?;
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if values.len() == 2
            && (name == "eq" || name == "ne")
            && rk.is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
            && let Some(val) = self.try_inline_eq(values[0], values[1], name == "ne", expr)?
        {
            return Ok(Some(val));
        }

        if let Some(v) = self.try_lower_iter_fmt_method(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        self.try_lower_sync_map_str_cmp_method(def, values, ret_ty, expr)
    }

    pub(super) fn str_pattern_as_slice(&mut self, pat: (V, Ty), _expr: u32) -> R<Option<(Value, Value)>> {
        let mut val = pat.0;
        let mut ty = pat.1;
        if self.world.tys.kind(ty).is_ref() {
            let inner = self.world.tys.inner(ty);
            if inner == Tys::STR {
                return self.pair(val, ty).map(Some);
            }
            if self.world.tys.kind(inner).is_ref() && self.world.tys.inner(inner) == Tys::STR {
                let p = self.scalar(val, ty)?;
                let sp = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                let sl = self.b.load(Type::I64, MemFlags::aligned(8), p, 8);
                return Ok(Some((sp, sl)));
            }
            if self.world.tys.kind(inner).is_ref() {
                let p = self.scalar(val, ty)?;
                let p2 = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                val = V::Scalar(p2);
                ty = inner;
            }
            let inner2 = self.world.tys.inner(ty);
            if self.world.tys.kind(inner2) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner2))
                && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner2)?
            {
                let p = self.scalar(val, ty)?;
                let sp = self.b.load(Type::Ptr, MemFlags::aligned(8), p, ptr_off as i32);
                let sl = self.b.load(Type::I64, MemFlags::aligned(8), p, len_off as i32);
                return Ok(Some((sp, sl)));
            }
        }
        Ok(None)
    }

    fn classify_str_pattern(&mut self, pat: (V, Ty), expr: u32) -> R<Option<StrPat>> {
        if pat.1 == Tys::CHAR {
            let ch = self.scalar(pat.0, Tys::CHAR)?;
            let (bp, bl) = self.emit_encode_char_utf8(ch)?;
            return Ok(Some(StrPat::Bytes(bp, bl)));
        }
        if let Some((sp, sl)) = self.str_pattern_as_slice(pat, expr)? {
            return Ok(Some(StrPat::Bytes(sp, sl)));
        }
        let pk = self.world.tys.kind(pat.1);
        if pk == K::Array && self.world.tys.inner(pat.1) == Tys::CHAR {
            let n = self.world.tys.b(pat.1) as u64;
            let p = self.spill(pat.0, pat.1)?;
            let addr = self.place_addr(p, pat.1, expr)?;
            return Ok(Some(StrPat::CharSlice(addr, self.b.iconst(Type::I64, n as u128))));
        }
        if pk.is_ref() {
            let inner = self.world.tys.inner(pat.1);
            let ik = self.world.tys.kind(inner);
            if ik == K::Array && self.world.tys.inner(inner) == Tys::CHAR {
                let n = self.world.tys.b(inner) as u64;
                let addr = self.scalar(pat.0, pat.1)?;
                return Ok(Some(StrPat::CharSlice(addr, self.b.iconst(Type::I64, n as u128))));
            }
            if ik == K::Slice && self.world.tys.inner(inner) == Tys::CHAR {
                let (addr, len) = self.pair(pat.0, pat.1)?;
                return Ok(Some(StrPat::CharSlice(addr, len)));
            }
        }
        if matches!(pk, K::Closure | K::FnDef | K::FnPtr) {
            let lay = self.lay(pat.1)?;
            let place = if lay.size == 0 {
                Place::Mem(self.slot(1, 1)?, None)
            } else {
                self.spill(pat.0, pat.1)?
            };
            return Ok(Some(StrPat::CharPred(place, pat.1)));
        }
        Ok(None)
    }

    fn emit_match_char_pat(&mut self, ch: Value, pat: &StrPat, expr: u32) -> R<Value> {
        match *pat {
            StrPat::Bytes(_, _) => Ok(self.b.iconst(Type::I8, 0)),
            StrPat::CharSlice(arr_ptr, arr_len) => {
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let four64 = self.b.iconst(Type::I64, 4);
                let f8 = self.b.iconst(Type::I8, 0);
                let t8 = self.b.iconst(Type::I8, 1);
                let idx_var = self.b.declare_var(Type::I64);
                let res_var = self.b.declare_var(Type::I8);
                self.b.def_var(idx_var, zero64);
                self.b.def_var(res_var, f8);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let hit = self.b.create_block();
                let step = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let i = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, i, arr_len);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let off = self.b.binary(BinaryOp::Imul, i, four64);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let ep = self.b.binary(BinaryOp::Iadd, arr_ptr, off_p);
                let ec = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
                let eq = self.b.icmp(IntCC::Eq, ch, ec);
                self.b.brif(eq, hit, &[], step, &[]);
                self.b.switch_to_block(hit);
                self.b.def_var(res_var, t8);
                self.b.jump(done, &[]);
                self.b.switch_to_block(step);
                let ni = self.b.binary(BinaryOp::Iadd, i, one64);
                self.b.def_var(idx_var, ni);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
                Ok(self.b.use_var(res_var))
            }
            StrPat::CharPred(place, pty) => {
                let res = match self.world.tys.kind(pty) {
                    K::Closure => self.call_closure_place(place, pty, &[(V::Scalar(ch), Tys::CHAR)], expr)?,
                    K::FnPtr => {
                        let fv = self.read(place, pty)?;
                        self.call_fn_ptr_values(fv, pty, &[(V::Scalar(ch), Tys::CHAR)], Tys::BOOL, expr)?
                    }
                    K::FnDef => {
                        let fdef = self.world.tys.a(pty);
                        if self.world.path_small(fdef) == "core::char::methods::<impl char>::is_whitespace"
                            || (self.world.name(fdef) == "is_whitespace" && self.world.path_small(fdef).contains("char"))
                        {
                            let c20 = self.b.iconst(Type::I32, 0x20);
                            let c09 = self.b.iconst(Type::I32, 0x09);
                            let c0d = self.b.iconst(Type::I32, 0x0d);
                            let c85 = self.b.iconst(Type::I32, 0x85);
                            let ca0 = self.b.iconst(Type::I32, 0xa0);
                            let c1680 = self.b.iconst(Type::I32, 0x1680);
                            let c2000 = self.b.iconst(Type::I32, 0x2000);
                            let c200a = self.b.iconst(Type::I32, 0x200a);
                            let c2028 = self.b.iconst(Type::I32, 0x2028);
                            let c2029 = self.b.iconst(Type::I32, 0x2029);
                            let c202f = self.b.iconst(Type::I32, 0x202f);
                            let c205f = self.b.iconst(Type::I32, 0x205f);
                            let c3000 = self.b.iconst(Type::I32, 0x3000);
                            let e1 = self.b.icmp(IntCC::Eq, ch, c20);
                            let ge9 = self.b.icmp(IntCC::Uge, ch, c09);
                            let led = self.b.icmp(IntCC::Ule, ch, c0d);
                            let r1 = self.b.binary(BinaryOp::Band, ge9, led);
                            let e2 = self.b.icmp(IntCC::Eq, ch, c85);
                            let e3 = self.b.icmp(IntCC::Eq, ch, ca0);
                            let e4 = self.b.icmp(IntCC::Eq, ch, c1680);
                            let ge20 = self.b.icmp(IntCC::Uge, ch, c2000);
                            let le2a = self.b.icmp(IntCC::Ule, ch, c200a);
                            let r2 = self.b.binary(BinaryOp::Band, ge20, le2a);
                            let e5 = self.b.icmp(IntCC::Eq, ch, c2028);
                            let e6 = self.b.icmp(IntCC::Eq, ch, c2029);
                            let e7 = self.b.icmp(IntCC::Eq, ch, c202f);
                            let e8 = self.b.icmp(IntCC::Eq, ch, c205f);
                            let e9 = self.b.icmp(IntCC::Eq, ch, c3000);
                            let mut acc = self.b.binary(BinaryOp::Bor, e1, r1);
                            for b in [e2, e3, e4, r2, e5, e6, e7, e8, e9] {
                                acc = self.b.binary(BinaryOp::Bor, acc, b);
                            }
                            V::Scalar(acc)
                        } else {
                            self.call_callable_val(V::Zst, pty, &[(V::Scalar(ch), Tys::CHAR)], Tys::BOOL, expr)?
                        }
                    }
                    _ => V::Scalar(self.b.iconst(Type::I8, 0)),
                };
                if self.dead() {
                    return Ok(self.b.iconst(Type::I8, 0));
                }
                self.scalar(res, Tys::BOOL)
            }
        }
    }

    fn emit_drop_str_pat(&mut self, pat: &StrPat) -> R<()> {
        if let StrPat::CharPred(place, pty) = *pat
            && self.needs_drop(pty)?
            && let Place::Mem(addr, None) = place
        {
            self.drop_glue(addr, pty, None)?;
        }
        Ok(())
    }

    fn emit_vec_deque_grow_one(&mut self, addr: Value, head_off: u64, len_off: u64, ptr_off: u64, cap_off: u64, elem_ty: Ty) -> R<bool> {
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size == 0 {
            return Ok(true);
        }
        let (Some(alloc_fn), Some(dealloc_fn)) = (self.alloc_import("__rust_alloc"), self.alloc_import("__rust_dealloc")) else {
            return Ok(false);
        };
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
        let need_grow = self.b.icmp(IntCC::Uge, len, cap);
        let grow_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(need_grow, grow_bb, &[], done_bb, &[]);

        self.b.switch_to_block(grow_bb);
        let zero = self.b.iconst(Type::I64, 0);
        let four = self.b.iconst(Type::I64, 4);
        let two = self.b.iconst(Type::I64, 2);
        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
        let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
        let cap_is_zero = self.b.icmp(IntCC::Eq, cap, zero);
        let doubled = self.b.binary(BinaryOp::Imul, cap, two);
        let new_cap = self.b.select(cap_is_zero, four, doubled);
        let new_bytes = self.b.binary(BinaryOp::Imul, new_cap, es);
        let new_ptr = self.b.call(alloc_fn, &[new_bytes, align], &[Type::Ptr])[0];
        let old_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);

        let has_elems = self.b.icmp(IntCC::Ugt, len, zero);
        let copy_bb = self.b.create_block();
        let copy_wrap_bb = self.b.create_block();
        let free_check_bb = self.b.create_block();
        let free_bb = self.b.create_block();
        let store_bb = self.b.create_block();
        self.b.brif(has_elems, copy_bb, &[], free_check_bb, &[]);

        self.b.switch_to_block(copy_bb);
        let tail_avail = self.b.binary(BinaryOp::Isub, cap, head);
        let len_le_avail = self.b.icmp(IntCC::Ule, len, tail_avail);
        let first_cnt = self.b.select(len_le_avail, len, tail_avail);
        let head_bytes = self.b.binary(BinaryOp::Imul, head, es);
        let head_p = self.b.cast(CastOp::Bitcast, Type::Ptr, head_bytes);
        let src1 = self.b.binary(BinaryOp::Iadd, old_ptr, head_p);
        let first_bytes = self.b.binary(BinaryOp::Imul, first_cnt, es);
        self.b.memcpy(new_ptr, src1, first_bytes);
        let second_cnt = self.b.binary(BinaryOp::Isub, len, first_cnt);
        let has_second = self.b.icmp(IntCC::Ugt, second_cnt, zero);
        self.b.brif(has_second, copy_wrap_bb, &[], free_check_bb, &[]);

        self.b.switch_to_block(copy_wrap_bb);
        let first_p = self.b.cast(CastOp::Bitcast, Type::Ptr, first_bytes);
        let dst2 = self.b.binary(BinaryOp::Iadd, new_ptr, first_p);
        let second_bytes = self.b.binary(BinaryOp::Imul, second_cnt, es);
        self.b.memcpy(dst2, old_ptr, second_bytes);
        self.b.jump(free_check_bb, &[]);

        self.b.switch_to_block(free_check_bb);
        let has_old = self.b.icmp(IntCC::Ugt, cap, zero);
        self.b.brif(has_old, free_bb, &[], store_bb, &[]);

        self.b.switch_to_block(free_bb);
        let old_bytes = self.b.binary(BinaryOp::Imul, cap, es);
        self.b.call(dealloc_fn, &[old_ptr, old_bytes, align], &[]);
        self.b.jump(store_bb, &[]);

        self.b.switch_to_block(store_bb);
        self.b.store(MemFlags::aligned(8), zero, addr, head_off as i32);
        self.b.store(MemFlags::aligned(8), new_ptr, addr, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), new_cap, addr, cap_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    pub(super) fn emit_encode_char_utf8(&mut self, ch: Value) -> R<(Value, Value)> {
        let buf = self.slot(4, 1)?;
        let len_var = self.b.declare_var(Type::I64);
        let c80 = self.b.iconst(Type::I32, 0x80);
        let c800 = self.b.iconst(Type::I32, 0x800);
        let c10000 = self.b.iconst(Type::I32, 0x10000);
        let lt1 = self.b.icmp(IntCC::Ult, ch, c80);
        let lt2 = self.b.icmp(IntCC::Ult, ch, c800);
        let lt3 = self.b.icmp(IntCC::Ult, ch, c10000);
        let b1_bb = self.b.create_block();
        let c2_bb = self.b.create_block();
        let b2_bb = self.b.create_block();
        let c3_bb = self.b.create_block();
        let b3_bb = self.b.create_block();
        let b4_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(lt1, b1_bb, &[], c2_bb, &[]);

        self.b.switch_to_block(b1_bb);
        let q0 = self.b.cast(CastOp::Trunc, Type::I8, ch);
        self.b.store(MemFlags::aligned(1), q0, buf, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(len_var, one64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(c2_bb);
        self.b.brif(lt2, b2_bb, &[], c3_bb, &[]);

        self.b.switch_to_block(b2_bb);
        let s6 = self.b.iconst(Type::I32, 6);
        let m3f = self.b.iconst(Type::I32, 0x3f);
        let pc0 = self.b.iconst(Type::I32, 0xc0);
        let p80 = self.b.iconst(Type::I32, 0x80);
        let r0s = self.b.binary(BinaryOp::Ushr, ch, s6);
        let r0 = self.b.binary(BinaryOp::Bor, r0s, pc0);
        let r1m = self.b.binary(BinaryOp::Band, ch, m3f);
        let r1 = self.b.binary(BinaryOp::Bor, r1m, p80);
        let r0b = self.b.cast(CastOp::Trunc, Type::I8, r0);
        let r1b = self.b.cast(CastOp::Trunc, Type::I8, r1);
        self.b.store(MemFlags::aligned(1), r0b, buf, 0);
        self.b.store(MemFlags::aligned(1), r1b, buf, 1);
        let two64 = self.b.iconst(Type::I64, 2);
        self.b.def_var(len_var, two64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(c3_bb);
        self.b.brif(lt3, b3_bb, &[], b4_bb, &[]);

        self.b.switch_to_block(b3_bb);
        let s12 = self.b.iconst(Type::I32, 12);
        let s6b = self.b.iconst(Type::I32, 6);
        let m3fb = self.b.iconst(Type::I32, 0x3f);
        let pe0 = self.b.iconst(Type::I32, 0xe0);
        let p80b = self.b.iconst(Type::I32, 0x80);
        let u0s = self.b.binary(BinaryOp::Ushr, ch, s12);
        let u0 = self.b.binary(BinaryOp::Bor, u0s, pe0);
        let u1s = self.b.binary(BinaryOp::Ushr, ch, s6b);
        let u1m = self.b.binary(BinaryOp::Band, u1s, m3fb);
        let u1 = self.b.binary(BinaryOp::Bor, u1m, p80b);
        let u2m = self.b.binary(BinaryOp::Band, ch, m3fb);
        let u2 = self.b.binary(BinaryOp::Bor, u2m, p80b);
        let u0b = self.b.cast(CastOp::Trunc, Type::I8, u0);
        let u1b = self.b.cast(CastOp::Trunc, Type::I8, u1);
        let u2b = self.b.cast(CastOp::Trunc, Type::I8, u2);
        self.b.store(MemFlags::aligned(1), u0b, buf, 0);
        self.b.store(MemFlags::aligned(1), u1b, buf, 1);
        self.b.store(MemFlags::aligned(1), u2b, buf, 2);
        let three64 = self.b.iconst(Type::I64, 3);
        self.b.def_var(len_var, three64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(b4_bb);
        let s18 = self.b.iconst(Type::I32, 18);
        let s12c = self.b.iconst(Type::I32, 12);
        let s6c = self.b.iconst(Type::I32, 6);
        let m3fc = self.b.iconst(Type::I32, 0x3f);
        let pf0 = self.b.iconst(Type::I32, 0xf0);
        let p80c = self.b.iconst(Type::I32, 0x80);
        let w0s = self.b.binary(BinaryOp::Ushr, ch, s18);
        let w0 = self.b.binary(BinaryOp::Bor, w0s, pf0);
        let w1s = self.b.binary(BinaryOp::Ushr, ch, s12c);
        let w1m = self.b.binary(BinaryOp::Band, w1s, m3fc);
        let w1 = self.b.binary(BinaryOp::Bor, w1m, p80c);
        let w2s = self.b.binary(BinaryOp::Ushr, ch, s6c);
        let w2m = self.b.binary(BinaryOp::Band, w2s, m3fc);
        let w2 = self.b.binary(BinaryOp::Bor, w2m, p80c);
        let w3m = self.b.binary(BinaryOp::Band, ch, m3fc);
        let w3 = self.b.binary(BinaryOp::Bor, w3m, p80c);
        let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
        let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
        let w2b = self.b.cast(CastOp::Trunc, Type::I8, w2);
        let w3b = self.b.cast(CastOp::Trunc, Type::I8, w3);
        self.b.store(MemFlags::aligned(1), w0b, buf, 0);
        self.b.store(MemFlags::aligned(1), w1b, buf, 1);
        self.b.store(MemFlags::aligned(1), w2b, buf, 2);
        self.b.store(MemFlags::aligned(1), w3b, buf, 3);
        let four64 = self.b.iconst(Type::I64, 4);
        self.b.def_var(len_var, four64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok((buf, self.b.use_var(len_var)))
    }

    fn emit_str_search(&mut self, hptr: Value, hlen: Value, nptr: Value, nlen: Value, op: &str) -> Value {
        let memcmp = self.ctx.get_or_declare_func(
            self.module,
            "memcmp",
            Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
            Linkage::Import,
            Visibility::Default,
        );
        let res_var = self.b.declare_var(Type::I8);
        let false_v = self.b.iconst(Type::I8, 0);
        let true_v = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(res_var, false_v);
        let fits = self.b.icmp(IntCC::Ule, nlen, hlen);
        let check_empty = self.b.create_block();
        let search_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(fits, check_empty, &[], done_bb, &[]);
        self.b.switch_to_block(check_empty);
        let empty = self.b.icmp(IntCC::Eq, nlen, zero64);
        self.b.def_var(res_var, true_v);
        self.b.brif(empty, done_bb, &[], search_bb, &[]);
        self.b.switch_to_block(search_bb);
        match op {
            "starts_with" => {
                let c = self.b.call(memcmp, &[hptr, nptr, nlen], &[Type::I32])[0];
                let eq = self.b.icmp(IntCC::Eq, c, zero32);
                self.b.def_var(res_var, eq);
                self.b.jump(done_bb, &[]);
            }
            "ends_with" => {
                let diff = self.b.binary(BinaryOp::Isub, hlen, nlen);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, diff);
                let start_p = self.b.binary(BinaryOp::Iadd, hptr, off_p);
                let c = self.b.call(memcmp, &[start_p, nptr, nlen], &[Type::I32])[0];
                let eq = self.b.icmp(IntCC::Eq, c, zero32);
                self.b.def_var(res_var, eq);
                self.b.jump(done_bb, &[]);
            }
            _ => {
                self.b.def_var(res_var, false_v);
                let limit = self.b.binary(BinaryOp::Isub, hlen, nlen);
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero64);
                let head = self.b.create_block();
                let body = self.b.create_block();
                let found = self.b.create_block();
                self.b.jump(head, &[]);
                self.b.switch_to_block(head);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ule, idx, limit);
                self.b.brif(more, body, &[], done_bb, &[]);
                self.b.switch_to_block(body);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                let at = self.b.binary(BinaryOp::Iadd, hptr, off_p);
                let c = self.b.call(memcmp, &[at, nptr, nlen], &[Type::I32])[0];
                let eq = self.b.icmp(IntCC::Eq, c, zero32);
                let next = self.b.binary(BinaryOp::Iadd, idx, one64);
                self.b.def_var(idx_var, next);
                self.b.brif(eq, found, &[], head, &[]);
                self.b.switch_to_block(found);
                self.b.def_var(res_var, true_v);
                self.b.jump(done_bb, &[]);
            }
        }
        self.b.switch_to_block(done_bb);
        self.b.use_var(res_var)
    }

    fn try_lower_option_result_method(&mut self, name: &str, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);
        let opt_def = self.world.prelude_def("Option", true);
        let res_def = self.world.prelude_def("Result", true);

        if rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Adt {
                let adt = self.world.tys.a(inner);
                if Some(adt) == opt_def && self.world.tys.args_of(inner).len() == 1 {
                    let t_ty = self.world.tys.arg(inner, 0);
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    let place = Place::Mem(addr, None);
                    let some_v = self
                        .adt_variant_by_name(adt, "Some")
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    let none_v = self
                        .adt_variant_by_name(adt, "None")
                        .ok_or(Error::Unsupported("Option::None", expr))?;
                    match name {
                        "as_ref" | "as_mut"
                            if values.len() == 1 && self.world.tys.kind(ret_ty) == K::Adt && Some(self.world.tys.a(ret_ty)) == opt_def =>
                        {
                            let dest = self.dest(ret_ty)?;
                            let some_bb = self.b.create_block();
                            let none_bb = self.b.create_block();
                            let join = self.b.create_block();
                            if let Some(cond) = self.variant_test(place, inner, some_v)? {
                                self.b.brif(cond, some_bb, &[], none_bb, &[]);
                            } else {
                                self.b.jump(some_bb, &[]);
                            }
                            self.b.switch_to_block(some_bb);
                            let fp = self.project_field_any(place, inner, some_v, 0, expr)?;
                            let faddr = self.place_addr(fp, t_ty, expr)?;
                            let sval = self.construct(ret_ty, some_v, &[V::Scalar(faddr)])?;
                            if let Some(d) = dest {
                                self.store(d, sval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(none_bb);
                            let nval = self.construct(ret_ty, none_v, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(join);
                            return match dest {
                                Some(d) => self.read(d, ret_ty).map(Some),
                                None => Ok(Some(V::Zst)),
                            };
                        }
                        "as_deref" | "as_deref_mut"
                            if values.len() == 1
                                && self.world.tys.kind(ret_ty) == K::Adt
                                && Some(self.world.tys.a(ret_ty)) == opt_def
                                && self.world.tys.args_of(ret_ty).len() == 1
                                && self.world.tys.kind(self.world.tys.arg(ret_ty, 0))
                                    == if name == "as_deref_mut" { K::RefMut } else { K::Ref } =>
                        {
                            let out_ref_ty = self.world.tys.arg(ret_ty, 0);
                            let out_inner = self.world.tys.inner(out_ref_ty);
                            let is_ref_deref = if name == "as_deref_mut" {
                                self.world.tys.kind(t_ty) == K::RefMut && self.world.tys.inner(t_ty) == out_inner
                            } else {
                                self.world.tys.kind(t_ty).is_ref() && self.world.tys.inner(t_ty) == out_inner
                            };
                            let is_mut = name == "as_deref_mut";
                            let local_deref = if is_mut {
                                self.world
                                    .lang_def("deref_mut")
                                    .and_then(|tr| self.world.trait_method(tr, "deref_mut"))
                                    .and_then(|m| self.world.resolve_trait_call(m, &[t_ty]))
                            } else {
                                self.world
                                    .lang_def("deref")
                                    .and_then(|tr| self.world.trait_method(tr, "deref"))
                                    .and_then(|m| self.world.resolve_trait_call(m, &[t_ty]))
                            }
                            .filter(|(impl_fn, _)| !self.world.ext.def_src.contains_key(impl_fn));
                            let is_path_or_os_deref = self.world.tys.kind(t_ty) == K::Adt
                                && self.world.tys.kind(out_inner) == K::Adt
                                && matches!(
                                    (
                                        self.world.path_small(self.world.tys.a(t_ty)).as_str(),
                                        self.world.path_small(self.world.tys.a(out_inner)).as_str(),
                                    ),
                                    ("std::path::PathBuf", "std::path::Path") | ("std::ffi::os_str::OsString", "std::ffi::os_str::OsStr")
                                )
                                && self.vec_field_offsets(t_ty)?.is_some();
                            let is_box_deref = self.world.tys.kind(t_ty) == K::Adt
                                && (self.world.prelude_def("Box", true) == Some(self.world.tys.a(t_ty))
                                    || self.world.lang_def("owned_box") == Some(self.world.tys.a(t_ty)))
                                && self.world.tys.args_of(t_ty).first().copied() == Some(out_inner)
                                && matches!(self.lay(t_ty)?.repr, Repr::Scalar(_) | Repr::Pair(_, _));
                            let can_deref = is_ref_deref
                                || is_path_or_os_deref
                                || is_box_deref
                                || (matches!(self.world.tys.kind(out_inner), K::Slice | K::Str) && self.vec_field_offsets(t_ty)?.is_some())
                                || local_deref.is_some();
                            if can_deref {
                                let dest = self.dest(ret_ty)?;
                                let some_bb = self.b.create_block();
                                let none_bb = self.b.create_block();
                                let join = self.b.create_block();
                                if let Some(cond) = self.variant_test(place, inner, some_v)? {
                                    self.b.brif(cond, some_bb, &[], none_bb, &[]);
                                } else {
                                    self.b.jump(some_bb, &[]);
                                }
                                self.b.switch_to_block(some_bb);
                                let fp = self.project_field_any(place, inner, some_v, 0, expr)?;
                                let faddr = self.place_addr(fp, t_ty, expr)?;
                                let dval_opt = if is_path_or_os_deref && let Some((po, _, lo, _)) = self.vec_field_offsets(t_ty)? {
                                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), faddr, po as i32);
                                    let len = self.b.load(Type::I64, MemFlags::aligned(8), faddr, lo as i32);
                                    Some(V::Pair(ptr, len))
                                } else if is_box_deref && matches!(self.lay(t_ty)?.repr, Repr::Pair(_, _)) {
                                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), faddr, 0);
                                    let meta = self.b.load(Type::I64, MemFlags::aligned(8), faddr, 8);
                                    Some(V::Pair(ptr, meta))
                                } else if let Some(dval) = self.try_inline_deref(faddr, t_ty, out_inner)? {
                                    Some(dval)
                                } else if let Some((impl_fn, impl_args)) = local_deref {
                                    let args_t = self.world.tys.tuple(&impl_args);
                                    let abi = self.abi_for(impl_fn, args_t, expr)?;
                                    let in_ref = self.world.tys.reference(t_ty, is_mut);
                                    let out_ref = self.world.tys.reference(out_inner, is_mut);
                                    Some(self.call_args(&abi, &[(V::Scalar(faddr), in_ref)], out_ref)?)
                                } else {
                                    None
                                };
                                if let Some(dval) = dval_opt
                                    && !self.dead()
                                {
                                    let sval = self.construct(ret_ty, some_v, &[dval])?;
                                    if let Some(d) = dest {
                                        self.store(d, sval, ret_ty)?;
                                    }
                                    self.b.jump(join, &[]);
                                }
                                self.b.switch_to_block(none_bb);
                                let nval = self.construct(ret_ty, none_v, &[])?;
                                if let Some(d) = dest {
                                    self.store(d, nval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                                self.b.switch_to_block(join);
                                return match dest {
                                    Some(d) => self.read(d, ret_ty).map(Some),
                                    None => Ok(Some(V::Zst)),
                                };
                            }
                        }
                        "take" if values.len() == 1 && rk == K::RefMut && ret_ty == inner => {
                            let old = self.read(place, inner)?;
                            let old_p = self.spill(old, inner)?;
                            let nval = self.construct(inner, none_v, &[])?;
                            self.store(place, nval, inner)?;
                            return self.read(old_p, inner).map(Some);
                        }
                        "replace" if values.len() == 2 && rk == K::RefMut && ret_ty == inner => {
                            let old = self.read(place, inner)?;
                            let old_p = self.spill(old, inner)?;
                            let sval = self.construct(inner, some_v, &[values[1].0])?;
                            self.store(place, sval, inner)?;
                            return self.read(old_p, inner).map(Some);
                        }
                        _ => {}
                    }
                }
                if Some(adt) == res_def && self.world.tys.args_of(inner).len() == 2 {
                    let t_ty = self.world.tys.arg(inner, 0);
                    let e_ty = self.world.tys.arg(inner, 1);
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    let place = Place::Mem(addr, None);
                    let ok_v = self.adt_variant_by_name(adt, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                    let err_v = self
                        .adt_variant_by_name(adt, "Err")
                        .ok_or(Error::Unsupported("Result::Err", expr))?;
                    if matches!(name, "as_ref" | "as_mut")
                        && values.len() == 1
                        && self.world.tys.kind(ret_ty) == K::Adt
                        && Some(self.world.tys.a(ret_ty)) == res_def
                    {
                        let dest = self.dest(ret_ty)?;
                        let ok_bb = self.b.create_block();
                        let err_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(cond) = self.variant_test(place, inner, ok_v)? {
                            self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                        } else {
                            self.b.jump(ok_bb, &[]);
                        }
                        self.b.switch_to_block(ok_bb);
                        let ok_p = self.project_field_any(place, inner, ok_v, 0, expr)?;
                        let ok_addr = self.place_addr(ok_p, t_ty, expr)?;
                        let oval = self.construct(ret_ty, ok_v, &[V::Scalar(ok_addr)])?;
                        if let Some(d) = dest {
                            self.store(d, oval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(err_bb);
                        let err_p = self.project_field_any(place, inner, err_v, 0, expr)?;
                        let err_addr = self.place_addr(err_p, e_ty, expr)?;
                        let eval = self.construct(ret_ty, err_v, &[V::Scalar(err_addr)])?;
                        if let Some(d) = dest {
                            self.store(d, eval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                    if matches!(name, "as_deref" | "as_deref_mut")
                        && values.len() == 1
                        && self.world.tys.kind(ret_ty) == K::Adt
                        && Some(self.world.tys.a(ret_ty)) == res_def
                        && self.world.tys.args_of(ret_ty).len() == 2
                        && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == if name == "as_deref_mut" { K::RefMut } else { K::Ref }
                    {
                        let out_ref_ty = self.world.tys.arg(ret_ty, 0);
                        let out_inner = self.world.tys.inner(out_ref_ty);
                        let is_mut = name == "as_deref_mut";
                        let is_ref_deref = if is_mut {
                            self.world.tys.kind(t_ty) == K::RefMut && self.world.tys.inner(t_ty) == out_inner
                        } else {
                            self.world.tys.kind(t_ty).is_ref() && self.world.tys.inner(t_ty) == out_inner
                        };
                        let local_deref = if is_mut {
                            self.world
                                .lang_def("deref_mut")
                                .and_then(|tr| self.world.trait_method(tr, "deref_mut"))
                                .and_then(|m| self.world.resolve_trait_call(m, &[t_ty]))
                        } else {
                            self.world
                                .lang_def("deref")
                                .and_then(|tr| self.world.trait_method(tr, "deref"))
                                .and_then(|m| self.world.resolve_trait_call(m, &[t_ty]))
                        }
                        .filter(|(impl_fn, _)| !self.world.ext.def_src.contains_key(impl_fn));
                        let is_path_or_os_deref = self.world.tys.kind(t_ty) == K::Adt
                            && self.world.tys.kind(out_inner) == K::Adt
                            && matches!(
                                (
                                    self.world.path_small(self.world.tys.a(t_ty)).as_str(),
                                    self.world.path_small(self.world.tys.a(out_inner)).as_str(),
                                ),
                                ("std::path::PathBuf", "std::path::Path") | ("std::ffi::os_str::OsString", "std::ffi::os_str::OsStr")
                            )
                            && self.vec_field_offsets(t_ty)?.is_some();
                        let is_box_deref = self.world.tys.kind(t_ty) == K::Adt
                            && (self.world.prelude_def("Box", true) == Some(self.world.tys.a(t_ty))
                                || self.world.lang_def("owned_box") == Some(self.world.tys.a(t_ty)))
                            && self.world.tys.args_of(t_ty).first().copied() == Some(out_inner)
                            && matches!(self.lay(t_ty)?.repr, Repr::Scalar(_) | Repr::Pair(_, _));
                        let can_deref = is_ref_deref
                            || is_path_or_os_deref
                            || is_box_deref
                            || (matches!(self.world.tys.kind(out_inner), K::Slice | K::Str) && self.vec_field_offsets(t_ty)?.is_some())
                            || local_deref.is_some();
                        if can_deref {
                            let dest = self.dest(ret_ty)?;
                            let ok_bb = self.b.create_block();
                            let err_bb = self.b.create_block();
                            let join = self.b.create_block();
                            if let Some(cond) = self.variant_test(place, inner, ok_v)? {
                                self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                            } else {
                                self.b.jump(ok_bb, &[]);
                            }
                            self.b.switch_to_block(ok_bb);
                            let ok_p = self.project_field_any(place, inner, ok_v, 0, expr)?;
                            let ok_addr = self.place_addr(ok_p, t_ty, expr)?;
                            let dval_opt = if is_path_or_os_deref && let Some((po, _, lo, _)) = self.vec_field_offsets(t_ty)? {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ok_addr, po as i32);
                                let len = self.b.load(Type::I64, MemFlags::aligned(8), ok_addr, lo as i32);
                                Some(V::Pair(ptr, len))
                            } else if is_box_deref && matches!(self.lay(t_ty)?.repr, Repr::Pair(_, _)) {
                                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ok_addr, 0);
                                let meta = self.b.load(Type::I64, MemFlags::aligned(8), ok_addr, 8);
                                Some(V::Pair(ptr, meta))
                            } else if let Some(dval) = self.try_inline_deref(ok_addr, t_ty, out_inner)? {
                                Some(dval)
                            } else if let Some((impl_fn, impl_args)) = local_deref {
                                let args_t = self.world.tys.tuple(&impl_args);
                                let abi = self.abi_for(impl_fn, args_t, expr)?;
                                let in_ref = self.world.tys.reference(t_ty, is_mut);
                                let out_ref = self.world.tys.reference(out_inner, is_mut);
                                Some(self.call_args(&abi, &[(V::Scalar(ok_addr), in_ref)], out_ref)?)
                            } else {
                                None
                            };
                            if let Some(dval) = dval_opt
                                && !self.dead()
                            {
                                let oval = self.construct(ret_ty, ok_v, &[dval])?;
                                if let Some(d) = dest {
                                    self.store(d, oval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                            self.b.switch_to_block(err_bb);
                            let err_p = self.project_field_any(place, inner, err_v, 0, expr)?;
                            let err_addr = self.place_addr(err_p, e_ty, expr)?;
                            let eval = self.construct(ret_ty, err_v, &[V::Scalar(err_addr)])?;
                            if let Some(d) = dest {
                                self.store(d, eval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(join);
                            return match dest {
                                Some(d) => self.read(d, ret_ty).map(Some),
                                None => Ok(Some(V::Zst)),
                            };
                        }
                    }
                }
            }
            if self.world.tys.kind(inner) == K::Adt {
                let iadt = self.world.tys.a(inner);
                if name == "next"
                    && rk == K::RefMut
                    && values.len() == 1
                    && self.world.lang_def("Range") == Some(iadt)
                    && self.world.tys.args_of(inner).len() == 1
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && Some(self.world.tys.a(ret_ty)) == opt_def
                {
                    let elem_ty = self.world.tys.arg(inner, 0);
                    let ek = self.world.tys.kind(elem_ty);
                    if ek.is_int() && !matches!(ek, K::I128 | K::U128) && self.world.load_adt(iadt) {
                        let (lay, ftys) = self.field_layout(inner, expr)?;
                        let fields = self.world.def_fields[iadt as usize].clone();
                        let start_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "start");
                        let end_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "end");
                        if let (Some(si), Some(ei)) = (start_idx, end_idx)
                            && ftys[si] == elem_ty
                            && ftys[ei] == elem_ty
                        {
                            let addr = self.scalar(values[0].0, recv_ty)?;
                            let start_off = lay.offsets[si];
                            let end_off = lay.offsets[ei];
                            let start_addr = if start_off == 0 {
                                addr
                            } else {
                                let o = self.b.iconst(Type::Ptr, start_off as u128);
                                self.b.binary(BinaryOp::Iadd, addr, o)
                            };
                            let end_addr = if end_off == 0 {
                                addr
                            } else {
                                let o = self.b.iconst(Type::Ptr, end_off as u128);
                                self.b.binary(BinaryOp::Iadd, addr, o)
                            };
                            let sv = self.read(Place::Mem(start_addr, None), elem_ty)?;
                            let ev = self.read(Place::Mem(end_addr, None), elem_ty)?;
                            let s_sc = self.scalar(sv, elem_ty)?;
                            let e_sc = self.scalar(ev, elem_ty)?;
                            let cc = if ek.is_signed() { IntCC::Slt } else { IntCC::Ult };
                            let has_next = self.b.icmp(cc, s_sc, e_sc);
                            let oadt = self.world.tys.a(ret_ty);
                            let some_v = self
                                .adt_variant_by_name(oadt, "Some")
                                .ok_or(Error::Unsupported("Option::Some", expr))?;
                            let none_v = self
                                .adt_variant_by_name(oadt, "None")
                                .ok_or(Error::Unsupported("Option::None", expr))?;
                            let dest = self.dest(ret_ty)?;
                            let some_bb = self.b.create_block();
                            let none_bb = self.b.create_block();
                            let join = self.b.create_block();
                            self.b.brif(has_next, some_bb, &[], none_bb, &[]);
                            self.b.switch_to_block(some_bb);
                            let ir_ty = self.b.body.value_type(s_sc);
                            let one = self.b.iconst(ir_ty, 1);
                            let next_s = self.b.binary(BinaryOp::Iadd, s_sc, one);
                            self.store(Place::Mem(start_addr, None), V::Scalar(next_s), elem_ty)?;
                            let sval = self.construct(ret_ty, some_v, &[V::Scalar(s_sc)])?;
                            if let Some(d) = dest {
                                self.store(d, sval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(none_bb);
                            let nval = self.construct(ret_ty, none_v, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(join);
                            return match dest {
                                Some(d) => self.read(d, ret_ty).map(Some),
                                None => Ok(Some(V::Zst)),
                            };
                        }
                    }
                }
                if name == "contains"
                    && values.len() == 2
                    && ret_ty == Tys::BOOL
                    && self.world.tys.kind(values[1].1).is_ref()
                    && self.world.tys.args_of(inner).len() == 1
                {
                    let is_range = self.world.lang_def("Range") == Some(iadt);
                    let is_range_inc = self.world.lang_def("RangeInclusive") == Some(iadt);
                    if (is_range || is_range_inc) && self.world.load_adt(iadt) {
                        let elem_ty = self.world.tys.arg(inner, 0);
                        let item_ty = self.world.tys.inner(values[1].1);
                        let ek = self.world.tys.kind(elem_ty);
                        if elem_ty == item_ty && (ek.is_int() || ek == K::Char) {
                            let (lay, ftys) = self.field_layout(inner, expr)?;
                            let fields = self.world.def_fields[iadt as usize].clone();
                            let start_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "start");
                            let end_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "end");
                            let exh_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "exhausted");
                            if let (Some(si), Some(ei)) = (start_idx, end_idx)
                                && ftys[si] == elem_ty
                                && ftys[ei] == elem_ty
                                && (is_range || exh_idx.is_some())
                            {
                                let addr = self.scalar(values[0].0, recv_ty)?;
                                let item_ptr = self.scalar(values[1].0, values[1].1)?;
                                let item_v = self.read(Place::Mem(item_ptr, None), elem_ty)?;
                                let item_s = self.scalar(item_v, elem_ty)?;
                                let start_addr = if lay.offsets[si] == 0 {
                                    addr
                                } else {
                                    let o = self.b.iconst(Type::Ptr, lay.offsets[si] as u128);
                                    self.b.binary(BinaryOp::Iadd, addr, o)
                                };
                                let end_addr = if lay.offsets[ei] == 0 {
                                    addr
                                } else {
                                    let o = self.b.iconst(Type::Ptr, lay.offsets[ei] as u128);
                                    self.b.binary(BinaryOp::Iadd, addr, o)
                                };
                                let sv = self.read(Place::Mem(start_addr, None), elem_ty)?;
                                let ev = self.read(Place::Mem(end_addr, None), elem_ty)?;
                                let s_sc = self.scalar(sv, elem_ty)?;
                                let e_sc = self.scalar(ev, elem_ty)?;
                                let (ge_cc, hi_cc) = match (ek.is_signed(), is_range_inc) {
                                    (true, false) => (IntCC::Sge, IntCC::Slt),
                                    (true, true) => (IntCC::Sge, IntCC::Sle),
                                    (false, false) => (IntCC::Uge, IntCC::Ult),
                                    (false, true) => (IntCC::Uge, IntCC::Ule),
                                };
                                let lo_ok = self.b.icmp(ge_cc, item_s, s_sc);
                                let hi_ok = self.b.icmp(hi_cc, item_s, e_sc);
                                let mut ok = self.b.binary(BinaryOp::Band, lo_ok, hi_ok);
                                if let Some(xi) = exh_idx
                                    && is_range_inc
                                {
                                    let exh_addr = if lay.offsets[xi] == 0 {
                                        addr
                                    } else {
                                        let o = self.b.iconst(Type::Ptr, lay.offsets[xi] as u128);
                                        self.b.binary(BinaryOp::Iadd, addr, o)
                                    };
                                    let exh_v = self.read(Place::Mem(exh_addr, None), ftys[xi])?;
                                    let exh_s = self.scalar(exh_v, ftys[xi])?;
                                    let zero = self.b.iconst(Type::I8, 0);
                                    let not_exh = self.b.icmp(IntCC::Eq, exh_s, zero);
                                    ok = self.b.binary(BinaryOp::Band, ok, not_exh);
                                }
                                return Ok(Some(V::Scalar(ok)));
                            }
                        }
                    }
                }
                let adt_path = self.world.path_small(iadt);
                if adt_path == "core::cell::Cell" && self.world.tys.args_of(inner).len() == 1 {
                    let elem_ty = self.world.tys.arg(inner, 0);
                    if name == "get" && values.len() == 1 && ret_ty == elem_ty && self.lay(inner)?.size == self.lay(elem_ty)?.size {
                        let addr = self.scalar(values[0].0, recv_ty)?;
                        return self.read(Place::Mem(addr, None), elem_ty).map(Some);
                    }
                    if name == "set"
                        && values.len() == 2
                        && values[1].1 == elem_ty
                        && ret_ty == Tys::UNIT
                        && self.lay(inner)?.size == self.lay(elem_ty)?.size
                    {
                        let addr = self.scalar(values[0].0, recv_ty)?;
                        if self.needs_drop(elem_ty)? {
                            let old_val = self.read(Place::Mem(addr, None), elem_ty)?;
                            let old_p = self.spill(old_val, elem_ty)?;
                            self.store(Place::Mem(addr, None), values[1].0, elem_ty)?;
                            let old_a = self.place_addr(old_p, elem_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(old_a, elem_ty, pad)?;
                        } else {
                            self.store(Place::Mem(addr, None), values[1].0, elem_ty)?;
                        }
                        return Ok(Some(V::Zst));
                    }
                    if name == "replace"
                        && values.len() == 2
                        && values[1].1 == elem_ty
                        && ret_ty == elem_ty
                        && self.lay(inner)?.size == self.lay(elem_ty)?.size
                    {
                        let addr = self.scalar(values[0].0, recv_ty)?;
                        let old_val = self.read(Place::Mem(addr, None), elem_ty)?;
                        let old_p = self.spill(old_val, elem_ty)?;
                        self.store(Place::Mem(addr, None), values[1].0, elem_ty)?;
                        return self.read(old_p, elem_ty).map(Some);
                    }
                    if name == "take"
                        && values.len() == 1
                        && ret_ty == elem_ty
                        && self.lay(inner)?.size == self.lay(elem_ty)?.size
                        && let Some(def_val) = self.lower_default_of_ty(elem_ty, expr)?
                    {
                        let addr = self.scalar(values[0].0, recv_ty)?;
                        let old_val = self.read(Place::Mem(addr, None), elem_ty)?;
                        let old_p = self.spill(old_val, elem_ty)?;
                        self.store(Place::Mem(addr, None), def_val, elem_ty)?;
                        return self.read(old_p, elem_ty).map(Some);
                    }
                }
                if adt_path == "core::cell::UnsafeCell" && name == "get" && values.len() == 1 && self.world.tys.kind(ret_ty) == K::PtrMut {
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    return Ok(Some(V::Scalar(addr)));
                }
            }
            return Ok(None);
        }

        if rk == K::Bool
            && name == "then_some"
            && values.len() == 2
            && self.world.tys.kind(ret_ty) == K::Adt
            && Some(self.world.tys.a(ret_ty)) == opt_def
            && self.world.tys.args_of(ret_ty).len() == 1
            && values[1].1 == self.world.tys.arg(ret_ty, 0)
        {
            let out_t = self.world.tys.arg(ret_ty, 0);
            let adt = self.world.tys.a(ret_ty);
            let some_v = self
                .adt_variant_by_name(adt, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(adt, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let cond = self.scalar(values[0].0, Tys::BOOL)?;
            let dest = self.dest(ret_ty)?;
            let t_bb = self.b.create_block();
            let f_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(cond, t_bb, &[], f_bb, &[]);
            self.b.switch_to_block(t_bb);
            let sval = self.construct(ret_ty, some_v, &[values[1].0])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(f_bb);
            if self.needs_drop(out_t)? {
                let p = self.spill(values[1].0, out_t)?;
                let a = self.place_addr(p, out_t, expr)?;
                let pad = self.cleanup_pad()?;
                self.drop_glue(a, out_t, pad)?;
            }
            if !self.dead() {
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if name == "flatten"
            && values.len() == 1
            && rk == K::Adt
            && Some(self.world.tys.a(recv_ty)) == opt_def
            && self.world.tys.args_of(recv_ty).len() == 1
            && self.world.tys.arg(recv_ty, 0) == ret_ty
            && self.world.tys.kind(ret_ty) == K::Adt
            && Some(self.world.tys.a(ret_ty)) == opt_def
        {
            let adt = self.world.tys.a(ret_ty);
            let some_v = self
                .adt_variant_by_name(adt, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(adt, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let place = self.spill(values[0].0, recv_ty)?;
            if let Some(is_some) = self.variant_test(place, recv_ty, some_v)? {
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let inner_p = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                let inner_v = self.read(inner_p, ret_ty)?;
                if let Some(d) = dest {
                    self.store(d, inner_v, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(none_bb);
                let nval = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nval, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if rk == K::Bool
            && name == "then"
            && values.len() == 2
            && matches!(self.world.tys.kind(values[1].1), K::Closure | K::FnDef | K::FnPtr)
            && self.world.tys.kind(ret_ty) == K::Adt
            && Some(self.world.tys.a(ret_ty)) == opt_def
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let out_t = self.world.tys.arg(ret_ty, 0);
            let adt = self.world.tys.a(ret_ty);
            let some_v = self
                .adt_variant_by_name(adt, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(adt, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            let cond = self.scalar(values[0].0, Tys::BOOL)?;
            let dest = self.dest(ret_ty)?;
            let t_bb = self.b.create_block();
            let f_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(cond, t_bb, &[], f_bb, &[]);
            self.b.switch_to_block(t_bb);
            let val = self.call_callable_val(values[1].0, values[1].1, &[], out_t, expr)?;
            if !self.dead() {
                let sval = self.construct(ret_ty, some_v, &[val])?;
                if let Some(d) = dest {
                    self.store(d, sval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(f_bb);
            let nval = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if rk != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(recv_ty);
        if Some(adt) == opt_def && self.world.tys.args_of(recv_ty).len() == 1 {
            let t_ty = self.world.tys.arg(recv_ty, 0);
            let some_v = self
                .adt_variant_by_name(adt, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let none_v = self
                .adt_variant_by_name(adt, "None")
                .ok_or(Error::Unsupported("Option::None", expr))?;
            match name {
                "is_some_and"
                    if values.len() == 2
                        && ret_ty == Tys::BOOL
                        && matches!(self.world.tys.kind(values[1].1), K::Closure | K::FnDef | K::FnPtr) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let res_var = self.b.declare_var(Type::I8);
                    let f_val = self.b.iconst(Type::I8, 0);
                    self.b.def_var(res_var, f_val);
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let inner_v = self.read(fp, t_ty)?;
                    let cb_v = self.call_callable_val(values[1].0, values[1].1, &[(inner_v, t_ty)], Tys::BOOL, expr)?;
                    if !self.dead() {
                        let b = self.scalar(cb_v, Tys::BOOL)?;
                        self.b.def_var(res_var, b);
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(none_bb);
                    if self.needs_drop(values[1].1)? {
                        let cp = self.spill(values[1].0, values[1].1)?;
                        let ca = self.place_addr(cp, values[1].1, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(ca, values[1].1, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(join);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
                "unwrap" | "expect"
                    if self.ctx.allow_extern_import
                        && ((name == "unwrap" && values.len() == 1) || (name == "expect" && values.len() == 2)) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(none_bb);
                    self.b.set_cold(none_bb);
                    self.emit_panic_msg(
                        if name == "expect" { Some(values[1]) } else { None },
                        "called `Option::unwrap()` on a `None` value",
                        expr,
                    )?;
                    self.b.switch_to_block(some_bb);
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    return self.read(fp, t_ty).map(Some);
                }
                "unwrap_or" if values.len() == 2 && ret_ty == t_ty => {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let def_place = self.spill(values[1].0, ret_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    if self.needs_drop(ret_ty)? {
                        let daddr = self.place_addr(def_place, ret_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(daddr, ret_ty, pad)?;
                    }
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let v = self.read(fp, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let dv = self.read(def_place, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, dv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "unwrap_or_default" if values.len() == 1 && ret_ty == t_ty => {
                    if let Some(default_trait) = self.world.path_def("core::default::Default")
                        && let Some(default_def) = self.world.trait_method(default_trait, "default")
                    {
                        let place = self.spill(values[0].0, recv_ty)?;
                        let dest = self.dest(ret_ty)?;
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                            self.b.brif(cond, some_bb, &[], none_bb, &[]);
                        } else {
                            self.b.jump(some_bb, &[]);
                        }
                        self.b.switch_to_block(some_bb);
                        let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                        let v = self.read(fp, ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, v, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(none_bb);
                        let dv = self.lower_default_value(ret_ty, default_def, expr)?;
                        if !self.dead() {
                            if let Some(d) = dest {
                                self.store(d, dv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
                "ok_or" if values.len() == 2 && self.world.tys.kind(ret_ty) == K::Adt && Some(self.world.tys.a(ret_ty)) == res_def => {
                    let rd = self.world.tys.a(ret_ty);
                    let ok_v = self.adt_variant_by_name(rd, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                    let err_v = self.adt_variant_by_name(rd, "Err").ok_or(Error::Unsupported("Result::Err", expr))?;
                    let err_ty = values[1].1;
                    let place = self.spill(values[0].0, recv_ty)?;
                    let err_place = self.spill(values[1].0, err_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    if self.needs_drop(err_ty)? {
                        let eaddr = self.place_addr(err_place, err_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, err_ty, pad)?;
                    }
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let v = self.read(fp, t_ty)?;
                    let oval = self.construct(ret_ty, ok_v, &[v])?;
                    if let Some(d) = dest {
                        self.store(d, oval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let ev = self.read(err_place, err_ty)?;
                    let eval = self.construct(ret_ty, err_v, &[ev])?;
                    if let Some(d) = dest {
                        self.store(d, eval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "copied" | "cloned"
                    if values.len() == 1
                        && self.world.tys.kind(t_ty).is_ref()
                        && self.world.tys.kind(ret_ty) == K::Adt
                        && Some(self.world.tys.a(ret_ty)) == opt_def =>
                {
                    let inner_val_ty = self.world.tys.inner(t_ty);
                    let clone_def = if name == "cloned" && !self.is_bitwise_copy(inner_val_ty) {
                        self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
                    } else {
                        None
                    };
                    if name == "copied" || self.is_bitwise_copy(inner_val_ty) || clone_def.is_some() {
                        let place = self.spill(values[0].0, recv_ty)?;
                        let dest = self.dest(ret_ty)?;
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                            self.b.brif(cond, some_bb, &[], none_bb, &[]);
                        } else {
                            self.b.jump(some_bb, &[]);
                        }
                        self.b.switch_to_block(some_bb);
                        let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                        let rv = self.read(fp, t_ty)?;
                        let rptr = self.scalar(rv, t_ty)?;
                        let out_inner = if let Some(cd) = clone_def {
                            self.lower_clone_value(rptr, inner_val_ty, cd, expr)?
                        } else {
                            self.read(Place::Mem(rptr, None), inner_val_ty)?
                        };
                        if !self.dead() {
                            let sval = self.construct(ret_ty, some_v, &[out_inner])?;
                            if let Some(d) = dest {
                                self.store(d, sval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                        self.b.switch_to_block(none_bb);
                        let nval = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
                "or" if values.len() == 2 && ret_ty == recv_ty => {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let alt_place = self.spill(values[1].0, ret_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    if self.needs_drop(ret_ty)? {
                        let aaddr = self.place_addr(alt_place, ret_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(aaddr, ret_ty, pad)?;
                    }
                    let v = self.read(place, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(none_bb);
                    let av = self.read(alt_place, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, av, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "map" | "and_then" | "unwrap_or_else" | "ok_or_else"
                    if values.len() == 2 && matches!(self.world.tys.kind(values[1].1), K::Closure | K::FnDef | K::FnPtr) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let v = self.read(fp, t_ty)?;
                    match name {
                        "map" => {
                            let out_t = self.world.tys.arg(ret_ty, 0);
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(v, t_ty)], out_t, expr)?;
                            if !self.dead() {
                                let out_def = self.world.tys.a(ret_ty);
                                let out_some = self
                                    .adt_variant_by_name(out_def, "Some")
                                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                                let sval = self.construct(ret_ty, out_some, &[mapped])?;
                                if let Some(d) = dest {
                                    self.store(d, sval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        "and_then" => {
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(v, t_ty)], ret_ty, expr)?;
                            if !self.dead() {
                                if let Some(d) = dest {
                                    self.store(d, mapped, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        "unwrap_or_else" => {
                            if let Some(d) = dest {
                                self.store(d, v, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                        _ => {
                            let rd = self.world.tys.a(ret_ty);
                            let ok_v = self.adt_variant_by_name(rd, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                            let oval = self.construct(ret_ty, ok_v, &[v])?;
                            if let Some(d) = dest {
                                self.store(d, oval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                    }
                    self.b.switch_to_block(none_bb);
                    match name {
                        "map" | "and_then" => {
                            let out_def = self.world.tys.a(ret_ty);
                            let out_none = self
                                .adt_variant_by_name(out_def, "None")
                                .ok_or(Error::Unsupported("Option::None", expr))?;
                            let nval = self.construct(ret_ty, out_none, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                        "unwrap_or_else" => {
                            let dv = self.call_callable_val(values[1].0, values[1].1, &[], ret_ty, expr)?;
                            if !self.dead() {
                                if let Some(d) = dest {
                                    self.store(d, dv, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        _ => {
                            let out_e = self.world.tys.arg(ret_ty, 1);
                            let ev = self.call_callable_val(values[1].0, values[1].1, &[], out_e, expr)?;
                            if !self.dead() {
                                let rd = self.world.tys.a(ret_ty);
                                let err_v = self.adt_variant_by_name(rd, "Err").ok_or(Error::Unsupported("Result::Err", expr))?;
                                let eval = self.construct(ret_ty, err_v, &[ev])?;
                                if let Some(d) = dest {
                                    self.store(d, eval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                    }
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "map_or"
                    if values.len() == 3
                        && values[1].1 == ret_ty
                        && matches!(self.world.tys.kind(values[2].1), K::Closure | K::FnDef | K::FnPtr) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let def_place = self.spill(values[1].0, ret_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    if self.needs_drop(ret_ty)? {
                        let daddr = self.place_addr(def_place, ret_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(daddr, ret_ty, pad)?;
                    }
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let v = self.read(fp, t_ty)?;
                    let mapped = self.call_callable_val(values[2].0, values[2].1, &[(v, t_ty)], ret_ty, expr)?;
                    if !self.dead() {
                        if let Some(d) = dest {
                            self.store(d, mapped, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(none_bb);
                    let dv = self.read(def_place, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, dv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "map_or_else"
                    if values.len() == 3
                        && matches!(self.world.tys.kind(values[1].1), K::Closure | K::FnDef | K::FnPtr)
                        && matches!(self.world.tys.kind(values[2].1), K::Closure | K::FnDef | K::FnPtr) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, some_v)? {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let fp = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                    let v = self.read(fp, t_ty)?;
                    let mapped = self.call_callable_val(values[2].0, values[2].1, &[(v, t_ty)], ret_ty, expr)?;
                    if !self.dead() {
                        if let Some(d) = dest {
                            self.store(d, mapped, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(none_bb);
                    let dv = self.call_callable_val(values[1].0, values[1].1, &[], ret_ty, expr)?;
                    if !self.dead() {
                        if let Some(d) = dest {
                            self.store(d, dv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                _ => {}
            }
        }

        if self.world.path_eq(adt, "std::ffi::os_str::OsString") && values.len() == 1 {
            if name == "into_vec"
                && let Some((in1_off, buf_ty)) = self.field_offset_by_name(recv_ty, "inner")?
                && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            {
                let place = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(place, recv_ty, expr)?;
                let vp = self.ptr_add(addr, in1_off + in2_off);
                let _ = vec_ty;
                return self.canonical_owned(vp, ret_ty).map(Some);
            }
            if name == "into_string"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
                && let Some((in1_off, buf_ty)) = self.field_offset_by_name(recv_ty, "inner")?
                && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
                && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(vec_ty)?
                && let Some(from_utf8) = self
                    .world
                    .path_def("core::str::from_utf8")
                    .or_else(|| self.world.path_def("core::str::converts::from_utf8"))
                && let Some(res_def) = self.world.prelude_def("Result", true)
                && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                && let Some(ue_def) = self
                    .world
                    .path_def("core::str::Utf8Error")
                    .or_else(|| self.world.path_def("core::str::error::Utf8Error"))
            {
                let place = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(place, recv_ty, expr)?;
                let vp = self.ptr_add(addr, in1_off + in2_off);
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), vp, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), vp, len_off as i32);
                let bytes_sl = self.world.tys.slice(Tys::U8);
                let bytes_ref = self.world.tys.reference(bytes_sl, false);
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ue_ty = self.world.tys.adt(ue_def, &[]);
                let check_res_ty = self.world.tys.adt(res_def, &[str_ref, ue_ty]);
                if let Some(rv) = self.call_std_non_generic_fn(from_utf8, &[(V::Pair(p, l), bytes_ref)], check_res_ty, expr)? {
                    let rp = self.spill(rv, check_res_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(c) = self.variant_test(rp, check_res_ty, ok_v)? {
                        self.b.brif(c, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    let str_ty = self.world.tys.arg(ret_ty, 0);
                    let sv = self.canonical_owned(vp, str_ty)?;
                    let ov = self.construct(ret_ty, ok_v, &[sv])?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    let os_v = self.canonical_owned(addr, recv_ty)?;
                    let ev = self.construct(ret_ty, err_v, &[os_v])?;
                    if let Some(d) = dest {
                        self.store(d, ev, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }
        if self.world.path_eq(adt, "alloc::borrow::Cow") && name == "into_owned" && values.len() == 1 {
            self.world.load_adt(adt);
            if let Some(bor_v) = self.adt_variant_by_name(adt, "Borrowed")
                && let Some(own_v) = self.adt_variant_by_name(adt, "Owned")
            {
                let (bor_lay, bor_ftys) = self.field_layout(recv_ty, bor_v)?;
                let (own_lay, own_ftys) = self.field_layout(recv_ty, own_v)?;
                if bor_ftys.len() == 1 && own_ftys.len() == 1 {
                    let b_ref_ty = bor_ftys[0];
                    if !self.world.tys.kind(b_ref_ty).is_ref() {
                        return Ok(None);
                    }
                    let b_inner = self.world.tys.inner(b_ref_ty);
                    let is_slice_like = matches!(self.world.tys.kind(b_inner), K::Str | K::Slice);
                    let mut clone_cm = None;
                    if is_slice_like {
                        let Some((_, _, _, elem_ty)) = self.vec_field_offsets(ret_ty)? else {
                            return Ok(None);
                        };
                        let elem_lay = self.lay(elem_ty)?;
                        if elem_lay.size > 0 && self.alloc_import("__rust_alloc").is_none() {
                            return Ok(None);
                        }
                        if !self.is_bitwise_copy(elem_ty)
                            && self
                                .world
                                .lang_def("clone")
                                .and_then(|t| self.world.trait_method(t, "clone"))
                                .is_none()
                        {
                            return Ok(None);
                        }
                    } else if let Some(ct) = self.world.lang_def("clone")
                        && let Some(cm) = self.world.trait_method(ct, "clone")
                    {
                        clone_cm = Some(cm);
                    } else {
                        return Ok(None);
                    }
                    let place = self.spill(values[0].0, recv_ty)?;
                    let paddr = self.place_addr(place, recv_ty, expr)?;
                    let dest = self.dest(ret_ty)?;
                    let own_bb = self.b.create_block();
                    let bor_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(is_own) = self.variant_test(place, recv_ty, own_v)? {
                        self.b.brif(is_own, own_bb, &[], bor_bb, &[]);
                    } else {
                        self.b.jump(own_bb, &[]);
                    }
                    self.b.switch_to_block(own_bb);
                    let oaddr = self.ptr_add(paddr, own_lay.offsets[0]);
                    let ov = self.read(Place::Mem(oaddr, None), ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(bor_bb);
                    let baddr = self.ptr_add(paddr, bor_lay.offsets[0]);
                    let bv = self.read(Place::Mem(baddr, None), b_ref_ty)?;
                    let owned_v = if is_slice_like {
                        let (sptr, slen) = self.pair(bv, b_ref_ty)?;
                        self.alloc_vec_from_slice(sptr, slen, ret_ty, expr)?
                            .ok_or(Error::Unsupported("Cow::into_owned slice alloc", expr))?
                    } else {
                        let sptr = self.scalar(bv, b_ref_ty)?;
                        self.lower_clone_value(sptr, b_inner, clone_cm.expect("clone"), expr)?
                    };
                    if !self.dead() {
                        if let Some(d) = dest {
                            self.store(d, owned_v, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if Some(adt) == res_def && self.world.tys.args_of(recv_ty).len() == 2 {
            let t_ty = self.world.tys.arg(recv_ty, 0);
            let e_ty = self.world.tys.arg(recv_ty, 1);
            let ok_v = self.adt_variant_by_name(adt, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
            let err_v = self
                .adt_variant_by_name(adt, "Err")
                .ok_or(Error::Unsupported("Result::Err", expr))?;
            match name {
                "unwrap" | "expect"
                    if self.ctx.allow_extern_import
                        && ((name == "unwrap" && values.len() == 1) || (name == "expect" && values.len() == 2)) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(err_bb);
                    self.b.set_cold(err_bb);
                    if self.needs_drop(e_ty)? {
                        let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                        let eaddr = self.place_addr(ep, e_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, e_ty, pad)?;
                    }
                    self.emit_panic_msg(
                        if name == "expect" { Some(values[1]) } else { None },
                        "called `Result::unwrap()` on an `Err` value",
                        expr,
                    )?;
                    self.b.switch_to_block(ok_bb);
                    let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                    return self.read(fp, t_ty).map(Some);
                }
                "unwrap_err" | "expect_err"
                    if self.ctx.allow_extern_import
                        && ((name == "unwrap_err" && values.len() == 1) || (name == "expect_err" && values.len() == 2)) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    self.b.set_cold(ok_bb);
                    if self.needs_drop(t_ty)? {
                        let op = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                        let oaddr = self.place_addr(op, t_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(oaddr, t_ty, pad)?;
                    }
                    self.emit_panic_msg(
                        if name == "expect_err" { Some(values[1]) } else { None },
                        "called `Result::unwrap_err()` on an `Ok` value",
                        expr,
                    )?;
                    self.b.switch_to_block(err_bb);
                    let fp = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                    return self.read(fp, e_ty).map(Some);
                }
                "ok" | "err" if values.len() == 1 && self.world.tys.kind(ret_ty) == K::Adt && Some(self.world.tys.a(ret_ty)) == opt_def => {
                    let od = self.world.tys.a(ret_ty);
                    let some_v = self
                        .adt_variant_by_name(od, "Some")
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    let none_v = self
                        .adt_variant_by_name(od, "None")
                        .ok_or(Error::Unsupported("Option::None", expr))?;
                    let want_ok = name == "ok";
                    let place = self.spill(values[0].0, recv_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    if want_ok {
                        let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                        let v = self.read(fp, t_ty)?;
                        let sval = self.construct(ret_ty, some_v, &[v])?;
                        if let Some(d) = dest {
                            self.store(d, sval, ret_ty)?;
                        }
                    } else {
                        if self.needs_drop(t_ty)? {
                            let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                            let faddr = self.place_addr(fp, t_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(faddr, t_ty, pad)?;
                        }
                        let nval = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nval, ret_ty)?;
                        }
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    if want_ok {
                        if self.needs_drop(e_ty)? {
                            let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                            let eaddr = self.place_addr(ep, e_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, e_ty, pad)?;
                        }
                        let nval = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nval, ret_ty)?;
                        }
                    } else {
                        let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                        let v = self.read(ep, e_ty)?;
                        let sval = self.construct(ret_ty, some_v, &[v])?;
                        if let Some(d) = dest {
                            self.store(d, sval, ret_ty)?;
                        }
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "unwrap_or_default" if values.len() == 1 && ret_ty == t_ty => {
                    if let Some(default_trait) = self.world.path_def("core::default::Default")
                        && let Some(default_def) = self.world.trait_method(default_trait, "default")
                    {
                        let place = self.spill(values[0].0, recv_ty)?;
                        let dest = self.dest(ret_ty)?;
                        let ok_bb = self.b.create_block();
                        let err_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                            self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                        } else {
                            self.b.jump(ok_bb, &[]);
                        }
                        self.b.switch_to_block(ok_bb);
                        let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                        let v = self.read(fp, ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, v, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(err_bb);
                        if self.needs_drop(e_ty)? {
                            let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                            let eaddr = self.place_addr(ep, e_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, e_ty, pad)?;
                        }
                        if !self.dead() {
                            let dv = self.lower_default_value(ret_ty, default_def, expr)?;
                            if !self.dead() {
                                if let Some(d) = dest {
                                    self.store(d, dv, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
                "unwrap_or" if values.len() == 2 && ret_ty == t_ty => {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let def_place = self.spill(values[1].0, ret_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    if self.needs_drop(ret_ty)? {
                        let daddr = self.place_addr(def_place, ret_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(daddr, ret_ty, pad)?;
                    }
                    let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                    let v = self.read(fp, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    if self.needs_drop(e_ty)? {
                        let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                        let eaddr = self.place_addr(ep, e_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, e_ty, pad)?;
                    }
                    let dv = self.read(def_place, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, dv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "map" | "map_err" | "and_then" | "or_else" | "unwrap_or_else"
                    if values.len() == 2 && matches!(self.world.tys.kind(values[1].1), K::Closure | K::FnDef | K::FnPtr) =>
                {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(cond) = self.variant_test(place, recv_ty, ok_v)? {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    let fp = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                    let ok_val = self.read(fp, t_ty)?;
                    match name {
                        "map" => {
                            let out_t = self.world.tys.arg(ret_ty, 0);
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(ok_val, t_ty)], out_t, expr)?;
                            if !self.dead() {
                                let rd = self.world.tys.a(ret_ty);
                                let out_ok = self.adt_variant_by_name(rd, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                                let oval = self.construct(ret_ty, out_ok, &[mapped])?;
                                if let Some(d) = dest {
                                    self.store(d, oval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        "and_then" => {
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(ok_val, t_ty)], ret_ty, expr)?;
                            if !self.dead() {
                                if let Some(d) = dest {
                                    self.store(d, mapped, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        "unwrap_or_else" => {
                            if let Some(d) = dest {
                                self.store(d, ok_val, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                        _ => {
                            let rd = self.world.tys.a(ret_ty);
                            let out_ok = self.adt_variant_by_name(rd, "Ok").ok_or(Error::Unsupported("Result::Ok", expr))?;
                            let oval = self.construct(ret_ty, out_ok, &[ok_val])?;
                            if let Some(d) = dest {
                                self.store(d, oval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                    }
                    self.b.switch_to_block(err_bb);
                    let ep = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                    let err_val = self.read(ep, e_ty)?;
                    match name {
                        "map_err" => {
                            let out_e = self.world.tys.arg(ret_ty, 1);
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(err_val, e_ty)], out_e, expr)?;
                            if !self.dead() {
                                let rd = self.world.tys.a(ret_ty);
                                let out_err = self.adt_variant_by_name(rd, "Err").ok_or(Error::Unsupported("Result::Err", expr))?;
                                let eval = self.construct(ret_ty, out_err, &[mapped])?;
                                if let Some(d) = dest {
                                    self.store(d, eval, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        "or_else" | "unwrap_or_else" => {
                            let mapped = self.call_callable_val(values[1].0, values[1].1, &[(err_val, e_ty)], ret_ty, expr)?;
                            if !self.dead() {
                                if let Some(d) = dest {
                                    self.store(d, mapped, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        _ => {
                            let rd = self.world.tys.a(ret_ty);
                            let out_err = self.adt_variant_by_name(rd, "Err").ok_or(Error::Unsupported("Result::Err", expr))?;
                            let eval = self.construct(ret_ty, out_err, &[err_val])?;
                            if let Some(d) = dest {
                                self.store(d, eval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                    }
                    self.b.switch_to_block(join);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                _ => {}
            }
        }
        Ok(None)
    }

    pub(super) fn emit_panic_msg(&mut self, msg: Option<(V, Ty)>, fallback: &str, expr: u32) -> R<()> {
        if let Some(panic_def) = self.world.path_def("core::panicking::panic")
            && let Ok(abi) = self.abi_for(panic_def, Tys::UNIT, expr)
        {
            let msg_pair = if let Some((mv, _)) = msg {
                mv
            } else {
                let data_id = self.data(fallback.as_bytes().to_vec());
                let ptr = self.b.data_addr(data_id, 0);
                let len = self.b.iconst(Type::I64, fallback.len() as u128);
                V::Pair(ptr, len)
            };
            let str_ref = self.world.tys.reference(Tys::STR, false);
            let mut args = vec![(msg_pair, str_ref)];
            if abi.args.len() == 2 {
                let loc = self.location(expr)?;
                args.push((V::Scalar(loc), self.world.tys.ptr(Tys::UNIT, false)));
            }
            let _ = self.call_args(&abi, &args, Tys::NEVER)?;
            if !self.dead() {
                self.b.unreachable();
            }
            return Ok(());
        }
        if !self.world.exported && !self.has_sysroot_nrx() {
            let write_fn = self.ctx.get_or_declare_func(
                self.module,
                "__nanorust_write_stdout",
                Signature::new(&[Type::Ptr, Type::I64], &[Type::I64]),
                Linkage::Import,
                Visibility::Default,
            );
            let (mptr, mlen) = if let Some((mv, mty)) = msg {
                self.pair(mv, mty)?
            } else {
                let mut bytes = fallback.as_bytes().to_vec();
                bytes.push(b'\n');
                let len = bytes.len();
                let data_id = self.data(bytes);
                (self.b.data_addr(data_id, 0), self.b.iconst(Type::I64, len as u128))
            };
            let _ = self.b.call(write_fn, &[mptr, mlen], &[Type::I64]);
            let abort_fn = self.ctx.get_or_declare_func(
                self.module,
                "__nanorust_panic_abort",
                Signature::new(&[], &[]),
                Linkage::Import,
                Visibility::Default,
            );
            self.b.call(abort_fn, &[], &[]);
            self.b.unreachable();
            return Ok(());
        }
        let loc = self.location(expr)?;
        self.panic_call("panic", &[loc])
    }

    fn try_lower_str_parse_int_radix(&mut self, s_val: V, s_ty: Ty, radix_val: V, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let ret_ty = self.world.normalize_deep(ret_ty);
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.args_of(ret_ty).len() != 2
        {
            return Ok(None);
        }
        let ok_ty = self.world.normalize_deep(self.world.tys.arg(ret_ty, 0));
        let err_ty = self.world.normalize_deep(self.world.tys.arg(ret_ty, 1));
        let ik = self.world.tys.kind(ok_ty);
        if !ik.is_int() {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) else {
            return Ok(None);
        };
        if self.world.tys.kind(err_ty) != K::Adt || self.world.name(self.world.tys.a(err_ty)) != "ParseIntError" {
            return Ok(None);
        }
        let Some((kind_off, kind_ty)) = self.adt_field_by_name(err_ty, "kind")? else {
            return Ok(None);
        };
        if self.world.tys.kind(kind_ty) != K::Adt {
            return Ok(None);
        }
        let kind_def = self.world.tys.a(kind_ty);
        let (Some(empty_v), Some(invalid_v), Some(pos_ovf_v), Some(neg_ovf_v)) = (
            self.adt_variant_by_name(kind_def, "Empty"),
            self.adt_variant_by_name(kind_def, "InvalidDigit"),
            self.adt_variant_by_name(kind_def, "PosOverflow"),
            self.adt_variant_by_name(kind_def, "NegOverflow"),
        ) else {
            return Ok(None);
        };
        let is_signed = ik.is_signed();
        let bits: u32 = match ik {
            K::I8 | K::U8 => 8,
            K::I16 | K::U16 => 16,
            K::I32 | K::U32 => 32,
            K::I64 | K::U64 | K::Isize | K::Usize => 64,
            K::I128 | K::U128 => 128,
            _ => return Ok(None),
        };
        let wt = if bits == 128 { Type::I128 } else { Type::I64 };
        let (sptr, slen) = self.pair(s_val, s_ty)?;
        let radix32 = self.scalar(radix_val, Tys::U32)?;
        let radix_w = self.b.cast(CastOp::Zext, wt, radix32);
        let dest = self.dest(ret_ty)?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero_w = self.b.iconst(wt, 0);
        let max_pos: u128 = if is_signed {
            (1u128 << (bits - 1)) - 1
        } else if bits == 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        };
        let max_neg: u128 = if is_signed { 1u128 << (bits - 1) } else { 0 };
        let idx_var = self.b.declare_var(Type::I64);
        let neg_var = self.b.declare_var(Type::I8);
        let acc_var = self.b.declare_var(wt);
        self.b.def_var(idx_var, zero64);
        let z8 = self.b.iconst(Type::I8, 0);
        self.b.def_var(neg_var, z8);
        self.b.def_var(acc_var, zero_w);
        let err_empty = self.b.create_block();
        let err_invalid = self.b.create_block();
        let err_pos = self.b.create_block();
        let err_neg = self.b.create_block();
        let sign_bb = self.b.create_block();
        let check_empty_after_sign = self.b.create_block();
        let loop_hdr = self.b.create_block();
        let loop_body = self.b.create_block();
        let ok_bb = self.b.create_block();
        let join = self.b.create_block();
        let is_emp = self.b.icmp(IntCC::Eq, slen, zero64);
        self.b.brif(is_emp, err_empty, &[], sign_bb, &[]);
        self.b.switch_to_block(sign_bb);
        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), sptr, 0);
        let c_plus = self.b.iconst(Type::I8, b'+' as u128);
        let c_minus = self.b.iconst(Type::I8, b'-' as u128);
        let is_plus = self.b.icmp(IntCC::Eq, b0, c_plus);
        let is_minus = self.b.icmp(IntCC::Eq, b0, c_minus);
        let minus_bb = self.b.create_block();
        let plus_bb = self.b.create_block();
        self.b.brif(is_plus, plus_bb, &[], minus_bb, &[]);
        self.b.switch_to_block(plus_bb);
        self.b.def_var(idx_var, one64);
        self.b.jump(check_empty_after_sign, &[]);
        self.b.switch_to_block(minus_bb);
        if is_signed {
            let take_minus = self.b.create_block();
            self.b.brif(is_minus, take_minus, &[], check_empty_after_sign, &[]);
            self.b.switch_to_block(take_minus);
            let o8 = self.b.iconst(Type::I8, 1);
            self.b.def_var(neg_var, o8);
            self.b.def_var(idx_var, one64);
            self.b.jump(check_empty_after_sign, &[]);
        } else {
            self.b.brif(is_minus, err_invalid, &[], check_empty_after_sign, &[]);
        }
        self.b.switch_to_block(check_empty_after_sign);
        let cur_i = self.b.use_var(idx_var);
        let past_end = self.b.icmp(IntCC::Uge, cur_i, slen);
        self.b.brif(past_end, err_invalid, &[], loop_hdr, &[]);
        self.b.switch_to_block(loop_hdr);
        let i = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, i, slen);
        self.b.brif(more, loop_body, &[], ok_bb, &[]);
        self.b.switch_to_block(loop_body);
        let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
        let cp = self.b.binary(BinaryOp::Iadd, sptr, ip);
        let ch = self.b.load(Type::I8, MemFlags::aligned(1), cp, 0);
        let c32 = self.b.cast(CastOp::Zext, Type::I32, ch);
        let d0 = self.b.iconst(Type::I32, b'0' as u128);
        let d9 = self.b.iconst(Type::I32, b'9' as u128);
        let la = self.b.iconst(Type::I32, b'a' as u128);
        let lz = self.b.iconst(Type::I32, b'z' as u128);
        let ua = self.b.iconst(Type::I32, b'A' as u128);
        let uz = self.b.iconst(Type::I32, b'Z' as u128);
        let ten32 = self.b.iconst(Type::I32, 10);
        let bad32 = self.b.iconst(Type::I32, 99);
        let gd = self.b.icmp(IntCC::Uge, c32, d0);
        let ld = self.b.icmp(IntCC::Ule, c32, d9);
        let is_d = self.b.binary(BinaryOp::Band, gd, ld);
        let gl = self.b.icmp(IntCC::Uge, c32, la);
        let ll = self.b.icmp(IntCC::Ule, c32, lz);
        let is_l = self.b.binary(BinaryOp::Band, gl, ll);
        let gu = self.b.icmp(IntCC::Uge, c32, ua);
        let lu = self.b.icmp(IntCC::Ule, c32, uz);
        let is_u = self.b.binary(BinaryOp::Band, gu, lu);
        let vd = self.b.binary(BinaryOp::Isub, c32, d0);
        let dl = self.b.binary(BinaryOp::Isub, c32, la);
        let vl = self.b.binary(BinaryOp::Iadd, dl, ten32);
        let du = self.b.binary(BinaryOp::Isub, c32, ua);
        let vu = self.b.binary(BinaryOp::Iadd, du, ten32);
        let dig32 = self.b.select(is_u, vu, bad32);
        let dig32 = self.b.select(is_l, vl, dig32);
        let dig32 = self.b.select(is_d, vd, dig32);
        let valid_dig = self.b.icmp(IntCC::Ult, dig32, radix32);
        let step_bb = self.b.create_block();
        self.b.brif(valid_dig, step_bb, &[], err_invalid, &[]);
        self.b.switch_to_block(step_bb);
        let dig_w = self.b.cast(CastOp::Zext, wt, dig32);
        let acc = self.b.use_var(acc_var);
        let is_neg = self.b.use_var(neg_var);
        let limit = if is_signed {
            let mn = self.b.iconst(wt, max_neg);
            let mp = self.b.iconst(wt, max_pos);
            self.b.select(is_neg, mn, mp)
        } else {
            self.b.iconst(wt, max_pos)
        };
        let max_before_mul = self.b.binary(BinaryOp::Udiv, limit, radix_w);
        let mul_ovf = self.b.icmp(IntCC::Ugt, acc, max_before_mul);
        let ovf_bb = self.b.create_block();
        let add_chk_bb = self.b.create_block();
        self.b.brif(mul_ovf, ovf_bb, &[], add_chk_bb, &[]);
        self.b.switch_to_block(add_chk_bb);
        let prod = self.b.binary(BinaryOp::Imul, acc, radix_w);
        let rem_lim = self.b.binary(BinaryOp::Isub, limit, prod);
        let add_ovf = self.b.icmp(IntCC::Ugt, dig_w, rem_lim);
        let next_bb = self.b.create_block();
        self.b.brif(add_ovf, ovf_bb, &[], next_bb, &[]);
        self.b.switch_to_block(next_bb);
        let new_acc = self.b.binary(BinaryOp::Iadd, prod, dig_w);
        self.b.def_var(acc_var, new_acc);
        let next_i = self.b.binary(BinaryOp::Iadd, i, one64);
        self.b.def_var(idx_var, next_i);
        self.b.jump(loop_hdr, &[]);
        self.b.switch_to_block(ovf_bb);
        if is_signed {
            self.b.brif(is_neg, err_neg, &[], err_pos, &[]);
        } else {
            self.b.jump(err_pos, &[]);
        }
        self.b.switch_to_block(ok_bb);
        let final_acc = self.b.use_var(acc_var);
        let signed_acc = if is_signed {
            let neg_acc = self.b.binary(BinaryOp::Isub, zero_w, final_acc);
            let fn_neg = self.b.use_var(neg_var);
            self.b.select(fn_neg, neg_acc, final_acc)
        } else {
            final_acc
        };
        let out_ir = match bits {
            8 => self.b.cast(CastOp::Trunc, Type::I8, signed_acc),
            16 => self.b.cast(CastOp::Trunc, Type::I16, signed_acc),
            32 => self.b.cast(CastOp::Trunc, Type::I32, signed_acc),
            _ => signed_acc,
        };
        let ok_res = self.construct(ret_ty, ok_v, &[V::Scalar(out_ir)])?;
        if let Some(d) = dest {
            self.store(d, ok_res, ret_ty)?;
        }
        self.b.jump(join, &[]);
        let err_lay = self.lay(err_ty)?;
        for (bb, kv) in [
            (err_empty, empty_v),
            (err_invalid, invalid_v),
            (err_pos, pos_ovf_v),
            (err_neg, neg_ovf_v),
        ] {
            self.b.switch_to_block(bb);
            let k_val = self.construct(kind_ty, kv, &[])?;
            let e_slot = self.slot(err_lay.size.max(1), err_lay.align.max(1))?;
            let kp = self.ptr_add(e_slot, kind_off);
            self.store(Place::Mem(kp, None), k_val, kind_ty)?;
            let e_val = self.read(Place::Mem(e_slot, None), err_ty)?;
            let er = self.construct(ret_ty, err_v, &[e_val])?;
            if let Some(d) = dest {
                self.store(d, er, ret_ty)?;
            }
            self.b.jump(join, &[]);
        }
        self.b.switch_to_block(join);
        let _ = expr;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn try_lower_str_parse_int(&mut self, s_val: V, s_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let ret_ty = self.world.normalize_deep(ret_ty);
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.args_of(ret_ty).len() != 2
        {
            return Ok(None);
        }
        let ok_ty = self.world.normalize_deep(self.world.tys.arg(ret_ty, 0));
        let err_ty = self.world.normalize_deep(self.world.tys.arg(ret_ty, 1));
        let ik = self.world.tys.kind(ok_ty);
        if !ik.is_int() {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if self.world.tys.kind(err_ty) != K::Adt || self.world.name(self.world.tys.a(err_ty)) != "ParseIntError" {
            return Ok(None);
        }
        let Some((kind_off, kind_ty)) = self.adt_field_by_name(err_ty, "kind")? else {
            return Ok(None);
        };
        if self.world.tys.kind(kind_ty) != K::Adt {
            return Ok(None);
        }
        let kind_def = self.world.tys.a(kind_ty);
        let Some(empty_v) = self.adt_variant_by_name(kind_def, "Empty") else {
            return Ok(None);
        };
        let Some(invalid_v) = self.adt_variant_by_name(kind_def, "InvalidDigit") else {
            return Ok(None);
        };
        let Some(pos_ovf_v) = self.adt_variant_by_name(kind_def, "PosOverflow") else {
            return Ok(None);
        };
        let Some(neg_ovf_v) = self.adt_variant_by_name(kind_def, "NegOverflow") else {
            return Ok(None);
        };
        let is_signed = ik.is_signed();
        let bits: u32 = match ik {
            K::I8 | K::U8 => 8,
            K::I16 | K::U16 => 16,
            K::I32 | K::U32 => 32,
            K::I64 | K::U64 | K::Isize | K::Usize => 64,
            K::I128 | K::U128 => 128,
            _ => return Ok(None),
        };
        let wt = if bits == 128 { Type::I128 } else { Type::I64 };
        let (sptr, slen) = self.pair(s_val, s_ty)?;
        let dest = self.dest(ret_ty)?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let is_empty = self.b.icmp(IntCC::Eq, slen, zero64);

        let check_sign_bb = self.b.create_block();
        let after_sign_bb = self.b.create_block();
        let loop_hdr = self.b.create_block();
        let loop_body = self.b.create_block();
        let digit_ok_bb = self.b.create_block();
        let mul_ok_bb = self.b.create_block();
        let finish_bb = self.b.create_block();
        let err_empty_bb = self.b.create_block();
        let err_invalid_bb = self.b.create_block();
        let err_ovf_bb = self.b.create_block();
        let join = self.b.create_block();

        let idx_var = self.b.declare_var(Type::I64);
        let neg_var = self.b.declare_var(Type::I8);
        let acc_var = self.b.declare_var(wt);
        let zero8_init = self.b.iconst(Type::I8, 0);
        let zero_w_init = self.b.iconst(wt, 0);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(neg_var, zero8_init);
        self.b.def_var(acc_var, zero_w_init);
        self.b.brif(is_empty, err_empty_bb, &[], check_sign_bb, &[]);

        self.b.switch_to_block(check_sign_bb);
        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), sptr, 0);
        let plus = self.b.iconst(Type::I8, b'+' as u128);
        let minus = self.b.iconst(Type::I8, b'-' as u128);
        let is_plus = self.b.icmp(IntCC::Eq, b0, plus);
        let is_minus = if is_signed {
            self.b.icmp(IntCC::Eq, b0, minus)
        } else {
            self.b.iconst(Type::I8, 0)
        };
        let has_sign = self.b.binary(BinaryOp::Bor, is_plus, is_minus);
        let start_idx = self.b.select(has_sign, one64, zero64);
        self.b.def_var(idx_var, start_idx);
        self.b.def_var(neg_var, is_minus);
        let no_digits = self.b.icmp(IntCC::Eq, start_idx, slen);
        self.b.brif(no_digits, err_invalid_bb, &[], after_sign_bb, &[]);

        self.b.switch_to_block(after_sign_bb);
        self.b.jump(loop_hdr, &[]);

        self.b.switch_to_block(loop_hdr);
        let idx = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, idx, slen);
        self.b.brif(more, loop_body, &[], finish_bb, &[]);

        self.b.switch_to_block(loop_body);
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let bp = self.b.binary(BinaryOp::Iadd, sptr, idx_p);
        let ch = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
        let c0 = self.b.iconst(Type::I8, b'0' as u128);
        let d8 = self.b.binary(BinaryOp::Isub, ch, c0);
        let ten8 = self.b.iconst(Type::I8, 10);
        let valid_d = self.b.icmp(IntCC::Ult, d8, ten8);
        self.b.brif(valid_d, digit_ok_bb, &[], err_invalid_bb, &[]);

        self.b.switch_to_block(digit_ok_bb);
        let acc = self.b.use_var(acc_var);
        let neg = self.b.use_var(neg_var);
        let d_w = self.b.cast(CastOp::Zext, wt, d8);
        let ten_w = self.b.iconst(wt, 10);
        let max_mag_pos: u128 = if is_signed {
            (1u128 << (bits - 1)) - 1
        } else if bits == 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        };
        let max_mag_neg: u128 = if is_signed { 1u128 << (bits - 1) } else { 0 };
        let limit_pos = self.b.iconst(wt, max_mag_pos);
        let limit_neg = self.b.iconst(wt, max_mag_neg);
        let limit = self.b.select(neg, limit_neg, limit_pos);
        let mul_lim_pos = self.b.iconst(wt, max_mag_pos / 10);
        let mul_lim_neg = self.b.iconst(wt, max_mag_neg / 10);
        let mul_lim = self.b.select(neg, mul_lim_neg, mul_lim_pos);
        let mul_ok = self.b.icmp(IntCC::Ule, acc, mul_lim);
        self.b.brif(mul_ok, mul_ok_bb, &[], err_ovf_bb, &[]);

        self.b.switch_to_block(mul_ok_bb);
        let scaled = self.b.binary(BinaryOp::Imul, acc, ten_w);
        let room = self.b.binary(BinaryOp::Isub, limit, scaled);
        let add_ok = self.b.icmp(IntCC::Ule, d_w, room);
        let next_acc = self.b.binary(BinaryOp::Iadd, scaled, d_w);
        self.b.def_var(acc_var, next_acc);
        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one64);
        self.b.def_var(idx_var, next_idx);
        self.b.brif(add_ok, loop_hdr, &[], err_ovf_bb, &[]);

        self.b.switch_to_block(finish_bb);
        let final_mag = self.b.use_var(acc_var);
        let neg_f = self.b.use_var(neg_var);
        let zero_w = self.b.iconst(wt, 0);
        let negated = self.b.binary(BinaryOp::Isub, zero_w, final_mag);
        let raw_w = if is_signed {
            self.b.select(neg_f, negated, final_mag)
        } else {
            final_mag
        };
        let target_ir = match bits {
            8 => Type::I8,
            16 => Type::I16,
            32 => Type::I32,
            64 => Type::I64,
            128 => Type::I128,
            _ => unreachable!(),
        };
        let out_scalar = if target_ir == wt {
            raw_w
        } else {
            self.b.cast(CastOp::Trunc, target_ir, raw_w)
        };
        let ok_val = self.construct(ret_ty, ok_v, &[V::Scalar(out_scalar)])?;
        if let Some(d) = dest {
            self.store(d, ok_val, ret_ty)?;
        }
        self.b.jump(join, &[]);

        let err_lay = self.lay(err_ty)?;
        let emit_err = |this: &mut Self, bb: nanorust_ir::Block, kv: u32| -> R<()> {
            this.b.switch_to_block(bb);
            let k = this.construct(kind_ty, kv, &[])?;
            let eslot = this.slot(err_lay.size.max(1), err_lay.align)?;
            let kaddr = this.ptr_add(eslot, kind_off);
            this.store(Place::Mem(kaddr, None), k, kind_ty)?;
            let ev = this.canonical_owned(eslot, err_ty)?;
            let rv = this.construct(ret_ty, err_v, &[ev])?;
            if let Some(d) = dest {
                this.store(d, rv, ret_ty)?;
            }
            this.b.jump(join, &[]);
            Ok(())
        };
        emit_err(self, err_empty_bb, empty_v)?;
        emit_err(self, err_invalid_bb, invalid_v)?;

        self.b.switch_to_block(err_ovf_bb);
        let ovf_pos_bb = self.b.create_block();
        let ovf_neg_bb = self.b.create_block();
        let is_neg_ovf = self.b.use_var(neg_var);
        self.b.brif(is_neg_ovf, ovf_neg_bb, &[], ovf_pos_bb, &[]);
        emit_err(self, ovf_pos_bb, pos_ovf_v)?;
        emit_err(self, ovf_neg_bb, neg_ovf_v)?;

        self.b.switch_to_block(join);
        let _ = expr;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_str_index(
        &mut self,
        base_p: Place,
        base_ty: Ty,
        idx_val: V,
        idx_ty: Ty,
        output: Ty,
        expr: u32,
    ) -> R<Option<Place>> {
        if base_ty != Tys::STR || output != Tys::STR || self.world.tys.kind(idx_ty) != K::Adt {
            return Ok(None);
        }
        let Place::Mem(ptr, Some(len)) = base_p else {
            return Ok(None);
        };
        let idef = self.world.tys.a(idx_ty);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let (lo, hi, extra_ok) = if self.world.lang_def("RangeFull") == Some(idef) {
            (zero64, len, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("Range") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.field_offset_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.field_offset_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            (s, e, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeFrom") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.field_offset_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            (s, len, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeTo") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((e_off, _)) = self.field_offset_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            (zero64, e, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeInclusive") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.field_offset_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.field_offset_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let Some((ex_off, _)) = self.field_offset_by_name(idx_ty, "exhausted")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e_inc = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), a, ex_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            let max_u64 = self.b.iconst(Type::I64, u64::MAX as u128);
            let not_max = self.b.icmp(IntCC::Ne, e_inc, max_u64);
            let ok0 = self.b.binary(BinaryOp::Band, not_ex, not_max);
            let e = self.b.binary(BinaryOp::Iadd, e_inc, one64);
            (s, e, ok0)
        } else if self.world.lang_def("RangeToInclusive") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((e_off, _)) = self.field_offset_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let e_inc = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            let max_u64 = self.b.iconst(Type::I64, u64::MAX as u128);
            let not_max = self.b.icmp(IntCC::Ne, e_inc, max_u64);
            let e = self.b.binary(BinaryOp::Iadd, e_inc, one64);
            (zero64, e, not_max)
        } else {
            return Ok(None);
        };
        let le_ok = self.b.icmp(IntCC::Ule, lo, hi);
        let hi_ok = self.b.icmp(IntCC::Ule, hi, len);
        let b0 = self.b.binary(BinaryOp::Band, le_ok, hi_ok);
        let b1 = self.b.binary(BinaryOp::Band, b0, extra_ok);
        let check_lo_bb = self.b.create_block();
        let check_hi_bb = self.b.create_block();
        let ok_bb = self.b.create_block();
        let fail_bb = self.b.create_block();
        self.b.brif(b1, check_lo_bb, &[], fail_bb, &[]);
        self.b.switch_to_block(check_lo_bb);
        let lo_cb = self.emit_is_utf8_char_boundary(ptr, len, lo);
        self.b.brif(lo_cb, check_hi_bb, &[], fail_bb, &[]);
        self.b.switch_to_block(check_hi_bb);
        let hi_cb = self.emit_is_utf8_char_boundary(ptr, len, hi);
        self.b.brif(hi_cb, ok_bb, &[], fail_bb, &[]);
        self.b.switch_to_block(fail_bb);
        self.b.set_cold(fail_bb);
        self.emit_panic_msg(None, "byte index out of bounds or not a char boundary", expr)?;
        self.b.switch_to_block(ok_bb);
        let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo);
        let sub_ptr = self.b.binary(BinaryOp::Iadd, ptr, lo_p);
        let sub_len = self.b.binary(BinaryOp::Isub, hi, lo);
        Ok(Some(Place::Mem(sub_ptr, Some(sub_len))))
    }

    pub(super) fn try_lower_vec_index(
        &mut self,
        base_place: Place,
        base_ty: Ty,
        index: V,
        index_ty: Ty,
        output: Ty,
        expr: u32,
    ) -> R<Option<Place>> {
        if let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(base_ty)?
            && index_ty == Tys::USIZE
            && output == elem_ty
        {
            let addr = self.place_addr(base_place, base_ty, expr)?;
            let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
            let idx = self.scalar(index, Tys::USIZE)?;
            let ok = self.b.icmp(IntCC::Ult, idx, len);
            let good = self.b.create_block();
            let bad = self.b.create_block();
            self.b.brif(ok, good, &[], bad, &[]);
            self.b.switch_to_block(bad);
            self.b.set_cold(bad);
            let location = self.location(expr)?;
            self.panic_call("panic_bounds_check", &[idx, len, location])?;
            self.b.switch_to_block(good);
            let lay = self.lay(elem_ty)?;
            if lay.size == 0 {
                return Ok(Some(Place::Zst));
            }
            let one = self.b.iconst(Type::I64, 1);
            let mask = self.b.binary(BinaryOp::Isub, cap, one);
            let sum = self.b.binary(BinaryOp::Iadd, head, idx);
            let phys = self.b.binary(BinaryOp::Band, sum, mask);
            let size = self.b.iconst(Type::I64, lay.size as u128);
            let offset = self.b.binary(BinaryOp::Imul, phys, size);
            let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
            let elem_addr = self.b.binary(BinaryOp::Iadd, ptr, offset);
            return Ok(Some(Place::Mem(elem_addr, None)));
        }
        let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(base_ty)? else {
            return Ok(None);
        };
        let is_string = self.world.tys.kind(base_ty) == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(base_ty));
        let addr = self.place_addr(base_place, base_ty, expr)?;
        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        if index_ty == Tys::USIZE && !is_string && output == elem_ty {
            let idx = self.scalar(index, Tys::USIZE)?;
            let ok = self.b.icmp(IntCC::Ult, idx, len);
            let good = self.b.create_block();
            let bad = self.b.create_block();
            self.b.brif(ok, good, &[], bad, &[]);
            self.b.switch_to_block(bad);
            self.b.set_cold(bad);
            let location = self.location(expr)?;
            self.panic_call("panic_bounds_check", &[idx, len, location])?;
            self.b.switch_to_block(good);
            let lay = self.lay(elem_ty)?;
            if lay.size == 0 {
                return Ok(Some(Place::Zst));
            }
            let size = self.b.iconst(Type::I64, lay.size as u128);
            let offset = self.b.binary(BinaryOp::Imul, idx, size);
            let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
            let elem_addr = self.b.binary(BinaryOp::Iadd, ptr, offset);
            return Ok(Some(Place::Mem(elem_addr, None)));
        }
        if self.world.tys.kind(index_ty) == K::Adt {
            let idef = self.world.tys.a(index_ty);
            let is_range = self.world.lang_def("RangeFull") == Some(idef)
                || self.world.lang_def("Range") == Some(idef)
                || self.world.lang_def("RangeFrom") == Some(idef)
                || self.world.lang_def("RangeTo") == Some(idef)
                || self.world.lang_def("RangeToInclusive") == Some(idef)
                || self.world.lang_def("RangeInclusive") == Some(idef);
            if is_range && (output == self.world.tys.slice(elem_ty) || (is_string && output == Tys::STR)) {
                let slice_ty = self.world.tys.slice(elem_ty);
                let place = self.lower_slice_range_place(Place::Mem(ptr, Some(len)), slice_ty, elem_ty, len, (index, index_ty), expr)?;
                return Ok(Some(place));
            }
        }
        Ok(None)
    }

    pub(super) fn try_inline_eq(&mut self, lhs: (V, Ty), rhs: (V, Ty), negate: bool, expr: u32) -> R<Option<V>> {
        let mut lval = lhs.0;
        let mut lty = lhs.1;
        let mut rval = rhs.0;
        let mut rty = rhs.1;
        while self.world.tys.kind(lty).is_ref() && self.world.tys.kind(self.world.tys.inner(lty)).is_ref() {
            let p = self.scalar(lval, lty)?;
            lty = self.world.tys.inner(lty);
            lval = self.read(Place::Mem(p, None), lty)?;
        }
        while self.world.tys.kind(rty).is_ref() && self.world.tys.kind(self.world.tys.inner(rty)).is_ref() {
            let p = self.scalar(rval, rty)?;
            rty = self.world.tys.inner(rty);
            rval = self.read(Place::Mem(p, None), rty)?;
        }
        if !self.world.tys.kind(lty).is_ref() || !self.world.tys.kind(rty).is_ref() {
            return Ok(None);
        }
        let li = self.world.tys.inner(lty);
        let ri = self.world.tys.inner(rty);
        if let Some(v) = self.try_lower_btree_eq(lval, lty, rval, rty, negate, expr)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_hashmap_eq(lval, lty, rval, rty, negate, expr)? {
            return Ok(Some(v));
        }
        if li == ri {
            let ik = self.world.tys.kind(li);
            if ik == K::Adt
                && self.world.lang_def("owned_box") == Some(self.world.tys.a(li))
                && let Some(&box_inner) = self.world.tys.args_of(li).first()
            {
                let bk = self.world.tys.kind(box_inner);
                let lp = self.scalar(lval, lty)?;
                let rp = self.scalar(rval, rty)?;
                let ref_inner = self.world.tys.reference(box_inner, false);
                if bk == K::Str || bk == K::Slice {
                    let lp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, 0);
                    let ll0 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 8);
                    let rp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, 0);
                    let rl0 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 8);
                    if let Some(v) = self.try_inline_eq((V::Pair(lp0, ll0), ref_inner), (V::Pair(rp0, rl0), ref_inner), negate, expr)? {
                        return Ok(Some(v));
                    }
                } else if bk != K::Dyn {
                    let lp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, 0);
                    let rp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, 0);
                    if let Some(v) = self.try_inline_eq((V::Scalar(lp0), ref_inner), (V::Scalar(rp0), ref_inner), negate, expr)? {
                        return Ok(Some(v));
                    }
                    if let Some(peq) = self.world.lang_def("eq")
                        && let Some(eq_m) = self.world.trait_method(peq, "eq")
                        && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(eq_m, &[box_inner, box_inner])
                    {
                        let rargs = self.world.tys.tuple(&rlist);
                        if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                            let abi = self.abi_for(impl_fn, rargs, expr)?;
                            let eq_v = self.call_args(&abi, &[(V::Scalar(lp0), ref_inner), (V::Scalar(rp0), ref_inner)], Tys::BOOL)?;
                            if negate {
                                let b = self.scalar(eq_v, Tys::BOOL)?;
                                let one = self.b.iconst(Type::I8, 1);
                                return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bxor, b, one))));
                            }
                            return Ok(Some(eq_v));
                        }
                    }
                }
            }
            if ik == K::Adt && self.world.path_small(self.world.tys.a(li)) == "std::thread::id::ThreadId" {
                let lp = self.scalar(lval, lty)?;
                let rp = self.scalar(rval, rty)?;
                let ls = self.b.load(Type::I64, MemFlags::aligned(8), lp, 0);
                let rs = self.b.load(Type::I64, MemFlags::aligned(8), rp, 0);
                let cc = if negate { IntCC::Ne } else { IntCC::Eq };
                return Ok(Some(V::Scalar(self.b.icmp(cc, ls, rs))));
            }
            if ik == K::Adt && self.world.path_small(self.world.tys.a(li)) == "core::mem::Discriminant" {
                let dlay = self.lay(li)?;
                if dlay.size == 0 {
                    return Ok(Some(V::Scalar(self.b.iconst(Type::I8, u128::from(!negate)))));
                }
                if matches!(dlay.repr, Repr::Scalar(_)) {
                    let lp = self.scalar(lval, lty)?;
                    let rp = self.scalar(rval, rty)?;
                    let lv = self.read(Place::Mem(lp, None), li)?;
                    let rv = self.read(Place::Mem(rp, None), ri)?;
                    let ls = self.scalar(lv, li)?;
                    let rs = self.scalar(rv, ri)?;
                    let cc = if negate { IntCC::Ne } else { IntCC::Eq };
                    return Ok(Some(V::Scalar(self.b.icmp(cc, ls, rs))));
                }
            }
            if ik == K::Adt && self.world.prelude_def("Result", true) == Some(self.world.tys.a(li)) && self.world.tys.args_of(li).len() == 2
            {
                let res_def = self.world.tys.a(li);
                let ok_ty = self.world.tys.arg(li, 0);
                let err_ty = self.world.tys.arg(li, 1);
                if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) {
                    let lp = self.scalar(lval, lty)?;
                    let rp = self.scalar(rval, rty)?;
                    let lpl = Place::Mem(lp, None);
                    let rpl = Place::Mem(rp, None);
                    let l_is_ok = self.variant_test(lpl, li, ok_v)?;
                    let r_is_ok = self.variant_test(rpl, li, ok_v)?;
                    let res_var = self.b.declare_var(Type::I8);
                    let false_v = self.b.iconst(Type::I8, u128::from(negate));
                    self.b.def_var(res_var, false_v);
                    let ok_both = self.b.create_block();
                    let err_both = self.b.create_block();
                    let l_ok_bb = self.b.create_block();
                    let l_err_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    if let Some(lc) = l_is_ok {
                        self.b.brif(lc, l_ok_bb, &[], l_err_bb, &[]);
                    } else {
                        self.b.jump(l_ok_bb, &[]);
                    }
                    self.b.switch_to_block(l_ok_bb);
                    if let Some(rc) = r_is_ok {
                        self.b.brif(rc, ok_both, &[], done_bb, &[]);
                    } else {
                        self.b.jump(ok_both, &[]);
                    }
                    self.b.switch_to_block(l_err_bb);
                    if let Some(rc) = r_is_ok {
                        self.b.brif(rc, done_bb, &[], err_both, &[]);
                    } else {
                        self.b.jump(done_bb, &[]);
                    }

                    self.b.switch_to_block(ok_both);
                    let l_ok_p = self.project_field_any(lpl, li, ok_v, 0, expr)?;
                    let r_ok_p = self.project_field_any(rpl, li, ok_v, 0, expr)?;
                    let l_ok_a = self.place_addr(l_ok_p, ok_ty, expr)?;
                    let r_ok_a = self.place_addr(r_ok_p, ok_ty, expr)?;
                    let ok_ref = self.world.tys.reference(ok_ty, false);
                    let ok_eq = if self.lay(ok_ty)?.size == 0 {
                        self.b.iconst(Type::I8, u128::from(!negate))
                    } else if let Some(v) = self.try_inline_eq((V::Scalar(l_ok_a), ok_ref), (V::Scalar(r_ok_a), ok_ref), negate, expr)? {
                        self.scalar(v, Tys::BOOL)?
                    } else if let Some(peq_t) = self.world.lang_def("eq")
                        && let Some(eq_fn) = self.world.trait_method(peq_t, "eq")
                    {
                        let eargs = self.world.tys.tuple(&[ok_ty, ok_ty]);
                        let eabi = self.abi_for(eq_fn, eargs, expr)?;
                        let v = self.call_args(&eabi, &[(V::Scalar(l_ok_a), ok_ref), (V::Scalar(r_ok_a), ok_ref)], Tys::BOOL)?;
                        let b = self.scalar(v, Tys::BOOL)?;
                        if negate {
                            let one8 = self.b.iconst(Type::I8, 1);
                            self.b.binary(BinaryOp::Bxor, b, one8)
                        } else {
                            b
                        }
                    } else {
                        return Ok(None);
                    };
                    self.b.def_var(res_var, ok_eq);
                    self.b.jump(done_bb, &[]);

                    self.b.switch_to_block(err_both);
                    let l_er_p = self.project_field_any(lpl, li, err_v, 0, expr)?;
                    let r_er_p = self.project_field_any(rpl, li, err_v, 0, expr)?;
                    let l_er_a = self.place_addr(l_er_p, err_ty, expr)?;
                    let r_er_a = self.place_addr(r_er_p, err_ty, expr)?;
                    let er_ref = self.world.tys.reference(err_ty, false);
                    let er_eq = if self.lay(err_ty)?.size == 0 {
                        self.b.iconst(Type::I8, u128::from(!negate))
                    } else if let Some(v) = self.try_inline_eq((V::Scalar(l_er_a), er_ref), (V::Scalar(r_er_a), er_ref), negate, expr)? {
                        self.scalar(v, Tys::BOOL)?
                    } else if let Some(peq_t) = self.world.lang_def("eq")
                        && let Some(eq_fn) = self.world.trait_method(peq_t, "eq")
                    {
                        let eargs = self.world.tys.tuple(&[err_ty, err_ty]);
                        let eabi = self.abi_for(eq_fn, eargs, expr)?;
                        let v = self.call_args(&eabi, &[(V::Scalar(l_er_a), er_ref), (V::Scalar(r_er_a), er_ref)], Tys::BOOL)?;
                        let b = self.scalar(v, Tys::BOOL)?;
                        if negate {
                            let one8 = self.b.iconst(Type::I8, 1);
                            self.b.binary(BinaryOp::Bxor, b, one8)
                        } else {
                            b
                        }
                    } else {
                        return Ok(None);
                    };
                    self.b.def_var(res_var, er_eq);
                    self.b.jump(done_bb, &[]);

                    self.b.switch_to_block(done_bb);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
            }
            if (ik.is_int() && !matches!(ik, K::I128 | K::U128)) || matches!(ik, K::Bool | K::Char) {
                let lp = self.scalar(lval, lty)?;
                let rp = self.scalar(rval, rty)?;
                let lv = self.read(Place::Mem(lp, None), li)?;
                let rv = self.read(Place::Mem(rp, None), ri)?;
                let ls = self.scalar(lv, li)?;
                let rs = self.scalar(rv, ri)?;
                let cc = if negate { IntCC::Ne } else { IntCC::Eq };
                return Ok(Some(V::Scalar(self.b.icmp(cc, ls, rs))));
            }
            if matches!(ik, K::I128 | K::U128) {
                let lp = self.scalar(lval, lty)?;
                let rp = self.scalar(rval, rty)?;
                let l0 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 0);
                let l1 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 8);
                let r0 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 0);
                let r1 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 8);
                let eq0 = self.b.icmp(IntCC::Eq, l0, r0);
                let eq1 = self.b.icmp(IntCC::Eq, l1, r1);
                let mut res = self.b.binary(BinaryOp::Band, eq0, eq1);
                if negate {
                    let one = self.b.iconst(Type::I8, 1);
                    res = self.b.binary(BinaryOp::Bxor, res, one);
                }
                return Ok(Some(V::Scalar(res)));
            }
        }
        if self.world.tys.kind(li).is_ptr() && self.world.tys.kind(ri).is_ptr() {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let lv = self.read(Place::Mem(lp, None), li)?;
            let rv = self.read(Place::Mem(rp, None), ri)?;
            let llay = self.lay(li)?;
            let rlay = self.lay(ri)?;
            match (llay.repr, rlay.repr) {
                (Repr::Scalar(_), Repr::Scalar(_)) => {
                    let ls = self.scalar(lv, li)?;
                    let rs = self.scalar(rv, ri)?;
                    let cc = if negate { IntCC::Ne } else { IntCC::Eq };
                    return Ok(Some(V::Scalar(self.b.icmp(cc, ls, rs))));
                }
                (Repr::Pair(_, _), Repr::Pair(_, _)) => {
                    let (a0, a1) = self.pair(lv, li)?;
                    let (b0, b1) = self.pair(rv, ri)?;
                    let eq0 = self.b.icmp(IntCC::Eq, a0, b0);
                    let eq1 = self.b.icmp(IntCC::Eq, a1, b1);
                    let mut res = self.b.binary(BinaryOp::Band, eq0, eq1);
                    if negate {
                        let one = self.b.iconst(Type::I8, 1);
                        res = self.b.binary(BinaryOp::Bxor, res, one);
                    }
                    return Ok(Some(V::Scalar(res)));
                }
                _ => {}
            }
        }
        let lslice = self.extract_slice_pair(lval, lty, li)?;
        let rslice = self.extract_slice_pair(rval, rty, ri)?;
        if let (Some((lptr, llen, lelem)), Some((rptr, rlen, relem))) = (lslice, rslice) {
            let lelem_lay = self.lay(lelem)?;
            let relem_lay = self.lay(relem)?;
            let is_bitwise_eq = lelem == relem
                && matches!(
                    self.world.tys.kind(lelem),
                    K::Bool
                        | K::Char
                        | K::I8
                        | K::I16
                        | K::I32
                        | K::I64
                        | K::I128
                        | K::Isize
                        | K::U8
                        | K::U16
                        | K::U32
                        | K::U64
                        | K::U128
                        | K::Usize
                );
            if is_bitwise_eq {
                let eq = self.emit_memcmp_eq(lptr, llen, rptr, rlen, lelem_lay.size, negate);
                return Ok(Some(V::Scalar(eq)));
            }
            if let Some(eq_trait) = self.world.lang_def("eq")
                && let Some(eq_def) = self.world.trait_method(eq_trait, "eq")
            {
                let len_eq = self.b.icmp(IntCC::Eq, llen, rlen);
                let loop_head = self.b.create_block();
                let loop_body = self.b.create_block();
                let set_true = self.b.create_block();
                let done = self.b.create_block();
                let res_var = self.b.declare_var(Type::I8);
                let false_v = self.b.iconst(Type::I8, 0);
                self.b.def_var(res_var, false_v);
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.def_var(idx_var, zero);
                self.b.brif(len_eq, loop_head, &[], done, &[]);
                self.b.switch_to_block(loop_head);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, llen);
                self.b.brif(more, loop_body, &[], set_true, &[]);
                self.b.switch_to_block(loop_body);
                let les = self.b.iconst(Type::I64, lelem_lay.size as u128);
                let loff = self.b.binary(BinaryOp::Imul, idx, les);
                let loff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, loff);
                let lp = self.b.binary(BinaryOp::Iadd, lptr, loff_p);
                let res_s = self.b.iconst(Type::I64, relem_lay.size as u128);
                let roff = self.b.binary(BinaryOp::Imul, idx, res_s);
                let roff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, roff);
                let rp = self.b.binary(BinaryOp::Iadd, rptr, roff_p);
                let lref_ty = self.world.tys.reference(lelem, false);
                let rref_ty = self.world.tys.reference(relem, false);
                let eq_res = if let Some(inlined) = self.try_inline_eq((V::Scalar(lp), lref_ty), (V::Scalar(rp), rref_ty), false, expr)? {
                    self.scalar(inlined, Tys::BOOL)?
                } else {
                    let eq_args = self.world.tys.tuple(&[lelem, relem]);
                    let abi = self.abi_for(eq_def, eq_args, expr)?;
                    let v = self.call_args(&abi, &[(V::Scalar(lp), lref_ty), (V::Scalar(rp), rref_ty)], Tys::BOOL)?;
                    self.scalar(v, Tys::BOOL)?
                };
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next);
                self.b.brif(eq_res, loop_head, &[], done, &[]);
                self.b.switch_to_block(set_true);
                let true_v = self.b.iconst(Type::I8, 1);
                self.b.def_var(res_var, true_v);
                self.b.jump(done, &[]);
                self.b.switch_to_block(done);
                let mut out = self.b.use_var(res_var);
                if negate {
                    let one8 = self.b.iconst(Type::I8, 1);
                    out = self.b.binary(BinaryOp::Bxor, out, one8);
                }
                return Ok(Some(V::Scalar(out)));
            }
        }
        if li == ri
            && self.world.tys.kind(li) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(li))
            && self.world.tys.args_of(li).len() == 1
        {
            let opt_def = self.world.tys.a(li);
            let inner = self.world.tys.arg(li, 0);
            let some_v = self
                .adt_variant_by_name(opt_def, "Some")
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            let laddr = self.scalar(lval, lty)?;
            let raddr = self.scalar(rval, rty)?;
            let lplace = Place::Mem(laddr, None);
            let rplace = Place::Mem(raddr, None);
            let l_some = self.variant_test(lplace, li, some_v)?;
            let r_some = self.variant_test(rplace, li, some_v)?;
            if let (Some(ls), Some(rs)) = (l_some, r_some) {
                let res_var = self.b.declare_var(Type::I8);
                let false_v = self.b.iconst(Type::I8, 0);
                let true_v = self.b.iconst(Type::I8, 1);
                let same_tag = self.b.icmp(IntCC::Eq, ls, rs);
                let check_some = self.b.create_block();
                let both_some = self.b.create_block();
                let both_none = self.b.create_block();
                let done = self.b.create_block();
                self.b.def_var(res_var, false_v);
                self.b.brif(same_tag, check_some, &[], done, &[]);
                self.b.switch_to_block(check_some);
                self.b.brif(ls, both_some, &[], both_none, &[]);
                self.b.switch_to_block(both_none);
                self.b.def_var(res_var, true_v);
                self.b.jump(done, &[]);
                self.b.switch_to_block(both_some);
                let lp = self.project_field_any(lplace, li, some_v, 0, expr)?;
                let rp = self.project_field_any(rplace, li, some_v, 0, expr)?;
                let eq_b = self.emit_value_eq(lp, rp, inner, expr)?;
                if !self.dead() {
                    self.b.def_var(res_var, eq_b);
                    self.b.jump(done, &[]);
                }
                self.b.switch_to_block(done);
                let mut out = self.b.use_var(res_var);
                if negate {
                    let one8 = self.b.iconst(Type::I8, 1);
                    out = self.b.binary(BinaryOp::Bxor, out, one8);
                }
                return Ok(Some(V::Scalar(out)));
            }
        }
        if li == ri && self.world.tys.kind(li) == K::Adt && self.world.path_small(self.world.tys.a(li)) == "core::cmp::Ordering" {
            let laddr = self.scalar(lval, lty)?;
            let raddr = self.scalar(rval, rty)?;
            let lv = self.b.load(Type::I8, MemFlags::aligned(1), laddr, 0);
            let rv = self.b.load(Type::I8, MemFlags::aligned(1), raddr, 0);
            let cc = if negate { IntCC::Ne } else { IntCC::Eq };
            let out = self.b.icmp(cc, lv, rv);
            return Ok(Some(V::Scalar(out)));
        }
        if li == ri && self.world.tys.kind(li) == K::Tuple {
            let (lay, ftys) = self.field_layout(li, NONE)?;
            if ftys.is_empty() {
                let bit = if negate { 0u128 } else { 1u128 };
                return Ok(Some(V::Scalar(self.b.iconst(Type::I8, bit))));
            }
            let laddr = self.scalar(lval, lty)?;
            let raddr = self.scalar(rval, rty)?;
            let res_var = self.b.declare_var(Type::I8);
            let false_v = self.b.iconst(Type::I8, 0);
            self.b.def_var(res_var, false_v);
            let done = self.b.create_block();
            for (i, &fty) in ftys.iter().enumerate() {
                let off = lay.offsets[i];
                let lp = Place::Mem(self.ptr_add(laddr, off), None);
                let rp = Place::Mem(self.ptr_add(raddr, off), None);
                let eq_i = self.emit_value_eq(lp, rp, fty, expr)?;
                if self.dead() {
                    break;
                }
                if i + 1 == ftys.len() {
                    self.b.def_var(res_var, eq_i);
                    self.b.jump(done, &[]);
                } else {
                    let next_bb = self.b.create_block();
                    self.b.brif(eq_i, next_bb, &[], done, &[]);
                    self.b.switch_to_block(next_bb);
                }
            }
            self.b.switch_to_block(done);
            let mut out = self.b.use_var(res_var);
            if negate {
                let one8 = self.b.iconst(Type::I8, 1);
                out = self.b.binary(BinaryOp::Bxor, out, one8);
            }
            return Ok(Some(V::Scalar(out)));
        }
        if (lty != lhs.1 || rty != rhs.1)
            && li == ri
            && matches!(self.lay(lty)?.repr, Repr::Scalar(_))
            && let Some(eq_trait) = self.world.lang_def("eq")
            && let Some(eq_def) = self.world.trait_method(eq_trait, "eq")
        {
            let ref_ty = self.world.tys.reference(li, false);
            let eq_args = self.world.tys.tuple(&[li, li]);
            let abi = self.abi_for(eq_def, eq_args, expr)?;
            let v = self.call_args(&abi, &[(lval, ref_ty), (rval, ref_ty)], Tys::BOOL)?;
            let mut out = self.scalar(v, Tys::BOOL)?;
            if negate {
                let one8 = self.b.iconst(Type::I8, 1);
                out = self.b.binary(BinaryOp::Bxor, out, one8);
            }
            return Ok(Some(V::Scalar(out)));
        }
        Ok(None)
    }

    pub(super) fn emit_value_eq(&mut self, lp: Place, rp: Place, ty: Ty, expr: u32) -> R<Value> {
        let k = self.world.tys.kind(ty);
        if k.is_ref() {
            let inner = self.world.tys.inner(ty);
            if matches!(self.lay(ty)?.repr, Repr::Scalar(_)) {
                let lv = self.read(lp, ty)?;
                let rv = self.read(rp, ty)?;
                let lptr = self.scalar(lv, ty)?;
                let rptr = self.scalar(rv, ty)?;
                return self.emit_value_eq(Place::Mem(lptr, None), Place::Mem(rptr, None), inner, expr);
            }
        }
        if (k.is_int() && !matches!(k, K::I128 | K::U128)) || matches!(k, K::Bool | K::Char) {
            let lv = self.read(lp, ty)?;
            let rv = self.read(rp, ty)?;
            let ls = self.scalar(lv, ty)?;
            let rs = self.scalar(rv, ty)?;
            return Ok(self.b.icmp(IntCC::Eq, ls, rs));
        }
        let laddr = self.place_addr(lp, ty, expr)?;
        let raddr = self.place_addr(rp, ty, expr)?;
        let ref_ty = self.world.tys.reference(ty, false);
        let lref = match lp {
            Place::Mem(_, Some(m)) => V::Pair(laddr, m),
            _ => V::Scalar(laddr),
        };
        let rref = match rp {
            Place::Mem(_, Some(m)) => V::Pair(raddr, m),
            _ => V::Scalar(raddr),
        };
        if let Some(inlined) = self.try_inline_eq((lref, ref_ty), (rref, ref_ty), false, expr)? {
            return self.scalar(inlined, Tys::BOOL);
        }
        let Some(eq_trait) = self.world.lang_def("eq") else {
            return unsupported("PartialEq lang item", expr);
        };
        let Some(eq_def) = self.world.trait_method(eq_trait, "eq") else {
            return unsupported("PartialEq::eq method", expr);
        };
        let args = self.world.tys.tuple(&[ty, ty]);
        let abi = self.abi_for(eq_def, args, expr)?;
        let v = self.call_args(&abi, &[(lref, ref_ty), (rref, ref_ty)], Tys::BOOL)?;
        self.scalar(v, Tys::BOOL)
    }

    pub(super) fn try_inline_cmp(&mut self, lhs: (V, Ty), rhs: (V, Ty), ord_ty: Ty, expr: u32) -> R<Option<V>> {
        let mut lval = lhs.0;
        let mut lty = lhs.1;
        let mut rval = rhs.0;
        let mut rty = rhs.1;
        while self.world.tys.kind(lty).is_ref() && self.world.tys.kind(self.world.tys.inner(lty)).is_ref() {
            let p = self.scalar(lval, lty)?;
            lty = self.world.tys.inner(lty);
            lval = self.read(Place::Mem(p, None), lty)?;
        }
        while self.world.tys.kind(rty).is_ref() && self.world.tys.kind(self.world.tys.inner(rty)).is_ref() {
            let p = self.scalar(rval, rty)?;
            rty = self.world.tys.inner(rty);
            rval = self.read(Place::Mem(p, None), rty)?;
        }
        if !self.world.tys.kind(lty).is_ref() || !self.world.tys.kind(rty).is_ref() {
            return Ok(None);
        }
        let li = self.world.tys.inner(lty);
        let ri = self.world.tys.inner(rty);
        if li != ri {
            return Ok(None);
        }
        let ord_def = self.world.tys.a(ord_ty);
        let less_v = self
            .adt_variant_by_name(ord_def, "Less")
            .ok_or(Error::Unsupported("Ordering::Less", expr))?;
        let equal_v = self
            .adt_variant_by_name(ord_def, "Equal")
            .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
        let greater_v = self
            .adt_variant_by_name(ord_def, "Greater")
            .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
        let ik = self.world.tys.kind(li);
        if (ik.is_int() && !matches!(ik, K::I128 | K::U128)) || matches!(ik, K::Bool | K::Char) {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let lv = self.read(Place::Mem(lp, None), li)?;
            let rv = self.read(Place::Mem(rp, None), ri)?;
            let ls = self.scalar(lv, li)?;
            let rs = self.scalar(rv, ri)?;
            let lt_cc = if ik.is_signed() { IntCC::Slt } else { IntCC::Ult };
            let gt_cc = if ik.is_signed() { IntCC::Sgt } else { IntCC::Ugt };
            let is_lt = self.b.icmp(lt_cc, ls, rs);
            let is_gt = self.b.icmp(gt_cc, ls, rs);
            let less = self.construct(ord_ty, less_v, &[])?;
            let equal = self.construct(ord_ty, equal_v, &[])?;
            let greater = self.construct(ord_ty, greater_v, &[])?;
            let ls_v = self.scalar(less, ord_ty)?;
            let eq_v = self.scalar(equal, ord_ty)?;
            let gt_v = self.scalar(greater, ord_ty)?;
            let ge_or_eq = self.b.select(is_gt, gt_v, eq_v);
            let out = self.b.select(is_lt, ls_v, ge_or_eq);
            return Ok(Some(V::Scalar(out)));
        }
        if ik == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(li)).as_str(),
                "std::time::Instant" | "std::time::SystemTime"
            )
            && let Some((o0, t0)) = self.field_offset_by_name(li, "0")?
            && let Some((o1, ts_ty)) = self.field_offset_by_name(t0, "t")?
            && let Some((sec_rel, _)) = self.field_offset_by_name(ts_ty, "tv_sec")?
            && let Some((nsec_rel, _)) = self.field_offset_by_name(ts_ty, "tv_nsec")?
        {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let sec_off = (o0 + o1 + sec_rel) as i32;
            let nsec_off = (o0 + o1 + nsec_rel) as i32;
            let ls = self.b.load(Type::I64, MemFlags::aligned(8), lp, sec_off);
            let rs = self.b.load(Type::I64, MemFlags::aligned(8), rp, sec_off);
            let ln = self.b.load(Type::I32, MemFlags::aligned(4), lp, nsec_off);
            let rn = self.b.load(Type::I32, MemFlags::aligned(4), rp, nsec_off);
            let less = self.construct(ord_ty, less_v, &[])?;
            let equal = self.construct(ord_ty, equal_v, &[])?;
            let greater = self.construct(ord_ty, greater_v, &[])?;
            let ls_v = self.scalar(less, ord_ty)?;
            let eq_v = self.scalar(equal, ord_ty)?;
            let gt_v = self.scalar(greater, ord_ty)?;
            let n_gt = self.b.icmp(IntCC::Ugt, ln, rn);
            let n_ge = self.b.select(n_gt, gt_v, eq_v);
            let n_lt = self.b.icmp(IntCC::Ult, ln, rn);
            let n_ord = self.b.select(n_lt, ls_v, n_ge);
            let s_gt = self.b.icmp(IntCC::Sgt, ls, rs);
            let s_ge = self.b.select(s_gt, gt_v, n_ord);
            let s_lt = self.b.icmp(IntCC::Slt, ls, rs);
            let out = self.b.select(s_lt, ls_v, s_ge);
            return Ok(Some(V::Scalar(out)));
        }
        if ik == K::Adt
            && self.world.path_small(self.world.tys.a(li)) == "core::time::Duration"
            && let Some((secs_off, _)) = self.field_offset_by_name(li, "secs")?
            && let Some((nanos_off, _)) = self.field_offset_by_name(li, "nanos")?
        {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let ls = self.b.load(Type::I64, MemFlags::aligned(8), lp, secs_off as i32);
            let rs = self.b.load(Type::I64, MemFlags::aligned(8), rp, secs_off as i32);
            let ln = self.b.load(Type::I32, MemFlags::aligned(4), lp, nanos_off as i32);
            let rn = self.b.load(Type::I32, MemFlags::aligned(4), rp, nanos_off as i32);
            let less = self.construct(ord_ty, less_v, &[])?;
            let equal = self.construct(ord_ty, equal_v, &[])?;
            let greater = self.construct(ord_ty, greater_v, &[])?;
            let ls_v = self.scalar(less, ord_ty)?;
            let eq_v = self.scalar(equal, ord_ty)?;
            let gt_v = self.scalar(greater, ord_ty)?;
            let n_gt = self.b.icmp(IntCC::Ugt, ln, rn);
            let n_ge = self.b.select(n_gt, gt_v, eq_v);
            let n_lt = self.b.icmp(IntCC::Ult, ln, rn);
            let n_ord = self.b.select(n_lt, ls_v, n_ge);
            let s_gt = self.b.icmp(IntCC::Ugt, ls, rs);
            let s_ge = self.b.select(s_gt, gt_v, n_ord);
            let s_lt = self.b.icmp(IntCC::Ult, ls, rs);
            let out = self.b.select(s_lt, ls_v, s_ge);
            return Ok(Some(V::Scalar(out)));
        }
        if ik == K::Adt
            && (self.world.prelude_def("Box", true) == Some(self.world.tys.a(li))
                || self.world.lang_def("owned_box") == Some(self.world.tys.a(li)))
            && let Some(&box_inner) = self.world.tys.args_of(li).first()
            && self.world.tys.kind(box_inner) != K::Dyn
        {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let inner_ref_ty = self.world.tys.reference(box_inner, false);
            let (lv, rv) = if matches!(self.lay(li)?.repr, Repr::Pair(_, _)) {
                let l0 = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, 0);
                let l1 = self.b.load(Type::I64, MemFlags::aligned(8), lp, 8);
                let r0 = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, 0);
                let r1 = self.b.load(Type::I64, MemFlags::aligned(8), rp, 8);
                (V::Pair(l0, l1), V::Pair(r0, r1))
            } else {
                let l0 = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, 0);
                let r0 = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, 0);
                (V::Scalar(l0), V::Scalar(r0))
            };
            if let Some(v) = self.try_inline_cmp((lv, inner_ref_ty), (rv, inner_ref_ty), ord_ty, expr)? {
                return Ok(Some(v));
            }
            if let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
                && let Some(cmp_def) = self.world.trait_method(ord_trait, "cmp")
            {
                let cmp_args = self.world.tys.tuple(&[box_inner]);
                let abi = self.abi_for(cmp_def, cmp_args, expr)?;
                return self.call_args(&abi, &[(lv, inner_ref_ty), (rv, inner_ref_ty)], ord_ty).map(Some);
            }
        }
        if matches!(ik, K::I128 | K::U128) {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let l_lo = self.b.load(Type::I64, MemFlags::aligned(8), lp, 0);
            let l_hi = self.b.load(Type::I64, MemFlags::aligned(8), lp, 8);
            let r_lo = self.b.load(Type::I64, MemFlags::aligned(8), rp, 0);
            let r_hi = self.b.load(Type::I64, MemFlags::aligned(8), rp, 8);
            let hi_lt_cc = if ik == K::I128 { IntCC::Slt } else { IntCC::Ult };
            let hi_gt_cc = if ik == K::I128 { IntCC::Sgt } else { IntCC::Ugt };
            let hi_lt = self.b.icmp(hi_lt_cc, l_hi, r_hi);
            let hi_gt = self.b.icmp(hi_gt_cc, l_hi, r_hi);
            let hi_eq = self.b.icmp(IntCC::Eq, l_hi, r_hi);
            let lo_lt = self.b.icmp(IntCC::Ult, l_lo, r_lo);
            let lo_gt = self.b.icmp(IntCC::Ugt, l_lo, r_lo);
            let eq_lo_lt = self.b.binary(BinaryOp::Band, hi_eq, lo_lt);
            let eq_lo_gt = self.b.binary(BinaryOp::Band, hi_eq, lo_gt);
            let is_lt = self.b.binary(BinaryOp::Bor, hi_lt, eq_lo_lt);
            let is_gt = self.b.binary(BinaryOp::Bor, hi_gt, eq_lo_gt);
            let less = self.construct(ord_ty, less_v, &[])?;
            let equal = self.construct(ord_ty, equal_v, &[])?;
            let greater = self.construct(ord_ty, greater_v, &[])?;
            let ls_v = self.scalar(less, ord_ty)?;
            let eq_v = self.scalar(equal, ord_ty)?;
            let gt_v = self.scalar(greater, ord_ty)?;
            let ge_or_eq = self.b.select(is_gt, gt_v, eq_v);
            let out = self.b.select(is_lt, ls_v, ge_or_eq);
            return Ok(Some(V::Scalar(out)));
        }
        if let (Some((lptr, llen, lelem)), Some((rptr, rlen, relem))) =
            (self.extract_slice_pair(lval, lty, li)?, self.extract_slice_pair(rval, rty, ri)?)
            && lelem == relem
        {
            let less = self.construct(ord_ty, less_v, &[])?;
            let equal = self.construct(ord_ty, equal_v, &[])?;
            let greater = self.construct(ord_ty, greater_v, &[])?;
            let ls_v = self.scalar(less, ord_ty)?;
            let eq_v = self.scalar(equal, ord_ty)?;
            let gt_v = self.scalar(greater, ord_ty)?;
            let l_shorter = self.b.icmp(IntCC::Ult, llen, rlen);
            let min_len = self.b.select(l_shorter, llen, rlen);
            let len_gt = self.b.icmp(IntCC::Ugt, llen, rlen);
            let len_ord = self.b.select(len_gt, gt_v, eq_v);
            let len_ord = self.b.select(l_shorter, ls_v, len_ord);
            if lelem == Tys::U8 {
                let zero64 = self.b.iconst(Type::I64, 0);
                let zero32 = self.b.iconst(Type::I32, 0);
                let has_bytes = self.b.icmp(IntCC::Ne, min_len, zero64);
                let cmp_var = self.b.declare_var(Type::I32);
                self.b.def_var(cmp_var, zero32);
                let do_cmp = self.b.create_block();
                let after_cmp = self.b.create_block();
                self.b.brif(has_bytes, do_cmp, &[], after_cmp, &[]);
                self.b.switch_to_block(do_cmp);
                let memcmp = self.ctx.get_or_declare_func(
                    self.module,
                    "memcmp",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let c = self.b.call(memcmp, &[lptr, rptr, min_len], &[Type::I32])[0];
                self.b.def_var(cmp_var, c);
                self.b.jump(after_cmp, &[]);
                self.b.switch_to_block(after_cmp);
                let cval = self.b.use_var(cmp_var);
                let c_lt = self.b.icmp(IntCC::Slt, cval, zero32);
                let c_gt = self.b.icmp(IntCC::Sgt, cval, zero32);
                let out = self.b.select(c_gt, gt_v, len_ord);
                let out = self.b.select(c_lt, ls_v, out);
                return Ok(Some(V::Scalar(out)));
            }
            let elem_lay = self.lay(lelem)?;
            let dest = self.dest(ord_ty)?;
            if let Some(d) = dest {
                self.store(d, V::Scalar(len_ord), ord_ty)?;
            }
            let idx_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.def_var(idx_var, zero);
            let header = self.b.create_block();
            let body_bb = self.b.create_block();
            let ret_bb = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, min_len);
            self.b.brif(more, body_bb, &[], done, &[]);
            self.b.switch_to_block(body_bb);
            let one = self.b.iconst(Type::I64, 1);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, next_idx);
            let (la, ra) = if elem_lay.size == 0 {
                (lptr, rptr)
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                (
                    self.b.binary(BinaryOp::Iadd, lptr, off_p),
                    self.b.binary(BinaryOp::Iadd, rptr, off_p),
                )
            };
            let cval = self.emit_value_cmp(Place::Mem(la, None), Place::Mem(ra, None), lelem, ord_ty, expr)?;
            if !self.dead() {
                let cplace = self.spill(cval, ord_ty)?;
                let is_eq = self
                    .variant_test(cplace, ord_ty, equal_v)?
                    .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
                self.b.brif(is_eq, header, &[], ret_bb, &[]);
                self.b.switch_to_block(ret_bb);
                let cread = self.read(cplace, ord_ty)?;
                if let Some(d) = dest {
                    self.store(d, cread, ord_ty)?;
                }
                self.b.jump(done, &[]);
            }
            self.b.switch_to_block(done);
            return match dest {
                Some(d) => self.read(d, ord_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if ik == K::Array {
            let count = self.world.tys.b(li) as u64;
            let elem_ty = self.world.tys.inner(li);
            if count == 0 {
                return self.construct(ord_ty, equal_v, &[]).map(Some);
            }
            let laddr = self.scalar(lval, lty)?;
            let raddr = self.scalar(rval, rty)?;
            if elem_ty == Tys::U8 {
                let less = self.construct(ord_ty, less_v, &[])?;
                let equal = self.construct(ord_ty, equal_v, &[])?;
                let greater = self.construct(ord_ty, greater_v, &[])?;
                let ls_v = self.scalar(less, ord_ty)?;
                let eq_v = self.scalar(equal, ord_ty)?;
                let gt_v = self.scalar(greater, ord_ty)?;
                let memcmp = self.ctx.get_or_declare_func(
                    self.module,
                    "memcmp",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let len_v = self.b.iconst(Type::I64, count as u128);
                let c = self.b.call(memcmp, &[laddr, raddr, len_v], &[Type::I32])[0];
                let zero32 = self.b.iconst(Type::I32, 0);
                let c_lt = self.b.icmp(IntCC::Slt, c, zero32);
                let c_gt = self.b.icmp(IntCC::Sgt, c, zero32);
                let out = self.b.select(c_gt, gt_v, eq_v);
                let out = self.b.select(c_lt, ls_v, out);
                return Ok(Some(V::Scalar(out)));
            }
            let elem_lay = self.lay(elem_ty)?;
            let equal_val = self.construct(ord_ty, equal_v, &[])?;
            let dest = self.dest(ord_ty)?;
            if let Some(d) = dest {
                self.store(d, equal_val, ord_ty)?;
            }
            let idx_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            let len_v = self.b.iconst(Type::I64, count as u128);
            self.b.def_var(idx_var, zero);
            let header = self.b.create_block();
            let body_bb = self.b.create_block();
            let ret_bb = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len_v);
            self.b.brif(more, body_bb, &[], done, &[]);
            self.b.switch_to_block(body_bb);
            let one = self.b.iconst(Type::I64, 1);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, next_idx);
            let (la, ra) = if elem_lay.size == 0 {
                (laddr, raddr)
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                (
                    self.b.binary(BinaryOp::Iadd, laddr, off_p),
                    self.b.binary(BinaryOp::Iadd, raddr, off_p),
                )
            };
            let cval = self.emit_value_cmp(Place::Mem(la, None), Place::Mem(ra, None), elem_ty, ord_ty, expr)?;
            if !self.dead() {
                let cplace = self.spill(cval, ord_ty)?;
                let is_eq = self
                    .variant_test(cplace, ord_ty, equal_v)?
                    .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
                self.b.brif(is_eq, header, &[], ret_bb, &[]);
                self.b.switch_to_block(ret_bb);
                let cread = self.read(cplace, ord_ty)?;
                if let Some(d) = dest {
                    self.store(d, cread, ord_ty)?;
                }
                self.b.jump(done, &[]);
            }
            self.b.switch_to_block(done);
            return match dest {
                Some(d) => self.read(d, ord_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if ik == K::Tuple {
            let (lay, ftys) = self.field_layout(li, NONE)?;
            if ftys.is_empty() {
                return self.construct(ord_ty, equal_v, &[]).map(Some);
            }
            let laddr = self.scalar(lval, lty)?;
            let raddr = self.scalar(rval, rty)?;
            let equal_val = self.construct(ord_ty, equal_v, &[])?;
            let dest = self.dest(ord_ty)?;
            if let Some(d) = dest {
                self.store(d, equal_val, ord_ty)?;
            }
            let done = self.b.create_block();
            for (i, &fty) in ftys.iter().enumerate() {
                let off = lay.offsets[i];
                let lp = Place::Mem(self.ptr_add(laddr, off), None);
                let rp = Place::Mem(self.ptr_add(raddr, off), None);
                let cval = self.emit_value_cmp(lp, rp, fty, ord_ty, expr)?;
                if self.dead() {
                    break;
                }
                if i + 1 == ftys.len() {
                    if let Some(d) = dest {
                        self.store(d, cval, ord_ty)?;
                    }
                    self.b.jump(done, &[]);
                } else {
                    let cplace = self.spill(cval, ord_ty)?;
                    let is_eq = self
                        .variant_test(cplace, ord_ty, equal_v)?
                        .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
                    let next_bb = self.b.create_block();
                    let ret_bb = self.b.create_block();
                    self.b.brif(is_eq, next_bb, &[], ret_bb, &[]);
                    self.b.switch_to_block(ret_bb);
                    let cread = self.read(cplace, ord_ty)?;
                    if let Some(d) = dest {
                        self.store(d, cread, ord_ty)?;
                    }
                    self.b.jump(done, &[]);
                    self.b.switch_to_block(next_bb);
                }
            }
            self.b.switch_to_block(done);
            return match dest {
                Some(d) => self.read(d, ord_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if ik == K::Adt && self.world.path_small(self.world.tys.a(li)) == "core::cmp::Reverse" && self.world.tys.args_of(li).len() == 1 {
            let elem_ty = self.world.tys.arg(li, 0);
            if !matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn) {
                let laddr = self.scalar(lval, lty)?;
                let raddr = self.scalar(rval, rty)?;
                return self
                    .emit_value_cmp(Place::Mem(raddr, None), Place::Mem(laddr, None), elem_ty, ord_ty, expr)
                    .map(Some);
            }
        }
        if ik == K::Adt && self.world.prelude_def("Option", true) == Some(self.world.tys.a(li)) && self.world.tys.args_of(li).len() == 1 {
            let opt_def = self.world.tys.a(li);
            let elem_ty = self.world.tys.arg(li, 0);
            if !matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            {
                let laddr = self.scalar(lval, lty)?;
                let raddr = self.scalar(rval, rty)?;
                let lplace = Place::Mem(laddr, None);
                let rplace = Place::Mem(raddr, None);
                let dest = self.dest(ord_ty)?;
                let l_some_bb = self.b.create_block();
                let l_none_bb = self.b.create_block();
                let both_some_bb = self.b.create_block();
                let gt_bb = self.b.create_block();
                let lt_bb = self.b.create_block();
                let eq_bb = self.b.create_block();
                let done = self.b.create_block();
                if let Some(ls) = self.variant_test(lplace, li, some_v)? {
                    self.b.brif(ls, l_some_bb, &[], l_none_bb, &[]);
                } else {
                    self.b.jump(l_some_bb, &[]);
                }
                self.b.switch_to_block(l_some_bb);
                if let Some(rs) = self.variant_test(rplace, li, some_v)? {
                    self.b.brif(rs, both_some_bb, &[], gt_bb, &[]);
                } else {
                    self.b.jump(both_some_bb, &[]);
                }
                self.b.switch_to_block(l_none_bb);
                if let Some(rs) = self.variant_test(rplace, li, some_v)? {
                    self.b.brif(rs, lt_bb, &[], eq_bb, &[]);
                } else {
                    self.b.jump(lt_bb, &[]);
                }
                self.b.switch_to_block(gt_bb);
                let gv = self.construct(ord_ty, greater_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, gv, ord_ty)?;
                }
                self.b.jump(done, &[]);
                self.b.switch_to_block(lt_bb);
                let lv = self.construct(ord_ty, less_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, lv, ord_ty)?;
                }
                self.b.jump(done, &[]);
                self.b.switch_to_block(eq_bb);
                let ev = self.construct(ord_ty, equal_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, ev, ord_ty)?;
                }
                self.b.jump(done, &[]);
                self.b.switch_to_block(both_some_bb);
                let lp = self.project_field_any(lplace, li, some_v, 0, expr)?;
                let rp = self.project_field_any(rplace, li, some_v, 0, expr)?;
                let cval = self.emit_value_cmp(lp, rp, elem_ty, ord_ty, expr)?;
                if !self.dead() {
                    if let Some(d) = dest {
                        self.store(d, cval, ord_ty)?;
                    }
                    self.b.jump(done, &[]);
                }
                self.b.switch_to_block(done);
                return match dest {
                    Some(d) => self.read(d, ord_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if (lty != lhs.1 || rty != rhs.1)
            && !matches!(ik, K::Str | K::Slice | K::Dyn)
            && let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
            && let Some(cmp_def) = self.world.trait_method(ord_trait, "cmp")
        {
            let ref_ty = self.world.tys.reference(li, false);
            let cmp_args = self.world.tys.tuple(&[li]);
            let abi = self.abi_for(cmp_def, cmp_args, expr)?;
            let v = self.call_args(&abi, &[(lval, ref_ty), (rval, ref_ty)], ord_ty)?;
            return Ok(Some(v));
        }
        Ok(None)
    }

    pub(super) fn is_inline_total_ord(&mut self, mut ty: Ty) -> bool {
        while self.world.tys.kind(ty).is_ref() {
            let inner = self.world.tys.inner(ty);
            if matches!(self.world.tys.kind(inner), K::Slice | K::Str) {
                return self.world.tys.kind(inner) == K::Str || self.is_inline_total_ord(self.world.tys.inner(inner));
            }
            ty = inner;
        }
        let k = self.world.tys.kind(ty);
        if k.is_int() || matches!(k, K::Bool | K::Char) {
            return true;
        }
        if k == K::Array {
            return self.is_inline_total_ord(self.world.tys.inner(ty));
        }
        if k == K::Tuple {
            let elems = self.world.tys.args_of(ty).to_vec();
            return elems.into_iter().all(|e| self.is_inline_total_ord(e));
        }
        if k == K::Str {
            return true;
        }
        if k == K::Slice {
            return self.is_inline_total_ord(self.world.tys.inner(ty));
        }
        if k == K::Adt {
            let def = self.world.tys.a(ty);
            if self.world.prelude_def("String", true) == Some(def) {
                return true;
            }
            if self.world.path_small(def) == "core::cmp::Reverse" && self.world.tys.args_of(ty).len() == 1 {
                return self.is_inline_total_ord(self.world.tys.arg(ty, 0));
            }
            if (self.world.prelude_def("Option", true) == Some(def)
                || self.world.prelude_def("Vec", true) == Some(def)
                || self.world.prelude_def("Box", true) == Some(def)
                || self.world.lang_def("owned_box") == Some(def))
                && !self.world.tys.args_of(ty).is_empty()
            {
                return self.is_inline_total_ord(self.world.tys.arg(ty, 0));
            }
            if let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
                && let Some(cmp_def) = self.world.trait_method(ord_trait, "cmp")
                && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(cmp_def, &[ty])
            {
                let rargs = self.world.tys.tuple(&rlist);
                if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                    return true;
                }
            }
        }
        false
    }

    fn try_inline_partial_cmp(&mut self, lhs: (V, Ty), rhs: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ret_ty);
        if args.len() != 1 {
            return Ok(None);
        }
        let ord_ty = args[0];
        if self.world.tys.kind(ord_ty) != K::Adt || self.world.path_small(self.world.tys.a(ord_ty)) != "core::cmp::Ordering" {
            return Ok(None);
        }
        if !self.is_inline_total_ord(lhs.1) || !self.is_inline_total_ord(rhs.1) {
            return Ok(None);
        }
        let Some(ord_val) = self.try_inline_cmp(lhs, rhs, ord_ty, expr)? else {
            return Ok(None);
        };
        let opt_def = self.world.tys.a(ret_ty);
        let some_v = self
            .adt_variant_by_name(opt_def, "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        self.construct(ret_ty, some_v, &[ord_val]).map(Some)
    }

    fn try_lower_slice_range_get(&mut self, recv: (V, Ty), idx: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_ty = recv.1;
        let inner = self.world.tys.inner(recv_ty);
        let (ptr, len, elem_ty) = if self.world.tys.kind(inner) == K::Slice {
            let (p, l) = self.pair(recv.0, recv_ty)?;
            (p, l, self.world.tys.inner(inner))
        } else if self.world.tys.kind(inner) == K::Array {
            let p = self.scalar(recv.0, recv_ty)?;
            let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
            (p, l, self.world.tys.inner(inner))
        } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
            let addr = self.scalar(recv.0, recv_ty)?;
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            (p, l, elem_ty)
        } else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let Some(&some_inner) = self.world.tys.args_of(ret_ty).last() else {
            return Ok(None);
        };
        if !self.world.tys.kind(some_inner).is_ref() {
            return Ok(None);
        }
        let sub_slice = self.world.tys.inner(some_inner);
        if self.world.tys.kind(sub_slice) != K::Slice || self.world.tys.inner(sub_slice) != elem_ty {
            return Ok(None);
        }
        let idx_ty = idx.1;
        let idef = self.world.tys.a(idx_ty);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let (lo, hi, extra_ok) = if self.world.lang_def("RangeFull") == Some(idef) {
            (zero64, len, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("Range") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx.0, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            (s, e, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeFrom") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx.0, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            (s, len, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeTo") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx.0, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            (zero64, e, self.b.iconst(Type::I8, 1))
        } else if self.world.lang_def("RangeInclusive") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let p = self.spill(idx.0, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let Some((ex_off, _)) = self.adt_field_by_name(idx_ty, "exhausted")? else {
                return Ok(None);
            };
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e_inc = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), a, ex_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            let max_u64 = self.b.iconst(Type::I64, u64::MAX as u128);
            let not_max = self.b.icmp(IntCC::Ne, e_inc, max_u64);
            let ok0 = self.b.binary(BinaryOp::Band, not_ex, not_max);
            let e = self.b.binary(BinaryOp::Iadd, e_inc, one64);
            (s, e, ok0)
        } else {
            return Ok(None);
        };
        let opt_def = self.world.tys.a(ret_ty);
        let some_v = self
            .adt_variant_by_name(opt_def, "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let none_v = self
            .adt_variant_by_name(opt_def, "None")
            .ok_or(Error::Unsupported("Option::None", expr))?;
        let elem_lay = self.lay(elem_ty)?;
        let le_ok = self.b.icmp(IntCC::Ule, lo, hi);
        let hi_ok = self.b.icmp(IntCC::Ule, hi, len);
        let b0 = self.b.binary(BinaryOp::Band, le_ok, hi_ok);
        let ok = self.b.binary(BinaryOp::Band, b0, extra_ok);
        let dest = self.dest(ret_ty)?;
        let some_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, some_bb, &[], none_bb, &[]);
        self.b.switch_to_block(some_bb);
        let sub_ptr = if elem_lay.size == 0 {
            ptr
        } else {
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, lo, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            self.b.binary(BinaryOp::Iadd, ptr, off_p)
        };
        let sub_len = self.b.binary(BinaryOp::Isub, hi, lo);
        let sval = self.construct(ret_ty, some_v, &[V::Pair(sub_ptr, sub_len)])?;
        if let Some(d) = dest {
            self.store(d, sval, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(none_bb);
        let nval = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nval, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_catch_unwind(&mut self, mut f_val: V, mut f_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let rargs = self.world.tys.args_of(ret_ty);
        if rargs.len() != 2 {
            return Ok(None);
        }
        let ok_ty = rargs[0];
        let err_ty = rargs[1];
        if !matches!(self.lay(err_ty)?.repr, Repr::Pair(_, _)) {
            return Ok(None);
        }
        let Some(cleanup_fn) = self.alloc_import("__std_catch_unwind_cleanup") else {
            return Ok(None);
        };
        while self.world.tys.kind(f_ty) == K::Adt {
            let adt = self.world.tys.a(f_ty);
            let ap = self.world.path(adt);
            if ap != "core::panic::unwind_safe::AssertUnwindSafe" && ap != "core::panic::AssertUnwindSafe" {
                break;
            }
            let aargs = self.world.tys.args_of(f_ty);
            if aargs.is_empty() {
                break;
            }
            let inner_ty = aargs[0];
            if self.lay(inner_ty)?.size == 0 {
                f_val = V::Zst;
            } else {
                let p = self.spill(f_val, f_ty)?;
                let a = self.place_addr(p, f_ty, expr)?;
                f_val = self.read(Place::Mem(a, None), inner_ty)?;
            }
            f_ty = inner_ty;
        }
        if !matches!(self.world.tys.kind(f_ty), K::Closure | K::FnPtr | K::FnDef) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let ok_v = self
            .adt_variant_by_name(res_def, "Ok")
            .ok_or(Error::Unsupported("Result::Ok", expr))?;
        let err_v = self
            .adt_variant_by_name(res_def, "Err")
            .ok_or(Error::Unsupported("Result::Err", expr))?;
        let dest = self.dest(ret_ty)?;
        let pad = self.b.create_block();
        let exception = self.b.append_block_param(pad, Type::Ptr);
        self.b.set_cold(pad);
        self.b.set_catch(pad);
        let join = self.b.create_block();
        let mut drop_env: Option<(Value, Ty)> = None;
        let res = if self.world.tys.kind(f_ty) == K::Closure {
            let id = self.world.tys.a(f_ty) as usize;
            let info_kind = self.world.closures[id].kind;
            let lay = self.lay(f_ty)?;
            let place = if lay.size == 0 {
                let slot = self.slot(1, 1)?;
                Place::Mem(slot, None)
            } else if let V::Mem(addr) = f_val {
                Place::Mem(addr, None)
            } else {
                let slot = self.slot(lay.size, lay.align)?;
                self.store(Place::Mem(slot, None), f_val, f_ty)?;
                Place::Mem(slot, None)
            };
            if info_kind != crate::world::ClosureKind::FnOnce && self.needs_drop(f_ty)? {
                let env_addr = self.place_addr(place, f_ty, expr)?;
                drop_env = Some((env_addr, f_ty));
            }
            self.call_closure_place_with_pad(place, f_ty, &[], Some(pad), expr)?
        } else {
            self.call_callable_val_with_pad(f_val, f_ty, &[], ok_ty, Some(pad), expr)?
        };
        if !self.dead() {
            if let Some((env_addr, env_ty)) = drop_env {
                let outer_pad = self.cleanup_pad()?;
                self.drop_glue(env_addr, env_ty, outer_pad)?;
            }
            if !self.dead() {
                let oval = self.construct(ret_ty, ok_v, &[res])?;
                if let Some(d) = dest {
                    self.store(d, oval, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
        }
        self.b.switch_to_block(pad);
        let pair = self.b.call(cleanup_fn, &[exception], &[Type::Ptr, Type::Ptr]);
        let payload = V::Pair(pair[0], pair[1]);
        if let Some((env_addr, env_ty)) = drop_env {
            let outer_pad = self.cleanup_pad()?;
            self.drop_glue(env_addr, env_ty, outer_pad)?;
        }
        if !self.dead() {
            let eval = self.construct(ret_ty, err_v, &[payload])?;
            if let Some(d) = dest {
                self.store(d, eval, ret_ty)?;
            }
            self.b.jump(join, &[]);
        }
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn emit_value_cmp(&mut self, lp: Place, rp: Place, ty: Ty, ord_ty: Ty, expr: u32) -> R<V> {
        let k = self.world.tys.kind(ty);
        if k.is_ref() {
            let inner = self.world.tys.inner(ty);
            if !matches!(self.world.tys.kind(inner), K::Str | K::Slice | K::Dyn) {
                let lv = self.read(lp, ty)?;
                let rv = self.read(rp, ty)?;
                let lptr = self.scalar(lv, ty)?;
                let rptr = self.scalar(rv, ty)?;
                return self.emit_value_cmp(Place::Mem(lptr, None), Place::Mem(rptr, None), inner, ord_ty, expr);
            }
        }
        let laddr = self.place_addr(lp, ty, expr)?;
        let raddr = self.place_addr(rp, ty, expr)?;
        let ref_ty = self.world.tys.reference(ty, false);
        let lref = match lp {
            Place::Mem(_, Some(m)) => V::Pair(laddr, m),
            _ => V::Scalar(laddr),
        };
        let rref = match rp {
            Place::Mem(_, Some(m)) => V::Pair(raddr, m),
            _ => V::Scalar(raddr),
        };
        if let Some(inlined) = self.try_inline_cmp((lref, ref_ty), (rref, ref_ty), ord_ty, expr)? {
            return Ok(inlined);
        }
        let ord_trait = self.world.path_def("core::cmp::Ord").ok_or(Error::Unsupported("Ord trait", expr))?;
        let cmp_def = self
            .world
            .trait_method(ord_trait, "cmp")
            .ok_or(Error::Unsupported("Ord::cmp", expr))?;
        let args = self.world.tys.tuple(&[ty]);
        let abi = self.abi_for(cmp_def, args, expr)?;
        self.call_args(&abi, &[(lref, ref_ty), (rref, ref_ty)], ord_ty)
    }

    fn emit_ptr_gt(&mut self, ptr_a: Value, ptr_b: Value, elem_ty: Ty, expr: u32) -> R<Value> {
        let k = self.world.tys.kind(elem_ty);
        if (k.is_int() && !matches!(k, K::I128 | K::U128)) || matches!(k, K::Bool | K::Char) {
            let va = self.read(Place::Mem(ptr_a, None), elem_ty)?;
            let vb = self.read(Place::Mem(ptr_b, None), elem_ty)?;
            let sa = self.scalar(va, elem_ty)?;
            let sb = self.scalar(vb, elem_ty)?;
            let cc = if k.is_signed() { IntCC::Sgt } else { IntCC::Ugt };
            return Ok(self.b.icmp(cc, sa, sb));
        }
        let ord_def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let greater_v = self
            .adt_variant_by_name(ord_def, "Greater")
            .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
        let ord_val = self.emit_value_cmp(Place::Mem(ptr_a, None), Place::Mem(ptr_b, None), elem_ty, ord_ty, expr)?;
        let op = self.spill(ord_val, ord_ty)?;
        Ok(self
            .variant_test(op, ord_ty, greater_v)?
            .unwrap_or_else(|| self.b.iconst(Type::I8, 0)))
    }

    fn emit_heapsort(&mut self, ptr: Value, len: Value, elem_ty: Ty, expr: u32) -> R<()> {
        let elem_lay = self.lay(elem_ty)?;
        let tmp = self.slot(elem_lay.size, elem_lay.align)?;
        let elem_sz = self.b.iconst(Type::I64, elem_lay.size as u128);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let phase_var = self.b.declare_var(Type::I8);
        let start_var = self.b.declare_var(Type::I64);
        let end_var = self.b.declare_var(Type::I64);
        let root_var = self.b.declare_var(Type::I64);
        let best_var = self.b.declare_var(Type::I64);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let half = self.b.binary(BinaryOp::Ushr, len, one);
        self.b.def_var(phase_var, zero8);
        self.b.def_var(start_var, half);
        self.b.def_var(end_var, len);
        self.b.def_var(root_var, zero);
        self.b.def_var(best_var, zero);

        let outer_dispatch = self.b.create_block();
        let build_phase = self.b.create_block();
        let build_step = self.b.create_block();
        let to_sort = self.b.create_block();
        let sort_phase = self.b.create_block();
        let sort_step = self.b.create_block();
        let sift_hdr = self.b.create_block();
        let sift_check_right = self.b.create_block();
        let sift_cmp_right = self.b.create_block();
        let sift_set_right = self.b.create_block();
        let sift_cmp_root = self.b.create_block();
        let sift_swap = self.b.create_block();
        let exit = self.b.create_block();

        self.b.jump(outer_dispatch, &[]);
        self.b.switch_to_block(outer_dispatch);
        let ph = self.b.use_var(phase_var);
        let is_build = self.b.icmp(IntCC::Eq, ph, zero8);
        self.b.brif(is_build, build_phase, &[], sort_phase, &[]);

        self.b.switch_to_block(build_phase);
        let st = self.b.use_var(start_var);
        let more_build = self.b.icmp(IntCC::Ugt, st, zero);
        self.b.brif(more_build, build_step, &[], to_sort, &[]);

        self.b.switch_to_block(build_step);
        let next_st = self.b.binary(BinaryOp::Isub, st, one);
        self.b.def_var(start_var, next_st);
        self.b.def_var(root_var, next_st);
        self.b.jump(sift_hdr, &[]);

        self.b.switch_to_block(to_sort);
        self.b.def_var(phase_var, one8);
        self.b.jump(sort_phase, &[]);

        self.b.switch_to_block(sort_phase);
        let en = self.b.use_var(end_var);
        let more_sort = self.b.icmp(IntCC::Ugt, en, one);
        self.b.brif(more_sort, sort_step, &[], exit, &[]);

        self.b.switch_to_block(sort_step);
        let new_en = self.b.binary(BinaryOp::Isub, en, one);
        self.b.def_var(end_var, new_en);
        let end_mul = self.b.binary(BinaryOp::Imul, new_en, elem_sz);
        let end_off = self.b.cast(CastOp::Bitcast, Type::Ptr, end_mul);
        let end_ptr = self.b.binary(BinaryOp::Iadd, ptr, end_off);
        self.b.memcpy(tmp, ptr, elem_sz);
        self.b.memcpy(ptr, end_ptr, elem_sz);
        self.b.memcpy(end_ptr, tmp, elem_sz);
        self.b.def_var(root_var, zero);
        self.b.jump(sift_hdr, &[]);

        self.b.switch_to_block(sift_hdr);
        let root = self.b.use_var(root_var);
        let cur_end = self.b.use_var(end_var);
        let dbl = self.b.binary(BinaryOp::Ishl, root, one);
        let child = self.b.binary(BinaryOp::Iadd, dbl, one);
        let has_child = self.b.icmp(IntCC::Ult, child, cur_end);
        self.b.brif(has_child, sift_check_right, &[], outer_dispatch, &[]);

        self.b.switch_to_block(sift_check_right);
        self.b.def_var(best_var, child);
        let right = self.b.binary(BinaryOp::Iadd, child, one);
        let has_right = self.b.icmp(IntCC::Ult, right, cur_end);
        self.b.brif(has_right, sift_cmp_right, &[], sift_cmp_root, &[]);

        self.b.switch_to_block(sift_cmp_right);
        let rc_mul = self.b.binary(BinaryOp::Imul, right, elem_sz);
        let rc_off = self.b.cast(CastOp::Bitcast, Type::Ptr, rc_mul);
        let right_ptr = self.b.binary(BinaryOp::Iadd, ptr, rc_off);
        let lc_mul = self.b.binary(BinaryOp::Imul, child, elem_sz);
        let lc_off = self.b.cast(CastOp::Bitcast, Type::Ptr, lc_mul);
        let child_ptr = self.b.binary(BinaryOp::Iadd, ptr, lc_off);
        let right_gt = self.emit_ptr_gt(right_ptr, child_ptr, elem_ty, expr)?;
        self.b.brif(right_gt, sift_set_right, &[], sift_cmp_root, &[]);

        self.b.switch_to_block(sift_set_right);
        self.b.def_var(best_var, right);
        self.b.jump(sift_cmp_root, &[]);

        self.b.switch_to_block(sift_cmp_root);
        let best = self.b.use_var(best_var);
        let b_mul = self.b.binary(BinaryOp::Imul, best, elem_sz);
        let b_off = self.b.cast(CastOp::Bitcast, Type::Ptr, b_mul);
        let best_ptr = self.b.binary(BinaryOp::Iadd, ptr, b_off);
        let r_mul = self.b.binary(BinaryOp::Imul, root, elem_sz);
        let r_off = self.b.cast(CastOp::Bitcast, Type::Ptr, r_mul);
        let root_ptr = self.b.binary(BinaryOp::Iadd, ptr, r_off);
        let best_gt = self.emit_ptr_gt(best_ptr, root_ptr, elem_ty, expr)?;
        self.b.brif(best_gt, sift_swap, &[], outer_dispatch, &[]);

        self.b.switch_to_block(sift_swap);
        self.b.memcpy(tmp, root_ptr, elem_sz);
        self.b.memcpy(root_ptr, best_ptr, elem_sz);
        self.b.memcpy(best_ptr, tmp, elem_sz);
        self.b.def_var(root_var, best);
        self.b.jump(sift_hdr, &[]);

        self.b.switch_to_block(exit);
        Ok(())
    }

    fn emit_insertion_sort(&mut self, ptr: Value, len: Value, elem_ty: Ty, expr: u32) -> R<()> {
        let elem_lay = self.lay(elem_ty)?;
        let tmp = self.slot(elem_lay.size, elem_lay.align)?;
        let elem_sz = self.b.iconst(Type::I64, elem_lay.size as u128);
        let one = self.b.iconst(Type::I64, 1);
        let zero = self.b.iconst(Type::I64, 0);
        let i_var = self.b.declare_var(Type::I64);
        let j_var = self.b.declare_var(Type::I64);
        self.b.def_var(i_var, one);
        let outer_hdr = self.b.create_block();
        let outer_body = self.b.create_block();
        let inner_hdr = self.b.create_block();
        let inner_cmp = self.b.create_block();
        let do_swap = self.b.create_block();
        let outer_next = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(outer_hdr, &[]);
        self.b.switch_to_block(outer_hdr);
        let iv = self.b.use_var(i_var);
        let more_outer = self.b.icmp(IntCC::Ult, iv, len);
        self.b.brif(more_outer, outer_body, &[], exit, &[]);
        self.b.switch_to_block(outer_body);
        self.b.def_var(j_var, iv);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(inner_hdr);
        let jv = self.b.use_var(j_var);
        let more_inner = self.b.icmp(IntCC::Ugt, jv, zero);
        self.b.brif(more_inner, inner_cmp, &[], outer_next, &[]);
        self.b.switch_to_block(inner_cmp);
        let jprev = self.b.binary(BinaryOp::Isub, jv, one);
        let mul_a = self.b.binary(BinaryOp::Imul, jprev, elem_sz);
        let off_a = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_a);
        let ptr_a = self.b.binary(BinaryOp::Iadd, ptr, off_a);
        let mul_b = self.b.binary(BinaryOp::Imul, jv, elem_sz);
        let off_b = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_b);
        let ptr_b = self.b.binary(BinaryOp::Iadd, ptr, off_b);
        let is_gt = self.emit_ptr_gt(ptr_a, ptr_b, elem_ty, expr)?;
        self.b.brif(is_gt, do_swap, &[], outer_next, &[]);
        self.b.switch_to_block(do_swap);
        self.b.memcpy(tmp, ptr_a, elem_sz);
        self.b.memcpy(ptr_a, ptr_b, elem_sz);
        self.b.memcpy(ptr_b, tmp, elem_sz);
        self.b.def_var(j_var, jprev);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(outer_next);
        let iv2 = self.b.use_var(i_var);
        let inext = self.b.binary(BinaryOp::Iadd, iv2, one);
        self.b.def_var(i_var, inext);
        self.b.jump(outer_hdr, &[]);
        self.b.switch_to_block(exit);
        Ok(())
    }

    pub(super) fn extract_slice_pair(&mut self, val: V, ref_ty: Ty, inner: Ty) -> R<Option<(Value, Value, Ty)>> {
        match self.world.tys.kind(inner) {
            K::Str => {
                let (p, l) = self.pair(val, ref_ty)?;
                Ok(Some((p, l, Tys::U8)))
            }
            K::Slice => {
                let (p, l) = self.pair(val, ref_ty)?;
                Ok(Some((p, l, self.world.tys.inner(inner))))
            }
            K::Array => {
                let p = self.scalar(val, ref_ty)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(inner) as u128);
                Ok(Some((p, l, self.world.tys.inner(inner))))
            }
            K::Adt => {
                let pth = self.world.path(self.world.tys.a(inner));
                if matches!(pth.as_str(), "std::ffi::os_str::OsStr" | "std::path::Path") {
                    let (p, l) = self.pair(val, ref_ty)?;
                    return Ok(Some((p, l, Tys::U8)));
                }
                if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)? {
                    let addr = self.scalar(val, ref_ty)?;
                    let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                    let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                    return Ok(Some((p, l, elem_ty)));
                }
                if pth == "alloc::borrow::Cow" {
                    let cow_def = self.world.tys.a(inner);
                    self.world.load_adt(cow_def);
                    if let (Some(bor_v), Some(own_v)) = (
                        self.adt_variant_by_name(cow_def, "Borrowed"),
                        self.adt_variant_by_name(cow_def, "Owned"),
                    ) {
                        let (bor_lay, bor_ftys) = self.field_layout(inner, bor_v)?;
                        let (own_lay, own_ftys) = self.field_layout(inner, own_v)?;
                        let resolved_own = if bor_ftys.len() == 1 && self.world.tys.kind(bor_ftys[0]).is_ref() {
                            let b_inner = self.world.tys.inner(bor_ftys[0]);
                            if b_inner == Tys::STR {
                                self.world.prelude_def("String", true).map(|d| self.world.tys.adt(d, &[]))
                            } else if self.world.tys.kind(b_inner) == K::Slice {
                                let se = self.world.tys.inner(b_inner);
                                self.world.prelude_def("Vec", true).map(|d| {
                                    if let Some(glob) = self.world.path_def("alloc::alloc::Global") {
                                        let gty = self.world.tys.adt(glob, &[]);
                                        self.world.tys.adt(d, &[se, gty])
                                    } else {
                                        self.world.tys.adt(d, &[se])
                                    }
                                })
                            } else {
                                own_ftys.first().copied()
                            }
                        } else {
                            None
                        };
                        if bor_ftys.len() == 1
                            && own_ftys.len() == 1
                            && let Some(own_ty) = resolved_own
                            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(own_ty)?
                            && self.world.tys.kind(bor_ftys[0]).is_ref()
                        {
                            let b_inner = self.world.tys.inner(bor_ftys[0]);
                            let ok = (b_inner == Tys::STR && elem_ty == Tys::U8)
                                || (self.world.tys.kind(b_inner) == K::Slice && self.world.tys.inner(b_inner) == elem_ty);
                            if ok {
                                let addr = self.scalar(val, ref_ty)?;
                                let place = Place::Mem(addr, None);
                                if let Some(is_own) = self.variant_test(place, inner, own_v)? {
                                    let p_var = self.b.declare_var(Type::Ptr);
                                    let l_var = self.b.declare_var(Type::I64);
                                    let own_bb = self.b.create_block();
                                    let bor_bb = self.b.create_block();
                                    let done_bb = self.b.create_block();
                                    self.b.brif(is_own, own_bb, &[], bor_bb, &[]);

                                    self.b.switch_to_block(own_bb);
                                    let op = self
                                        .b
                                        .load(Type::Ptr, MemFlags::aligned(8), addr, (own_lay.offsets[0] + ptr_off) as i32);
                                    let ol = self
                                        .b
                                        .load(Type::I64, MemFlags::aligned(8), addr, (own_lay.offsets[0] + len_off) as i32);
                                    self.b.def_var(p_var, op);
                                    self.b.def_var(l_var, ol);
                                    self.b.jump(done_bb, &[]);

                                    self.b.switch_to_block(bor_bb);
                                    let baddr = self.ptr_add(addr, bor_lay.offsets[0]);
                                    let bv = self.read(Place::Mem(baddr, None), bor_ftys[0])?;
                                    let (bp, bl) = self.pair(bv, bor_ftys[0])?;
                                    self.b.def_var(p_var, bp);
                                    self.b.def_var(l_var, bl);
                                    self.b.jump(done_bb, &[]);

                                    self.b.switch_to_block(done_bb);
                                    return Ok(Some((self.b.use_var(p_var), self.b.use_var(l_var), elem_ty)));
                                }
                            }
                        }
                    }
                }
                if matches!(pth.as_str(), "std::ffi::os_str::OsString" | "std::path::PathBuf") {
                    let mut cur_ty = inner;
                    let mut cur_off = 0u64;
                    for _ in 0..4 {
                        if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(cur_ty)? {
                            let addr = self.scalar(val, ref_ty)?;
                            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, (cur_off + ptr_off) as i32);
                            let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, (cur_off + len_off) as i32);
                            return Ok(Some((p, l, elem_ty)));
                        }
                        if let Some((fo, ft)) = self.adt_field_by_name(cur_ty, "inner")? {
                            cur_off += fo;
                            cur_ty = ft;
                        } else {
                            break;
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_memcmp_eq(&mut self, lptr: Value, llen: Value, rptr: Value, rlen: Value, elem_size: u64, negate: bool) -> Value {
        let len_eq = self.b.icmp(IntCC::Eq, llen, rlen);
        let cmp_bb = self.b.create_block();
        let call_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        let res_var = self.b.declare_var(Type::I8);
        let false_v = self.b.iconst(Type::I8, 0);
        let true_v = self.b.iconst(Type::I8, 1);
        self.b.def_var(res_var, false_v);
        self.b.brif(len_eq, cmp_bb, &[], done_bb, &[]);
        self.b.switch_to_block(cmp_bb);
        let byte_len = if elem_size == 1 {
            llen
        } else {
            let es = self.b.iconst(Type::I64, elem_size as u128);
            self.b.binary(BinaryOp::Imul, llen, es)
        };
        let zero64 = self.b.iconst(Type::I64, 0);
        let is_zero = self.b.icmp(IntCC::Eq, byte_len, zero64);
        self.b.def_var(res_var, true_v);
        self.b.brif(is_zero, done_bb, &[], call_bb, &[]);
        self.b.switch_to_block(call_bb);
        let memcmp = self.ctx.get_or_declare_func(
            self.module,
            "memcmp",
            Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
            Linkage::Import,
            Visibility::Default,
        );
        let c = self.b.call(memcmp, &[lptr, rptr, byte_len], &[Type::I32])[0];
        let zero32 = self.b.iconst(Type::I32, 0);
        let eq = self.b.icmp(IntCC::Eq, c, zero32);
        self.b.def_var(res_var, eq);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        let mut out = self.b.use_var(res_var);
        if negate {
            let one = self.b.iconst(Type::I8, 1);
            out = self.b.binary(BinaryOp::Bxor, out, one);
        }
        out
    }

    pub(super) fn try_lower_for_slice_array_owned_vec(&mut self, expr: u32, pat: u32, iter: u32, iter_ty: Ty, body: u32) -> R<Option<V>> {
        let kind = self.world.tys.kind(iter_ty);
        if kind.is_ref() {
            let pointee = self.world.tys.inner(iter_ty);
            let pk = self.world.tys.kind(pointee);
            if pk == K::Slice || pk == K::Array {
                let value = self.operand(iter)?;
                if self.dead() {
                    return Ok(Some(V::Zst));
                }
                let (base_ptr, len_val) = if pk == K::Slice {
                    self.pair(value, iter_ty)?
                } else {
                    let p = self.scalar(value, iter_ty)?;
                    let l = self.b.iconst(Type::I64, self.world.tys.b(pointee) as u128);
                    (p, l)
                };
                let elem_ty = self.world.tys.inner(pointee);
                let item_ty = self.world.tys.reference(elem_ty, kind == K::RefMut);
                return self.emit_indexed_ref_loop(pat, base_ptr, len_val, elem_ty, item_ty, body).map(Some);
            }
        }
        if let Some((ptr_off, end_off, elem_ty, is_mut)) = self.slice_iter_offsets(iter_ty)? {
            let value = self.operand(iter)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            let place = self.spill(value, iter_ty)?;
            let base = self.place_addr(place, iter_ty, expr)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), base, ptr_off as i32);
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), base, end_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            let len_val = if elem_lay.size == 0 {
                self.b.cast(CastOp::Bitcast, Type::I64, end_or_len)
            } else {
                let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
                let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
                let diff = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            let item_ty = self.world.tys.reference(elem_ty, is_mut);
            return self.emit_indexed_ref_loop(pat, ptr, len_val, elem_ty, item_ty, body).map(Some);
        }
        if let Some((iter_off, count_off, inner_ty)) = self.enumerate_iter_offsets(iter_ty)?
            && let Some((ptr_off, end_off, elem_ty, is_mut)) = self.slice_iter_offsets(inner_ty)?
        {
            let value = self.operand(iter)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            let place = self.spill(value, iter_ty)?;
            let base = self.place_addr(place, iter_ty, expr)?;
            let count0 = self.b.load(Type::I64, MemFlags::aligned(8), base, count_off as i32);
            let inner_addr = if iter_off == 0 {
                base
            } else {
                let off_p = self.b.iconst(Type::Ptr, iter_off as u128);
                self.b.binary(BinaryOp::Iadd, base, off_p)
            };
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), inner_addr, ptr_off as i32);
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), inner_addr, end_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            let len_val = if elem_lay.size == 0 {
                self.b.cast(CastOp::Bitcast, Type::I64, end_or_len)
            } else {
                let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
                let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
                let diff = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            let item_ref_ty = self.world.tys.reference(elem_ty, is_mut);
            let tup_ty = self.world.tys.tuple(&[Tys::USIZE, item_ref_ty]);
            let idx_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.def_var(idx_var, zero);
            let header = self.b.create_block();
            let body_block = self.b.create_block();
            let exit = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len_val);
            self.b.brif(more, body_block, &[], exit, &[]);
            self.b.switch_to_block(body_block);
            let one = self.b.iconst(Type::I64, 1);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, next_idx);
            let elem_addr = if elem_lay.size == 0 {
                ptr
            } else {
                let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
                let offset = self.b.binary(BinaryOp::Imul, idx, elem_size);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
                self.b.binary(BinaryOp::Iadd, ptr, offset)
            };
            let cur_count = self.b.binary(BinaryOp::Iadd, count0, idx);
            let tup_val = self.construct(tup_ty, NONE, &[V::Scalar(cur_count), V::Scalar(elem_addr)])?;
            self.scopes.push_empty();
            self.bind_irrefutable(pat, tup_val, tup_ty)?;
            self.loops.push(super::LoopTarget {
                depth: self.scopes.len() - 1,
                brk: exit,
                cont: header,
                dest: None,
            });
            let body_result = self.lower_block(body);
            self.loops.pop();
            body_result?;
            if !self.dead() {
                self.flush_temps()?;
                let depth = self.scopes.len() - 1;
                self.drop_to(depth)?;
                self.b.jump(header, &[]);
            }
            self.scopes.pop_discard();
            self.b.switch_to_block(exit);
            return Ok(Some(V::Zst));
        }
        if kind == K::Adt
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(iter_ty)?
            && self.world.prelude_def("String", true) != Some(self.world.tys.a(iter_ty))
        {
            let elem_lay = self.lay(elem_ty)?;
            let dealloc_fn = if elem_lay.size > 0 {
                match self.alloc_import("__rust_dealloc") {
                    Some(f) => Some(f),
                    None => return Ok(None),
                }
            } else {
                None
            };
            let value = self.operand(iter)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            let vec_place = self.spill(value, iter_ty)?;
            let vec_addr = self.place_addr(vec_place, iter_ty, expr)?;
            let base_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
            let cap_val = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, cap_off as i32);
            let len_val = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
            let idx_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            self.b.def_var(idx_var, zero);
            let header = self.b.create_block();
            let body_block = self.b.create_block();
            let exit = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len_val);
            self.b.brif(more, body_block, &[], exit, &[]);
            self.b.switch_to_block(body_block);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, next_idx);
            let elem_addr = if elem_lay.size == 0 {
                base_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, base_ptr, off_p)
            };
            let elem_val = self.read(Place::Mem(elem_addr, None), elem_ty)?;
            self.scopes.push_empty();
            self.bind_irrefutable(pat, elem_val, elem_ty)?;
            self.loops.push(super::LoopTarget {
                depth: self.scopes.len() - 1,
                brk: exit,
                cont: header,
                dest: None,
            });
            let body_result = self.lower_block(body);
            self.loops.pop();
            body_result?;
            if !self.dead() {
                self.flush_temps()?;
                let depth = self.scopes.len() - 1;
                self.drop_to(depth)?;
                self.b.jump(header, &[]);
            }
            self.scopes.pop_discard();
            self.b.switch_to_block(exit);
            if self.needs_drop(elem_ty)? {
                let rem_head = self.b.create_block();
                let rem_body = self.b.create_block();
                let rem_done = self.b.create_block();
                self.b.jump(rem_head, &[]);
                self.b.switch_to_block(rem_head);
                let ridx = self.b.use_var(idx_var);
                let rmore = self.b.icmp(IntCC::Ult, ridx, len_val);
                self.b.brif(rmore, rem_body, &[], rem_done, &[]);
                self.b.switch_to_block(rem_body);
                let next_r = self.b.binary(BinaryOp::Iadd, ridx, one);
                self.b.def_var(idx_var, next_r);
                let raddr = if elem_lay.size == 0 {
                    base_ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, ridx, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, base_ptr, off_p)
                };
                let pad = self.cleanup_pad()?;
                self.drop_glue(raddr, elem_ty, pad)?;
                if !self.dead() {
                    self.b.jump(rem_head, &[]);
                }
                self.b.switch_to_block(rem_done);
            }
            if let Some(dealloc) = dealloc_fn {
                let has_cap = self.b.icmp(IntCC::Ne, cap_val, zero);
                let free_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                self.b.switch_to_block(free_bb);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let bytes = self.b.binary(BinaryOp::Imul, cap_val, es);
                let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                self.b.call(dealloc, &[base_ptr, bytes, align], &[]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(Some(V::Zst));
        }
        Ok(None)
    }

    fn emit_indexed_ref_loop(&mut self, pat: u32, base_ptr: Value, len_val: Value, elem_ty: Ty, item_ty: Ty, body: u32) -> R<V> {
        let elem_lay = self.lay(elem_ty)?;
        let idx_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(idx_var, zero);
        let header = self.b.create_block();
        let body_block = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let idx = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, idx, len_val);
        self.b.brif(more, body_block, &[], exit, &[]);
        self.b.switch_to_block(body_block);
        let one = self.b.iconst(Type::I64, 1);
        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
        self.b.def_var(idx_var, next_idx);
        let elem_addr = if elem_lay.size == 0 {
            base_ptr
        } else {
            let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
            let offset = self.b.binary(BinaryOp::Imul, idx, elem_size);
            let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
            self.b.binary(BinaryOp::Iadd, base_ptr, offset)
        };
        self.scopes.push_empty();
        self.bind_irrefutable(pat, V::Scalar(elem_addr), item_ty)?;
        self.loops.push(super::LoopTarget {
            depth: self.scopes.len() - 1,
            brk: exit,
            cont: header,
            dest: None,
        });
        let body_result = self.lower_block(body);
        self.loops.pop();
        body_result?;
        if !self.dead() {
            self.flush_temps()?;
            let depth = self.scopes.len() - 1;
            self.drop_to(depth)?;
            self.b.jump(header, &[]);
        }
        self.scopes.pop_discard();
        self.b.switch_to_block(exit);
        Ok(V::Zst)
    }

    pub(super) fn is_default_external_ne(&mut self, def: u32, args: Ty) -> bool {
        if self.world.name(def) != "ne" || !self.world.ext.def_src.contains_key(&def) {
            return false;
        }
        let norm_args = if args.is_none() { Tys::UNIT } else { args };
        if self.world.ext_mono(def, norm_args).is_some() {
            return false;
        }
        let parent = self.world.def_parent[def as usize];
        parent != NONE && self.world.kind(parent) == DefKind::Trait && self.world.trait_method(parent, "eq").is_some()
    }
    pub(super) fn try_lower_range_inclusive_new(&mut self, start: (V, Ty), end: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let adt = self.world.tys.a(ret_ty);
        if !self.world.load_adt(adt) {
            return Ok(None);
        }
        let (lay, ftys) = self.field_layout(ret_ty, expr)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(si) = fields.iter().position(|f| self.world.syms.str(f.name) == "start") else {
            return Ok(None);
        };
        let Some(ei) = fields.iter().position(|f| self.world.syms.str(f.name) == "end") else {
            return Ok(None);
        };
        let Some(xi) = fields.iter().position(|f| self.world.syms.str(f.name) == "exhausted") else {
            return Ok(None);
        };
        if ftys[si] != start.1 || ftys[ei] != end.1 || ftys[xi] != Tys::BOOL {
            return Ok(None);
        }
        let slot = self.slot(lay.size, lay.align)?;
        let s_addr = if lay.offsets[si] == 0 {
            slot
        } else {
            let o = self.b.iconst(Type::Ptr, lay.offsets[si] as u128);
            self.b.binary(BinaryOp::Iadd, slot, o)
        };
        let e_addr = if lay.offsets[ei] == 0 {
            slot
        } else {
            let o = self.b.iconst(Type::Ptr, lay.offsets[ei] as u128);
            self.b.binary(BinaryOp::Iadd, slot, o)
        };
        let x_addr = if lay.offsets[xi] == 0 {
            slot
        } else {
            let o = self.b.iconst(Type::Ptr, lay.offsets[xi] as u128);
            self.b.binary(BinaryOp::Iadd, slot, o)
        };
        self.store(Place::Mem(s_addr, None), start.0, start.1)?;
        self.store(Place::Mem(e_addr, None), end.0, end.1)?;
        let z = self.b.iconst(Type::I8, 0);
        self.store(Place::Mem(x_addr, None), V::Scalar(z), Tys::BOOL)?;
        self.read(Place::Mem(slot, None), ret_ty).map(Some)
    }

    pub(super) fn try_lower_cell_new(&mut self, val: V, val_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let adt = self.world.tys.a(ret_ty);
        let p = self.world.path_small(adt);
        if p == "core::cell::Cell" || p == "core::cell::UnsafeCell" {
            let lay = self.lay(ret_ty)?;
            if lay.size != self.lay(val_ty)?.size {
                return Ok(None);
            }
            let slot = self.slot(lay.size, lay.align)?;
            self.store(Place::Mem(slot, None), val, val_ty)?;
            return self.read(Place::Mem(slot, None), ret_ty).map(Some);
        }
        if p == "core::cell::RefCell" && self.world.load_adt(adt) {
            let (lay, ftys) = self.field_layout(ret_ty, expr)?;
            let fields = self.world.def_fields[adt as usize].clone();
            let Some(vi) = fields.iter().position(|f| self.world.syms.str(f.name) == "value") else {
                return Ok(None);
            };
            let Some(bi) = fields.iter().position(|f| self.world.syms.str(f.name) == "borrow") else {
                return Ok(None);
            };
            if fields.len() != 2 || self.lay(ftys[vi])?.size != self.lay(val_ty)?.size {
                return Ok(None);
            }
            let slot = self.slot(lay.size, lay.align)?;
            let b_lay = self.lay(ftys[bi])?;
            let zero_b = self.lower_zero_value(ftys[bi])?;
            let b_addr = if lay.offsets[bi] == 0 {
                slot
            } else {
                let o = self.b.iconst(Type::Ptr, lay.offsets[bi] as u128);
                self.b.binary(BinaryOp::Iadd, slot, o)
            };
            if b_lay.size > 0 {
                self.store(Place::Mem(b_addr, None), zero_b, ftys[bi])?;
            }
            let v_addr = if lay.offsets[vi] == 0 {
                slot
            } else {
                let o = self.b.iconst(Type::Ptr, lay.offsets[vi] as u128);
                self.b.binary(BinaryOp::Iadd, slot, o)
            };
            self.store(Place::Mem(v_addr, None), val, val_ty)?;
            return self.read(Place::Mem(slot, None), ret_ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn emit_fmt_write_str(&mut self, write_str_abi: &super::FnAbi, fmt_val: V, fmt_ty: Ty, text: &str, ret_ty: Ty) -> R<V> {
        let data = self.data(text.as_bytes().to_vec());
        let ptr = self.b.data_addr(data, 0);
        let len = self.b.iconst(Type::I64, text.len() as u128);
        let str_ref_ty = self.world.tys.reference(Tys::STR, false);
        self.call_args(write_str_abi, &[(fmt_val, fmt_ty), (V::Pair(ptr, len), str_ref_ty)], ret_ty)
    }

    pub(super) fn try_lower_debug_fmt(
        &mut self,
        (recv_val, recv_ty): (V, Ty),
        (fmt_val, fmt_ty): (V, Ty),
        ret_ty: Ty,
        depth: u8,
        expr: u32,
    ) -> R<Option<V>> {
        if depth >= 4 || !self.world.tys.kind(recv_ty).is_ref() || self.world.tys.kind(fmt_ty) != K::RefMut {
            return Ok(None);
        }
        if self.world.tys.kind(ret_ty) != K::Adt {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        if self.world.prelude_def("Result", true) != Some(res_def) {
            return Ok(None);
        }
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let fmt_inner = self.world.tys.inner(fmt_ty);
        if self.world.tys.kind(fmt_inner) != K::Adt || self.world.name(self.world.tys.a(fmt_inner)) != "Formatter" {
            return Ok(None);
        }
        let Some(&(write_str_def, _)) = self.world.ext_methods(fmt_inner, "write_str", true).first() else {
            return Ok(None);
        };
        let write_str_args = if let Some(kinds) = self.world.param_kinds(write_str_def) {
            let mut g = Vec::with_capacity(kinds.len());
            for k in kinds {
                if k == nanorust_export::schema::PARAM_LIFETIME {
                    g.push(Tys::REGION);
                }
            }
            if g.is_empty() { Tys::UNIT } else { self.world.tys.tuple(&g) }
        } else {
            Tys::UNIT
        };
        let Some(debug_trait) = self.world.path_def("core::fmt::Debug") else {
            return Ok(None);
        };
        let Some(debug_fmt_def) = self.world.trait_method(debug_trait, "fmt") else {
            return Ok(None);
        };
        let self_ty = self.world.tys.inner(recv_ty);
        let sk = self.world.tys.kind(self_ty);
        let opt_def = self.world.prelude_def("Option", true);

        if (sk.is_int() || matches!(sk, K::F32 | K::F64))
            && let Some(disp_trait) = self.world.path_def("core::fmt::Display")
            && let Some(disp_fmt) = self.world.trait_method(disp_trait, "fmt")
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(disp_fmt, &[self_ty])
        {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                let dabi = self.abi_for(impl_fn, rargs, expr)?;
                return self.call_args(&dabi, &[(recv_val, recv_ty), (fmt_val, fmt_ty)], ret_ty).map(Some);
            }
        }
        if sk == K::Bool {
            let addr = self.scalar(recv_val, recv_ty)?;
            let bv = self.b.load(Type::I8, MemFlags::aligned(1), addr, 0);
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let dest = self.dest(ret_ty)?;
            let t_bb = self.b.create_block();
            let f_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(bv, t_bb, &[], f_bb, &[]);
            self.b.switch_to_block(t_bb);
            let rt = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "true", ret_ty)?;
            if let Some(d) = dest {
                self.store(d, rt, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(f_bb);
            let rf = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "false", ret_ty)?;
            if let Some(d) = dest {
                self.store(d, rf, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if let Some(v) = self.try_lower_btree_debug_fmt((recv_val, recv_ty), (fmt_val, fmt_ty), ret_ty, depth, expr)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_hashmap_debug_fmt((recv_val, recv_ty), (fmt_val, fmt_ty), ret_ty, depth, expr)? {
            return Ok(Some(v));
        }
        if sk == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self_ty)).as_str(),
                "std::ffi::os_str::OsStr" | "std::path::Path"
            )
            && matches!(recv_val, V::Pair(_, _))
        {
            let (p, l) = self.pair(recv_val, recv_ty)?;
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            let dargs = self.world.tys.tuple(&[Tys::STR]);
            if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(debug_fmt_def, &[Tys::STR]) {
                let rargs = self.world.tys.tuple(&rlist);
                if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                    let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                    return self
                        .call_args(&dabi, &[(V::Pair(p, l), str_ref_ty), (fmt_val, fmt_ty)], ret_ty)
                        .map(Some);
                }
            }
        }
        if sk == K::Adt && self.world.path_small(self.world.tys.a(self_ty)) == "std::process::ExitStatus" && self.lay(self_ty)?.size == 4 {
            let addr = self.scalar(recv_val, recv_ty)?;
            let raw = self.b.load(Type::I32, MemFlags::aligned(4), addr, 0);
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let r1 = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "unix_wait_status(", ret_ty)?;
            let p1 = self.spill(r1, ret_ty)?;
            let dest = self.dest(ret_ty)?;
            let err1 = self.b.create_block();
            let ok1 = self.b.create_block();
            let join = self.b.create_block();
            if let Some(c) = self.variant_test(p1, ret_ty, err_v)? {
                self.b.brif(c, err1, &[], ok1, &[]);
            } else {
                self.b.jump(ok1, &[]);
            }
            self.b.switch_to_block(err1);
            if let Some(d) = dest {
                let ev = self.read(p1, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(ok1);
            let s32 = self.slot(4, 4)?;
            self.b.store(MemFlags::aligned(4), raw, s32, 0);
            let i32_ref = self.world.tys.reference(Tys::I32, false);
            let _ = self.try_lower_debug_fmt((V::Scalar(s32), i32_ref), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?;
            let r2 = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ")", ret_ty)?;
            if let Some(d) = dest {
                self.store(d, r2, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if sk == K::Adt
            && let Some(ra) = self.rc_arc_layout(self_ty)?
            && let Some(slice_elem) = ra.slice_elem_ty
        {
            let addr = self.scalar(recv_val, recv_ty)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
            let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
            let slice_ty = self.world.tys.slice(slice_elem);
            let slice_ref = self.world.tys.reference(slice_ty, false);
            if let Some(v) = self.try_lower_debug_fmt((V::Pair(data_ptr, len), slice_ref), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                return Ok(Some(v));
            }
        }
        if sk == K::Adt
            && let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(self_ty)?
            && !matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn)
        {
            let elem_lay = self.lay(elem_ty)?;
            let addr = self.scalar(recv_val, recv_ty)?;
            let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let dest = self.dest(ret_ty)?;
            let join = self.b.create_block();
            let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "[", ret_ty)?;
            let open_p = self.spill(r_open, ret_ty)?;
            let err_open = self.b.create_block();
            let loop_init = self.b.create_block();
            if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
                self.b.brif(cond, err_open, &[], loop_init, &[]);
            } else {
                self.b.jump(loop_init, &[]);
            }
            self.b.switch_to_block(err_open);
            if let Some(d) = dest {
                let ev = self.read(open_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(loop_init);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let cap_m1 = self.b.binary(BinaryOp::Isub, cap, one64);
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero64);
            let header = self.b.create_block();
            let body = self.b.create_block();
            let sep_bb = self.b.create_block();
            let fmt_elem_bb = self.b.create_block();
            let err_elem = self.b.create_block();
            let next_iter = self.b.create_block();
            let after_loop = self.b.create_block();
            self.b.jump(header, &[]);
            self.b.switch_to_block(header);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len);
            self.b.brif(more, body, &[], after_loop, &[]);
            self.b.switch_to_block(body);
            let need_sep = self.b.icmp(IntCC::Ne, idx, zero64);
            self.b.brif(need_sep, sep_bb, &[], fmt_elem_bb, &[]);
            self.b.switch_to_block(sep_bb);
            let _ = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ", ", ret_ty)?;
            self.b.jump(fmt_elem_bb, &[]);
            self.b.switch_to_block(fmt_elem_bb);
            let elem_addr = if elem_lay.size == 0 {
                ptr
            } else {
                let h_i = self.b.binary(BinaryOp::Iadd, head, idx);
                let phys = self.b.binary(BinaryOp::Band, h_i, cap_m1);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, phys, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, ptr, off_p)
            };
            let elem_ref_ty = self.world.tys.reference(elem_ty, false);
            let r_elem = if let Some(inlined) =
                self.try_lower_debug_fmt((V::Scalar(elem_addr), elem_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
            {
                inlined
            } else {
                let dargs = self.world.tys.tuple(&[elem_ty]);
                let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                self.call_args(&dabi, &[(V::Scalar(elem_addr), elem_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
            };
            let elem_p = self.spill(r_elem, ret_ty)?;
            if let Some(cond) = self.variant_test(elem_p, ret_ty, err_v)? {
                self.b.brif(cond, err_elem, &[], next_iter, &[]);
            } else {
                self.b.jump(next_iter, &[]);
            }
            self.b.switch_to_block(err_elem);
            if let Some(d) = dest {
                let ev = self.read(elem_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(next_iter);
            let next_idx = self.b.binary(BinaryOp::Iadd, idx, one64);
            self.b.def_var(idx_var, next_idx);
            self.b.jump(header, &[]);
            self.b.switch_to_block(after_loop);
            let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "]", ret_ty)?;
            if let Some(d) = dest {
                self.store(d, r_close, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if sk == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(self_ty))
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self_ty)?
        {
            let addr = self.scalar(recv_val, recv_ty)?;
            let data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            let dargs = self.world.tys.tuple(&[Tys::STR]);
            let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
            return self
                .call_args(&dabi, &[(V::Pair(data, len), str_ref_ty), (fmt_val, fmt_ty)], ret_ty)
                .map(Some);
        }
        if matches!(sk, K::Ptr | K::PtrMut | K::FnPtr) {
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let addr = self.scalar(recv_val, recv_ty)?;
            let ptr_val = self.b.load(Type::I64, MemFlags::aligned(8), addr, 0);
            let _ = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "0x", ret_ty)?;
            let u64_slot = self.slot(8, 8)?;
            self.b.store(MemFlags::aligned(8), ptr_val, u64_slot, 0);
            let u64_ref = self.world.tys.reference(Tys::USIZE, false);
            if let Some(res) = self.try_lower_debug_fmt((V::Scalar(u64_slot), u64_ref), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                return Ok(Some(res));
            }
            return self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "0", ret_ty).map(Some);
        }
        if sk == K::Adt && self.world.path_small(self.world.tys.a(self_ty)) == "alloc::io::buffered::bufwriter::BufWriter" {
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            return self
                .emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "BufWriter { .. }", ret_ty)
                .map(Some);
        }
        if sk == K::Adt && self.world.path_eq(self.world.tys.a(self_ty), "core::cell::Cell") && self.world.tys.args_of(self_ty).len() == 1 {
            let inner_t = self.world.tys.arg(self_ty, 0);
            let inner_ref_ty = self.world.tys.reference(inner_t, false);
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let _ = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "Cell { value: ", ret_ty)?;
            if self
                .try_lower_debug_fmt((recv_val, inner_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
                .is_none()
                && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(debug_fmt_def, &[inner_t])
            {
                let rargs = self.world.tys.tuple(&rlist);
                if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                    let dabi = self.abi_for(impl_fn, rargs, expr)?;
                    let _ = self.call_args(&dabi, &[(recv_val, inner_ref_ty), (fmt_val, fmt_ty)], ret_ty)?;
                }
            }
            return self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, " }", ret_ty).map(Some);
        }
        if sk == K::Adt && Some(self.world.tys.a(self_ty)) == opt_def && self.world.tys.args_of(self_ty).len() == 1 {
            let elem_ty = self.world.tys.arg(self_ty, 0);
            if matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn) {
                return Ok(None);
            }
            let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(self_ty), "Some") else {
                return Ok(None);
            };
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let addr = self.scalar(recv_val, recv_ty)?;
            let place = Place::Mem(addr, None);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            if let Some(cond) = self.variant_test(place, self_ty, some_v)? {
                self.b.brif(cond, some_bb, &[], none_bb, &[]);
            } else {
                self.b.jump(some_bb, &[]);
            }
            self.b.switch_to_block(none_bb);
            let r_none = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "None", ret_ty)?;
            if !self.dead() {
                if let Some(d) = dest {
                    self.store(d, r_none, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(some_bb);
            let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "Some(", ret_ty)?;
            let open_p = self.spill(r_open, ret_ty)?;
            let err_open = self.b.create_block();
            let body_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
                self.b.brif(cond, err_open, &[], body_bb, &[]);
            } else {
                self.b.jump(body_bb, &[]);
            }
            self.b.switch_to_block(err_open);
            if let Some(d) = dest {
                let ev = self.read(open_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(body_bb);
            let fp = self.project_field_any(place, self_ty, some_v, 0, expr)?;
            let faddr = self.place_addr(fp, elem_ty, expr)?;
            let elem_ref_ty = self.world.tys.reference(elem_ty, false);
            let r_elem = if let Some(inlined) =
                self.try_lower_debug_fmt((V::Scalar(faddr), elem_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
            {
                inlined
            } else {
                let dargs = self.world.tys.tuple(&[elem_ty]);
                let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                self.call_args(&dabi, &[(V::Scalar(faddr), elem_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
            };
            let elem_p = self.spill(r_elem, ret_ty)?;
            let err_elem = self.b.create_block();
            let close_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(elem_p, ret_ty, err_v)? {
                self.b.brif(cond, err_elem, &[], close_bb, &[]);
            } else {
                self.b.jump(close_bb, &[]);
            }
            self.b.switch_to_block(err_elem);
            if let Some(d) = dest {
                let ev = self.read(elem_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(close_bb);
            let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ")", ret_ty)?;
            if !self.dead() {
                if let Some(d) = dest {
                    self.store(d, r_close, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if sk == K::Adt && self.world.tys.a(self_ty) == res_def && self.world.tys.args_of(self_ty).len() == 2 {
            let ok_ty = self.world.tys.arg(self_ty, 0);
            let err_payload_ty = self.world.tys.arg(self_ty, 1);
            if matches!(self.world.tys.kind(ok_ty), K::Slice | K::Str | K::Dyn)
                || matches!(self.world.tys.kind(err_payload_ty), K::Slice | K::Str | K::Dyn)
            {
                return Ok(None);
            }
            let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                return Ok(None);
            };
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            let addr = self.scalar(recv_val, recv_ty)?;
            let place = Place::Mem(addr, None);
            let dest = self.dest(ret_ty)?;
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join = self.b.create_block();
            if let Some(cond) = self.variant_test(place, self_ty, ok_v)? {
                self.b.brif(cond, ok_bb, &[], err_bb, &[]);
            } else {
                self.b.jump(ok_bb, &[]);
            }
            for (arm_bb, variant_idx, prefix, payload_ty) in [(ok_bb, ok_v, "Ok(", ok_ty), (err_bb, err_v, "Err(", err_payload_ty)] {
                self.b.switch_to_block(arm_bb);
                let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, prefix, ret_ty)?;
                let open_p = self.spill(r_open, ret_ty)?;
                let err_open = self.b.create_block();
                let body_bb = self.b.create_block();
                if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
                    self.b.brif(cond, err_open, &[], body_bb, &[]);
                } else {
                    self.b.jump(body_bb, &[]);
                }
                self.b.switch_to_block(err_open);
                if let Some(d) = dest {
                    let ev = self.read(open_p, ret_ty)?;
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(body_bb);
                let fp = self.project_field_any(place, self_ty, variant_idx, 0, expr)?;
                let faddr = self.place_addr(fp, payload_ty, expr)?;
                let payload_ref_ty = self.world.tys.reference(payload_ty, false);
                let r_elem = if let Some(inlined) =
                    self.try_lower_debug_fmt((V::Scalar(faddr), payload_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
                {
                    inlined
                } else {
                    let dargs = self.world.tys.tuple(&[payload_ty]);
                    let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                    self.call_args(&dabi, &[(V::Scalar(faddr), payload_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
                };
                let elem_p = self.spill(r_elem, ret_ty)?;
                let err_elem = self.b.create_block();
                let close_bb = self.b.create_block();
                if let Some(cond) = self.variant_test(elem_p, ret_ty, err_v)? {
                    self.b.brif(cond, err_elem, &[], close_bb, &[]);
                } else {
                    self.b.jump(close_bb, &[]);
                }
                self.b.switch_to_block(err_elem);
                if let Some(d) = dest {
                    let ev = self.read(elem_p, ret_ty)?;
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(close_bb);
                let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ")", ret_ty)?;
                if !self.dead() {
                    if let Some(d) = dest {
                        self.store(d, r_close, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
            }
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if sk == K::Tuple {
            let (lay, ftys) = self.field_layout(self_ty, NONE)?;
            if ftys.iter().any(|&t| matches!(self.world.tys.kind(t), K::Slice | K::Str | K::Dyn)) {
                return Ok(None);
            }
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            if ftys.is_empty() {
                return self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "()", ret_ty).map(Some);
            }
            let addr = self.scalar(recv_val, recv_ty)?;
            let dest = self.dest(ret_ty)?;
            let join = self.b.create_block();

            let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "(", ret_ty)?;
            let open_p = self.spill(r_open, ret_ty)?;
            let err_open = self.b.create_block();
            let mut next_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
                self.b.brif(cond, err_open, &[], next_bb, &[]);
            } else {
                self.b.jump(next_bb, &[]);
            }
            self.b.switch_to_block(err_open);
            if let Some(d) = dest {
                let ev = self.read(open_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);

            for (i, &fty) in ftys.iter().enumerate() {
                self.b.switch_to_block(next_bb);
                if i > 0 {
                    let r_sep = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ", ", ret_ty)?;
                    let sep_p = self.spill(r_sep, ret_ty)?;
                    let err_sep = self.b.create_block();
                    let elem_bb = self.b.create_block();
                    if let Some(cond) = self.variant_test(sep_p, ret_ty, err_v)? {
                        self.b.brif(cond, err_sep, &[], elem_bb, &[]);
                    } else {
                        self.b.jump(elem_bb, &[]);
                    }
                    self.b.switch_to_block(err_sep);
                    if let Some(d) = dest {
                        let ev = self.read(sep_p, ret_ty)?;
                        self.store(d, ev, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(elem_bb);
                }
                let faddr = self.ptr_add(addr, lay.offsets[i]);
                let fref_ty = self.world.tys.reference(fty, false);
                let r_elem = if let Some(inlined) =
                    self.try_lower_debug_fmt((V::Scalar(faddr), fref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
                {
                    inlined
                } else {
                    let dargs = self.world.tys.tuple(&[fty]);
                    let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                    self.call_args(&dabi, &[(V::Scalar(faddr), fref_ty), (fmt_val, fmt_ty)], ret_ty)?
                };
                let elem_p = self.spill(r_elem, ret_ty)?;
                let err_elem = self.b.create_block();
                let after_bb = self.b.create_block();
                if let Some(cond) = self.variant_test(elem_p, ret_ty, err_v)? {
                    self.b.brif(cond, err_elem, &[], after_bb, &[]);
                } else {
                    self.b.jump(after_bb, &[]);
                }
                self.b.switch_to_block(err_elem);
                if let Some(d) = dest {
                    let ev = self.read(elem_p, ret_ty)?;
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                next_bb = after_bb;
            }
            self.b.switch_to_block(next_bb);
            let close_s = if ftys.len() == 1 { ",)" } else { ")" };
            let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, close_s, ret_ty)?;
            if !self.dead() {
                if let Some(d) = dest {
                    self.store(d, r_close, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if sk == K::Str {
            let (sptr, slen) = self.pair(recv_val, recv_ty)?;
            if let Some(&(ws_def, _)) = self.world.ext_methods(self.world.tys.inner(fmt_ty), "write_str", true).first() {
                let str_ref_ty = self.world.tys.reference(Tys::STR, false);
                let ws_args = if let Some(kinds) = self.world.param_kinds(ws_def) {
                    let mut g = Vec::with_capacity(kinds.len());
                    for k in kinds {
                        if k == nanorust_export::schema::PARAM_LIFETIME {
                            g.push(Tys::REGION);
                        }
                    }
                    if g.is_empty() { Tys::UNIT } else { self.world.tys.tuple(&g) }
                } else {
                    Tys::UNIT
                };
                let ws_abi = self.abi_for(ws_def, ws_args, expr)?;
                let q = std::str::from_utf8(&[34u8]).unwrap();
                let _ = self.emit_fmt_write_str(&ws_abi, fmt_val, fmt_ty, q, ret_ty)?;
                let _ = self.call_args(&ws_abi, &[(fmt_val, fmt_ty), (V::Pair(sptr, slen), str_ref_ty)], ret_ty)?;
                return self.emit_fmt_write_str(&ws_abi, fmt_val, fmt_ty, q, ret_ty).map(Some);
            }
        }
        if sk.is_ref() {
            let target_ty = self.world.tys.inner(self_ty);
            let addr = self.scalar(recv_val, recv_ty)?;
            let inner_ref = if matches!(self.lay(self_ty)?.repr, Repr::Pair(_, _)) {
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let m = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                V::Pair(p, m)
            } else {
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                V::Scalar(p)
            };
            if let Some(v) = self.try_lower_debug_fmt((inner_ref, self_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                return Ok(Some(v));
            }
            let dargs = self.world.tys.tuple(&[target_ty]);
            if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(debug_fmt_def, &[target_ty]) {
                let rargs = self.world.tys.tuple(&rlist);
                if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                    let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                    return self.call_args(&dabi, &[(inner_ref, self_ty), (fmt_val, fmt_ty)], ret_ty).map(Some);
                }
            }
        }
        if sk == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(self_ty))
            && let Some(&box_inner) = self.world.tys.args_of(self_ty).first()
        {
            let bk = self.world.tys.kind(box_inner);
            let addr = self.scalar(recv_val, recv_ty)?;
            if bk != K::Dyn && matches!(self.lay(self_ty)?.repr, Repr::Pair(_, _)) {
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                let inner_ref_ty = self.world.tys.reference(box_inner, false);
                if let Some(v) = self.try_lower_debug_fmt((V::Pair(p, l), inner_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                    return Ok(Some(v));
                }
                let dargs = self.world.tys.tuple(&[box_inner]);
                let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                return self
                    .call_args(&dabi, &[(V::Pair(p, l), inner_ref_ty), (fmt_val, fmt_ty)], ret_ty)
                    .map(Some);
            } else if bk != K::Dyn {
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let inner_ref_ty = self.world.tys.reference(box_inner, false);
                if let Some(v) = self.try_lower_debug_fmt((V::Scalar(p), inner_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                    return Ok(Some(v));
                }
                let dargs = self.world.tys.tuple(&[box_inner]);
                let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                return self
                    .call_args(&dabi, &[(V::Scalar(p), inner_ref_ty), (fmt_val, fmt_ty)], ret_ty)
                    .map(Some);
            }
        }
        let seq_info = if sk == K::Array {
            let ptr = self.scalar(recv_val, recv_ty)?;
            let len = self.b.iconst(Type::I64, self.world.tys.b(self_ty) as u128);
            Some((ptr, len, self.world.tys.inner(self_ty)))
        } else if sk == K::Slice {
            match recv_val {
                V::Pair(ptr, len) => Some((ptr, len, self.world.tys.inner(self_ty))),
                _ => None,
            }
        } else if sk == K::Adt
            && self.world.prelude_def("String", true) != Some(self.world.tys.a(self_ty))
            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(self_ty)?
        {
            let addr = self.scalar(recv_val, recv_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            Some((ptr, len, elem_ty))
        } else if sk == K::Adt
            && let Some(vi) = self.vec_into_iter_offsets(self_ty)?
        {
            let addr = self.scalar(recv_val, recv_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
            let pi = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let ei = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let diff = self.b.binary(BinaryOp::Isub, ei, pi);
            let elay = self.lay(vi.elem_ty)?;
            let len = if elay.size <= 1 {
                diff
            } else {
                let es = self.b.iconst(Type::I64, elay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            Some((ptr, len, vi.elem_ty))
        } else {
            None
        };
        let Some((ptr, len, elem_ty)) = seq_info else {
            return Ok(None);
        };
        if matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let elem_lay = self.lay(elem_ty)?;
        let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
        let dest = self.dest(ret_ty)?;
        let join = self.b.create_block();

        let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "[", ret_ty)?;
        let open_p = self.spill(r_open, ret_ty)?;
        let err_open = self.b.create_block();
        let loop_init = self.b.create_block();
        if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
            self.b.brif(cond, err_open, &[], loop_init, &[]);
        } else {
            self.b.jump(loop_init, &[]);
        }
        self.b.switch_to_block(err_open);
        if let Some(d) = dest {
            let ev = self.read(open_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(loop_init);
        let idx_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(idx_var, zero);
        let header = self.b.create_block();
        let body = self.b.create_block();
        let after_loop = self.b.create_block();
        self.b.jump(header, &[]);

        self.b.switch_to_block(header);
        let idx = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, idx, len);
        self.b.brif(more, body, &[], after_loop, &[]);

        self.b.switch_to_block(body);
        let need_sep = self.b.icmp(IntCC::Ne, idx, zero);
        let sep_bb = self.b.create_block();
        let fmt_elem_bb = self.b.create_block();
        self.b.brif(need_sep, sep_bb, &[], fmt_elem_bb, &[]);

        self.b.switch_to_block(sep_bb);
        let r_sep = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ", ", ret_ty)?;
        let sep_p = self.spill(r_sep, ret_ty)?;
        let err_sep = self.b.create_block();
        if let Some(cond) = self.variant_test(sep_p, ret_ty, err_v)? {
            self.b.brif(cond, err_sep, &[], fmt_elem_bb, &[]);
        } else {
            self.b.jump(fmt_elem_bb, &[]);
        }
        self.b.switch_to_block(err_sep);
        if let Some(d) = dest {
            let ev = self.read(sep_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(fmt_elem_bb);
        let elem_addr = if elem_lay.size == 0 {
            ptr
        } else {
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, idx, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            self.b.binary(BinaryOp::Iadd, ptr, off_p)
        };
        let elem_ref_ty = self.world.tys.reference(elem_ty, false);
        let r_elem = if let Some(inlined) =
            self.try_lower_debug_fmt((V::Scalar(elem_addr), elem_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)?
        {
            inlined
        } else {
            let dargs = self.world.tys.tuple(&[elem_ty]);
            let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
            self.call_args(&dabi, &[(V::Scalar(elem_addr), elem_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
        };
        let elem_p = self.spill(r_elem, ret_ty)?;
        let err_elem = self.b.create_block();
        let next_iter = self.b.create_block();
        if let Some(cond) = self.variant_test(elem_p, ret_ty, err_v)? {
            self.b.brif(cond, err_elem, &[], next_iter, &[]);
        } else {
            self.b.jump(next_iter, &[]);
        }
        self.b.switch_to_block(err_elem);
        if let Some(d) = dest {
            let ev = self.read(elem_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(next_iter);
        let one = self.b.iconst(Type::I64, 1);
        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
        self.b.def_var(idx_var, next_idx);
        self.b.jump(header, &[]);

        self.b.switch_to_block(after_loop);
        let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "]", ret_ty)?;
        if !self.dead() {
            if let Some(d) = dest {
                self.store(d, r_close, ret_ty)?;
            }
            self.b.jump(join, &[]);
        }

        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn type_id_u128(&self, ty: Ty) -> (u64, u64) {
        let mut h1: u64 = 0xcbf29ce484222325;
        let mut h2: u64 = 0x84222325cbf29ce4;
        let mut feed = |b: u8| {
            h1 ^= u64::from(b);
            h1 = h1.wrapping_mul(0x100000001b3);
            h2 = h2.wrapping_mul(0x9e3779b97f4a7c15);
            h2 ^= u64::from(b).wrapping_add(0x517cc1b727220a95);
        };
        let mut stack = vec![ty];
        while let Some(t) = stack.pop() {
            let k = self.world.tys.kind(t);
            feed(k as u8);
            match k {
                K::Adt => {
                    let def = self.world.tys.a(t);
                    for b in self.world.path(def).as_bytes() {
                        feed(*b);
                    }
                    feed(0xff);
                    let args = self.world.tys.args_of(t);
                    for &a in args.iter().rev() {
                        if self.world.tys.kind(a) != K::Region {
                            stack.push(a);
                        }
                    }
                }
                K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice => {
                    stack.push(self.world.tys.inner(t));
                }
                K::Array => {
                    for b in self.world.tys.b(t).to_le_bytes() {
                        feed(b);
                    }
                    stack.push(self.world.tys.inner(t));
                }
                K::Tuple | K::FnPtr => {
                    let args = self.world.tys.args_of(t);
                    feed(args.len() as u8);
                    for &a in args.iter().rev() {
                        stack.push(a);
                    }
                }
                _ => {
                    for b in self.world.tys.a(t).to_le_bytes() {
                        feed(b);
                    }
                    for b in self.world.tys.b(t).to_le_bytes() {
                        feed(b);
                    }
                }
            }
        }
        (h1, h2)
    }

    pub(super) fn ensure_any_type_id_fn(&mut self, concrete_ty: Ty) -> FuncId {
        let (lo, hi) = self.type_id_u128(concrete_ty);
        let sig = Signature::new(&[Type::Ptr], &[Type::Ptr, Type::Ptr]);
        let name = format!("__front_type_id_{lo:016x}_{hi:016x}");
        let fid = self
            .ctx
            .get_or_declare_func(self.module, &name, sig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(fid).body.is_none() {
            let mut fb = nanorust_ir::FunctionBuilder::new(&sig);
            let lop = fb.iconst(Type::Ptr, lo as u128);
            let hip = fb.iconst(Type::Ptr, hi as u128);
            fb.ret(&[lop, hip]);
            self.module.funcs[fid].body = Some(fb.finish());
        }
        fid
    }

    fn try_lower_cstring_new(&mut self, (arg_val, arg_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let res_def = self.world.tys.a(ret_ty);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };

        let (src_ptr, src_len, owned_buf) = if self.world.tys.kind(arg_ty).is_ref() {
            let inner = self.world.tys.inner(arg_ty);
            if let Some((p, l, elem)) = self.extract_slice_pair(arg_val, arg_ty, inner)?
                && elem == Tys::U8
            {
                (p, l, None)
            } else {
                return Ok(None);
            }
        } else if let Some((ptr_off, cap_off, len_off, elem)) = self.vec_field_offsets(arg_ty)?
            && elem == Tys::U8
        {
            let vp = self.spill(arg_val, arg_ty)?;
            let va = self.place_addr(vp, arg_ty, expr)?;
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), va, ptr_off as i32);
            let c = self.b.load(Type::I64, MemFlags::aligned(8), va, cap_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), va, len_off as i32);
            (p, l, Some((p, c, l)))
        } else if self.world.tys.kind(arg_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(arg_ty)) == "alloc::string::String"
            && let Some((v_off, v_ty)) = self.adt_field_by_name(arg_ty, "vec")?
            && let Some((ptr_off, cap_off, len_off, elem)) = self.vec_field_offsets(v_ty)?
            && elem == Tys::U8
        {
            let sp = self.spill(arg_val, arg_ty)?;
            let sa = self.place_addr(sp, arg_ty, expr)?;
            let va = self.ptr_add(sa, v_off);
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), va, ptr_off as i32);
            let c = self.b.load(Type::I64, MemFlags::aligned(8), va, cap_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), va, len_off as i32);
            (p, l, Some((p, c, l)))
        } else {
            return Ok(None);
        };

        let memchr_sig = Signature::new(&[Type::Ptr, Type::I32, Type::I64], &[Type::Ptr]);
        let memchr_fn = self
            .ctx
            .get_or_declare_func(self.module, "memchr", memchr_sig, Linkage::Import, Visibility::Default);
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);

        let dest = self.dest(ret_ty)?;
        let hit_var = self.b.declare_var(Type::Ptr);
        self.b.def_var(hit_var, null_p);
        let has_bytes = self.b.icmp(IntCC::Ne, src_len, zero64);
        let scan_bb = self.b.create_block();
        let check_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let ok_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(has_bytes, scan_bb, &[], check_bb, &[]);

        self.b.switch_to_block(scan_bb);
        let hit = self.b.call(memchr_fn, &[src_ptr, zero32, src_len], &[Type::Ptr])[0];
        self.b.def_var(hit_var, hit);
        self.b.jump(check_bb, &[]);

        self.b.switch_to_block(check_bb);
        let hv = self.b.use_var(hit_var);
        let found_nul = self.b.icmp(IntCC::Ne, hv, null_p);
        self.b.brif(found_nul, err_bb, &[], ok_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let total = self.b.binary(BinaryOp::Iadd, src_len, one64);
        let buf = self.b.call(alloc_fn, &[total, one64], &[Type::Ptr])[0];
        let cp_bb = self.b.create_block();
        let after_cp = self.b.create_block();
        self.b.brif(has_bytes, cp_bb, &[], after_cp, &[]);
        self.b.switch_to_block(cp_bb);
        self.b.memcpy(buf, src_ptr, src_len);
        self.b.jump(after_cp, &[]);
        self.b.switch_to_block(after_cp);
        let slen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_len);
        let nul_dst = self.b.binary(BinaryOp::Iadd, buf, slen_p);
        self.b.store(MemFlags::aligned(1), zero8, nul_dst, 0);
        if let Some((op, oc, _)) = owned_buf {
            let has_cap = self.b.icmp(IntCC::Ne, oc, zero64);
            let f_bb = self.b.create_block();
            let af_bb = self.b.create_block();
            self.b.brif(has_cap, f_bb, &[], af_bb, &[]);
            self.b.switch_to_block(f_bb);
            self.b.call(dealloc_fn, &[op, oc, one64], &[]);
            self.b.jump(af_bb, &[]);
            self.b.switch_to_block(af_bb);
        }
        let cstr_val = V::Pair(buf, total);
        let ov = self.construct(ret_ty, ok_v, &[cstr_val])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let hi_i = self.b.cast(CastOp::Bitcast, Type::I64, hv);
        let sp_i = self.b.cast(CastOp::Bitcast, Type::I64, src_ptr);
        let nul_pos = self.b.binary(BinaryOp::Isub, hi_i, sp_i);
        let (el, eftys) = self.field_layout(err_ty, NONE)?;
        let err_lay = self.lay(err_ty)?;
        let err_slot = self.slot(err_lay.size.max(1), err_lay.align.max(1))?;
        let (vec_p, vec_c, vec_l) = if let Some((op, oc, ol)) = owned_buf {
            (op, oc, ol)
        } else {
            let eb = self.b.call(alloc_fn, &[src_len, one64], &[Type::Ptr])[0];
            self.b.memcpy(eb, src_ptr, src_len);
            (eb, src_len, src_len)
        };
        if eftys.len() == 2
            && let Some((vpo, vco, vlo, _)) = self.vec_field_offsets(eftys[1])?
        {
            self.b.store(MemFlags::aligned(8), nul_pos, err_slot, el.offsets[0] as i32);
            let vp_base = self.ptr_add(err_slot, el.offsets[1]);
            self.b.store(MemFlags::aligned(8), vec_p, vp_base, vpo as i32);
            self.b.store(MemFlags::aligned(8), vec_c, vp_base, vco as i32);
            self.b.store(MemFlags::aligned(8), vec_l, vp_base, vlo as i32);
        }
        let err_val = self.canonical_owned(err_slot, err_ty)?;
        let ev = self.construct(ret_ty, err_v, &[err_val])?;
        if let Some(d) = dest {
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_into_box_dyn_error(&mut self, val: V, src_ty: Ty, _dst_ty: Ty, box_inner: Ty, expr: u32) -> R<Option<V>> {
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let (concrete_val, concrete_ty) = if self.world.tys.kind(src_ty).is_ref() && self.world.tys.inner(src_ty) == Tys::STR {
            let Some(str_def) = self.world.prelude_def("String", true) else {
                return Ok(None);
            };
            let str_ty = self.world.tys.adt(str_def, &[]);
            let (ptr, len) = self.pair(val, src_ty)?;
            let Some(sv) = self.alloc_vec_from_slice(ptr, len, str_ty, expr)? else {
                return Ok(None);
            };
            (sv, str_ty)
        } else {
            (val, src_ty)
        };
        let lay = self.lay(concrete_ty)?;
        let data_ptr = if lay.size == 0 {
            self.b.iconst(Type::Ptr, lay.align.max(1) as u128)
        } else {
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            let al = self.b.iconst(Type::I64, lay.align.max(1) as u128);
            let buf = self.b.call(alloc_fn, &[sz, al], &[Type::Ptr])[0];
            self.store(Place::Mem(buf, None), concrete_val, concrete_ty)?;
            buf
        };
        let dyn_id = self.world.tys.a(box_inner);
        let Some(vtable_id) = self.ensure_dyn_error_vtable(concrete_ty, dyn_id, expr)? else {
            return Ok(None);
        };
        let vtable_ptr = self.b.data_addr(vtable_id, 0);
        Ok(Some(V::Pair(data_ptr, vtable_ptr)))
    }

    fn ensure_dyn_error_vtable(&mut self, concrete_ty: Ty, dyn_id: u32, expr: u32) -> R<Option<nanorust_ir::DataId>> {
        let key = (concrete_ty, dyn_id);
        if let Some(&id) = self.ctx.vtables.get(&key) {
            return Ok(Some(id));
        }
        let lay = self.lay(concrete_ty)?;
        let mut relocs: Vec<nanorust_ir::Reloc> = Vec::new();
        if self.needs_drop(concrete_ty)? {
            let drop_sig = Signature::new(&[Type::Ptr], &[]);
            let drop_name = format!("__front_vtable_drop_{:016x}", self.stable_ty_hash(concrete_ty));
            let drop_id = self
                .ctx
                .get_or_declare_func(self.module, &drop_name, drop_sig.clone(), Linkage::Local, Visibility::Default);
            if self.module.func(drop_id).body.is_none() {
                let dabi = std::rc::Rc::new(crate::lower::FnAbi {
                    can_unwind: false,
                    func: drop_id,
                    args: vec![crate::world::Pass::Direct],
                    ret: crate::world::Pass::Ignore,
                    sig: drop_sig.clone(),
                    arg_casts: Vec::new(),
                    ret_cast: Vec::new(),
                });
                let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, dabi, Vec::new())?;
                child.ret_ty = Tys::UNIT;
                let entry = child.b.entry_block();
                let ptr = child.b.block_params(entry)[0];
                child.drop_glue(ptr, concrete_ty, None)?;
                if !child.dead() {
                    child.b.ret(&[]);
                }
                let finished = child.b.finish();
                self.module.funcs[drop_id].body = Some(finished);
            }
            relocs.push(nanorust_ir::Reloc {
                offset: 0,
                target: nanorust_ir::SymbolRef::Func(drop_id),
                addend: 0,
            });
        }
        let disp_fn = self.ensure_dyn_error_fmt_thunk(concrete_ty, false, expr)?;
        let dbg_fn = self.ensure_dyn_error_fmt_thunk(concrete_ty, true, expr)?.or(disp_fn);
        if let Some(fid) = dbg_fn {
            relocs.push(nanorust_ir::Reloc {
                offset: 24,
                target: nanorust_ir::SymbolRef::Func(fid),
                addend: 0,
            });
        }
        if let Some(fid) = disp_fn {
            relocs.push(nanorust_ir::Reloc {
                offset: 32,
                target: nanorust_ir::SymbolRef::Func(fid),
                addend: 0,
            });
        }
        let mut bytes = vec![0u8; 40];
        bytes[8..16].copy_from_slice(&lay.size.to_le_bytes());
        bytes[16..24].copy_from_slice(&(lay.align as u64).to_le_bytes());
        let name = format!(
            "__front_err_vtable_{:016x}_{:016x}",
            self.stable_ty_hash(concrete_ty),
            self.stable_dyn_hash(dyn_id)
        );
        let data_id = self.module.declare_data(nanorust_ir::Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            mutable: false,
            tls: false,
            align: 8,
            section: None,
            init: Some(nanorust_ir::DataInit::Bytes { bytes, relocs }),
        });
        self.ctx.vtables.insert(key, data_id);
        Ok(Some(data_id))
    }

    fn ensure_dyn_error_fmt_thunk(&mut self, concrete_ty: Ty, is_debug: bool, expr: u32) -> R<Option<nanorust_ir::FuncId>> {
        let trait_path = if is_debug { "core::fmt::Debug" } else { "core::fmt::Display" };
        let Some(trait_def) = self.world.path_def(trait_path) else {
            return Ok(None);
        };
        let Some(fmt_def) = self.world.trait_method(trait_def, "fmt") else {
            return Ok(None);
        };
        let Some(fmt_adt) = self.world.path_def("core::fmt::Formatter") else {
            return Ok(None);
        };
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let Some(err_def) = self.world.path_def("core::fmt::Error") else {
            return Ok(None);
        };
        let fmt_adt_ty = self.world.tys.adt(fmt_adt, &[]);
        let fmt_ty = self.world.tys.reference(fmt_adt_ty, true);
        let err_adt_ty = self.world.tys.adt(err_def, &[]);
        let ret_ty = self.world.tys.adt(res_def, &[Tys::UNIT, err_adt_ty]);
        let recv_ty = self.world.tys.reference(concrete_ty, false);
        let ret_lay = self.lay(ret_ty)?;
        let ret_ir = if ret_lay.size <= 1 { Type::I8 } else { Type::I64 };
        let sig = Signature::new(&[Type::Ptr, Type::Ptr], &[ret_ir]);
        let name = format!(
            "__front_err_{}_{:016x}",
            if is_debug { "dbg" } else { "disp" },
            self.stable_ty_hash(concrete_ty)
        );
        let fid = self
            .ctx
            .get_or_declare_func(self.module, &name, sig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(fid).body.is_some() {
            return Ok(Some(fid));
        }
        let abi = std::rc::Rc::new(crate::lower::FnAbi {
            can_unwind: false,
            func: fid,
            args: vec![crate::world::Pass::Direct, crate::world::Pass::Direct],
            ret: crate::world::Pass::Direct,
            sig: sig.clone(),
            arg_casts: Vec::new(),
            ret_cast: Vec::new(),
        });
        let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, abi, Vec::new())?;
        child.ret_ty = ret_ty;
        let entry = child.b.entry_block();
        let ps = child.b.block_params(entry).to_vec();
        let (data_ptr, fmt_ptr) = (ps[0], ps[1]);
        let call_res: R<Option<V>> = (|| {
            if !is_debug
                && child.world.tys.kind(concrete_ty) == K::Adt
                && child.world.prelude_def("String", true) == Some(child.world.tys.a(concrete_ty))
                && let Some((ptr_off, _, len_off, _)) = child.vec_field_offsets(concrete_ty)?
                && let Some(&(ws_def, _)) = child.world.ext_methods(child.world.tys.inner(fmt_ty), "write_str", true).first()
            {
                let dptr = child.b.load(Type::Ptr, MemFlags::aligned(8), data_ptr, ptr_off as i32);
                let dlen = child.b.load(Type::I64, MemFlags::aligned(8), data_ptr, len_off as i32);
                let str_ref_ty = child.world.tys.reference(Tys::STR, false);
                let ws_args = if let Some(kinds) = child.world.param_kinds(ws_def) {
                    let mut g = Vec::with_capacity(kinds.len());
                    for k in kinds {
                        if k == nanorust_export::schema::PARAM_LIFETIME {
                            g.push(Tys::REGION);
                        }
                    }
                    if g.is_empty() { Tys::UNIT } else { child.world.tys.tuple(&g) }
                } else {
                    Tys::UNIT
                };
                let ws_abi = child.abi_for(ws_def, ws_args, expr)?;
                let rv = child.call_args(&ws_abi, &[(V::Scalar(fmt_ptr), fmt_ty), (V::Pair(dptr, dlen), str_ref_ty)], ret_ty)?;
                return Ok(Some(rv));
            }
            if is_debug
                && let Some(rv) =
                    child.try_lower_debug_fmt((V::Scalar(data_ptr), recv_ty), (V::Scalar(fmt_ptr), fmt_ty), ret_ty, 0, expr)?
            {
                return Ok(Some(rv));
            }
            if let Some((impl_fn, rlist)) = child.world.resolve_trait_call(fmt_def, &[concrete_ty]) {
                let rargs = child.world.tys.tuple(&rlist);
                if !child.world.ext.def_src.contains_key(&impl_fn) || child.world.ext_mono(impl_fn, rargs).is_some() {
                    let cabi = child.abi_for(impl_fn, rargs, expr)?;
                    let rv = child.call_args(&cabi, &[(V::Scalar(data_ptr), recv_ty), (V::Scalar(fmt_ptr), fmt_ty)], ret_ty)?;
                    return Ok(Some(rv));
                }
            }
            Ok(None)
        })();
        match call_res? {
            Some(rv) => {
                if !child.dead() {
                    let sv = child.scalar(rv, ret_ty)?;
                    let sv_cast = if child.b.body.value_type(sv) == ret_ir {
                        sv
                    } else {
                        child.b.cast(CastOp::Zext, ret_ir, sv)
                    };
                    child.b.ret(&[sv_cast]);
                }
                let finished = child.b.finish();
                self.module.funcs[fid].body = Some(finished);
                Ok(Some(fid))
            }
            None => Ok(None),
        }
    }

    pub(super) fn try_lower_box_dyn_error_fmt(
        &mut self,
        def: u32,
        (recv_val, recv_ty): (V, Ty),
        (fmt_val, fmt_ty): (V, Ty),
        ret_ty: Ty,
        _expr: u32,
    ) -> R<Option<V>> {
        let p = self.world.path_small(def);
        let is_debug = if p == "core::fmt::Debug::fmt" {
            true
        } else if p == "core::fmt::Display::fmt" {
            false
        } else {
            return Ok(None);
        };
        let self_ty = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(self_ty) != K::Adt || self.world.lang_def("owned_box") != Some(self.world.tys.a(self_ty)) {
            return Ok(None);
        }
        let Some(&box_inner) = self.world.tys.args_of(self_ty).first() else {
            return Ok(None);
        };
        if self.world.tys.kind(box_inner) != K::Dyn {
            return Ok(None);
        }
        let Some((principal, _)) = self.world.dyn_principal_trait(self.world.tys.a(box_inner)) else {
            return Ok(None);
        };
        if self.world.exported || self.world.path_small(principal) != "core::error::Error" {
            return Ok(None);
        }
        let addr = self.scalar(recv_val, recv_ty)?;
        let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let vtable_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
        let slot_off = if is_debug { 24 } else { 32 };
        let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, slot_off);
        let fmt_ptr = self.scalar(fmt_val, fmt_ty)?;
        let ret_lay = self.lay(ret_ty)?;
        let ret_ir = if ret_lay.size <= 1 { Type::I8 } else { Type::I64 };
        let sig = Signature::new(&[Type::Ptr, Type::Ptr], &[ret_ir]);
        let sig_id = self.module.add_sig(sig);
        let res = self.b.call_indirect(sig_id, fn_ptr, &[data_ptr, fmt_ptr], &[ret_ir])[0];
        Ok(Some(V::Scalar(res)))
    }
}
