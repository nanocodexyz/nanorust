use super::stdlib::DropState;
use super::{Lower, Place, V};
use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, NONE};
use crate::{Error, R};
use nanorust_ir::{
    BinaryOp, CastOp, Data, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Reloc, Signature, SymbolRef, Type, Value,
    Visibility,
};

pub(super) struct DrainOffsets {
    pub(super) tail_start_off: u64,
    pub(super) tail_len_off: u64,
    pub(super) iter_off: u64,
    pub(super) vec_off: u64,
    pub(super) iter_ty: Ty,
    pub(super) vec_ty: Ty,
    pub(super) elem_ty: Ty,
}

pub(super) struct MapIterOffsets {
    pub(super) iter_off: u64,
    pub(super) f_off: u64,
    pub(super) iter_ty: Ty,
    pub(super) f_ty: Ty,
}

pub(super) struct OnceIterOffsets {
    pub(super) inner_off: u64,
    pub(super) inner_ty: Ty,
    pub(super) elem_ty: Ty,
}

#[allow(clippy::too_many_arguments)]
fn emit_byte_vec_grow_tb(
    tb: &mut FunctionBuilder,
    addr: Value,
    ptr_off: u64,
    cap_off: u64,
    len_off: u64,
    additional: Value,
    alloc_fn: FuncId,
    realloc_fn: FuncId,
) {
    let len = tb.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
    let cap = tb.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
    let needed = tb.binary(BinaryOp::Iadd, len, additional);
    let fits = tb.icmp(IntCC::Ule, needed, cap);
    let grow_bb = tb.create_block();
    let done_bb = tb.create_block();
    tb.brif(fits, done_bb, &[], grow_bb, &[]);
    tb.switch_to_block(grow_bb);
    tb.set_cold(grow_bb);
    let one = tb.iconst(Type::I64, 1);
    let doubled = tb.binary(BinaryOp::Ishl, cap, one);
    let use_doubled = tb.icmp(IntCC::Ugt, doubled, needed);
    let cand = tb.select(use_doubled, doubled, needed);
    let min_cap = tb.iconst(Type::I64, 8);
    let below_min = tb.icmp(IntCC::Ult, cand, min_cap);
    let new_cap = tb.select(below_min, min_cap, cand);
    let align = tb.iconst(Type::I64, 1);
    let zero = tb.iconst(Type::I64, 0);
    let is_zero = tb.icmp(IntCC::Eq, cap, zero);
    let alloc_bb = tb.create_block();
    let realloc_bb = tb.create_block();
    let store_bb = tb.create_block();
    let new_ptr_var = tb.declare_var(Type::Ptr);
    tb.brif(is_zero, alloc_bb, &[], realloc_bb, &[]);
    tb.switch_to_block(alloc_bb);
    let fresh = tb.call(alloc_fn, &[new_cap, align], &[Type::Ptr])[0];
    tb.def_var(new_ptr_var, fresh);
    tb.jump(store_bb, &[]);
    tb.switch_to_block(realloc_bb);
    let old_ptr = tb.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
    let grown = tb.call(realloc_fn, &[old_ptr, cap, align, new_cap], &[Type::Ptr])[0];
    tb.def_var(new_ptr_var, grown);
    tb.jump(store_bb, &[]);
    tb.switch_to_block(store_bb);
    let final_ptr = tb.use_var(new_ptr_var);
    tb.store(MemFlags::aligned(8), final_ptr, addr, ptr_off as i32);
    tb.store(MemFlags::aligned(8), new_cap, addr, cap_off as i32);
    tb.jump(done_bb, &[]);
    tb.switch_to_block(done_bb);
}

impl<'a> Lower<'a> {
    pub(super) fn drain_iter_offsets(&mut self, ty: Ty) -> R<Option<DrainOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path(adt);
        if p != "alloc::vec::drain::Drain" && p != "alloc::vec::Drain" {
            return Ok(None);
        }
        let Some((tail_start_off, _)) = self.adt_field_by_name(ty, "tail_start")? else {
            return Ok(None);
        };
        let Some((tail_len_off, _)) = self.adt_field_by_name(ty, "tail_len")? else {
            return Ok(None);
        };
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((vec_off, vec_nn_ty)) = self.adt_field_by_name(ty, "vec")? else {
            return Ok(None);
        };
        let Some((_, _, elem_ty, _)) = self.slice_iter_offsets(iter_ty)? else {
            return Ok(None);
        };
        if self.world.tys.kind(vec_nn_ty) != K::Adt || self.world.tys.args_of(vec_nn_ty).is_empty() {
            return Ok(None);
        }
        let vec_ty = self.world.tys.arg(vec_nn_ty, 0);
        if self.vec_field_offsets(vec_ty)?.is_none() {
            return Ok(None);
        }
        Ok(Some(DrainOffsets {
            tail_start_off,
            tail_len_off,
            iter_off,
            vec_off,
            iter_ty,
            vec_ty,
            elem_ty,
        }))
    }

    pub(super) fn map_iter_offsets(&mut self, ty: Ty) -> R<Option<MapIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path(adt);
        if p != "core::iter::adapters::map::Map" && p != "core::iter::Map" {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((f_off, f_ty)) = self.adt_field_by_name(ty, "f")? else {
            return Ok(None);
        };
        Ok(Some(MapIterOffsets {
            iter_off,
            f_off,
            iter_ty,
            f_ty,
        }))
    }

    pub(super) fn once_iter_offsets(&mut self, ty: Ty) -> R<Option<OnceIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path(adt);
        if p != "core::iter::sources::once::Once" && p != "core::iter::Once" {
            return Ok(None);
        }
        let Some((inner_off, inner_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some(oi) = self.option_into_iter_offsets(inner_ty)? else {
            return Ok(None);
        };
        Ok(Some(OnceIterOffsets {
            inner_off,
            inner_ty,
            elem_ty: oi.elem_ty,
        }))
    }

    fn callable_unary_ret_ty(&mut self, f_ty: Ty) -> Option<Ty> {
        match self.world.tys.kind(f_ty) {
            K::Closure => {
                let id = self.world.tys.a(f_ty) as usize;
                if self.world.closures[id].params.len() == 1 {
                    let cargs = self.world.tys.args_small(f_ty);
                    let raw_ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                    Some(self.world.normalize_deep(raw_ret))
                } else {
                    None
                }
            }
            K::FnPtr => {
                let args = self.world.tys.args_of(f_ty);
                if args.len() == 2 { Some(args[1]) } else { None }
            }
            K::FnDef => {
                let fdef = self.world.tys.a(f_ty);
                let fargs = self.world.tys.args_small(f_ty);
                match self.world.def_kind[fdef as usize] {
                    DefKind::Fn => {
                        let raw_sig = if self.world.ext.def_src.contains_key(&fdef) {
                            self.world.ext_def_ty(fdef)
                        } else {
                            self.world.def_ty[fdef as usize]
                        };
                        if raw_sig.is_none() || raw_sig == Tys::ERROR {
                            return None;
                        }
                        let sig = self.world.subst_ty(raw_sig, &fargs);
                        let sig = self.world.normalize_deep(sig);
                        let parts = self.world.tys.args_small(sig);
                        if parts.len() == 2 { Some(parts[1]) } else { None }
                    }
                    DefKind::Variant => {
                        let adt_def = self.world.def_parent[fdef as usize];
                        self.world.load_adt(adt_def);
                        if self.world.def_fields[fdef as usize].len() == 1 {
                            Some(self.world.tys.adt(adt_def, &fargs))
                        } else {
                            None
                        }
                    }
                    DefKind::Struct => {
                        self.world.load_adt(fdef);
                        if self.world.def_fields[fdef as usize].len() == 1 {
                            Some(self.world.tys.adt(fdef, &fargs))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn iter_item_ty_extra(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some(d) = self.drain_iter_offsets(ty)? {
            return Ok(Some(d.elem_ty));
        }
        if let Some(o) = self.once_iter_offsets(ty)? {
            return Ok(Some(o.elem_ty));
        }
        if let Some(m) = self.map_iter_offsets(ty)?
            && self.iter_item_ty(m.iter_ty)?.is_some()
            && let Some(out_ty) = self.callable_unary_ret_ty(m.f_ty)
        {
            return Ok(Some(out_ty));
        }
        Ok(None)
    }

    pub(super) fn emit_iter_next_extra(
        &mut self,
        iter_addr: Value,
        iter_ty: Ty,
        ret_ty: Ty,
        some_v: u32,
        none_v: u32,
        expr: u32,
    ) -> R<Option<V>> {
        let opt_def = self.world.tys.a(ret_ty);
        if let Some(o) = self.once_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, o.inner_off);
            return self.emit_iter_next(inner_addr, o.inner_ty, ret_ty, expr);
        }
        if let Some(d) = self.drain_iter_offsets(iter_ty)? {
            let ref_ty = self.world.tys.reference(d.elem_ty, false);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[ref_ty]);
            let inner_addr = self.ptr_add(iter_addr, d.iter_off);
            if let Some(inner_opt) = self.emit_iter_next(inner_addr, d.iter_ty, inner_opt_ty, expr)? {
                let inner_place = self.spill(inner_opt, inner_opt_ty)?;
                if let Some(is_some) = self.variant_test(inner_place, inner_opt_ty, some_v)? {
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_some, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let ptr_p = self.project_field_any(inner_place, inner_opt_ty, some_v, 0, expr)?;
                    let ptr_v = self.read(ptr_p, ref_ty)?;
                    let elem_ptr = self.scalar(ptr_v, ref_ty)?;
                    let elem_v = self.read(Place::Mem(elem_ptr, None), d.elem_ty)?;
                    let sval = self.construct(ret_ty, some_v, &[elem_v])?;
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
            return Ok(None);
        }
        if let Some(m) = self.map_iter_offsets(iter_ty)?
            && let Some(inner_item_ty) = self.iter_item_ty(m.iter_ty)?
            && let Some(out_ty) = self.callable_unary_ret_ty(m.f_ty)
            && self.world.tys.args_of(ret_ty) == [out_ty]
        {
            let inner_opt_ty = self.world.tys.adt(opt_def, &[inner_item_ty]);
            let inner_addr = self.ptr_add(iter_addr, m.iter_off);
            if let Some(inner_opt) = self.emit_iter_next(inner_addr, m.iter_ty, inner_opt_ty, expr)? {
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
                    let f_addr = self.ptr_add(iter_addr, m.f_off);
                    let mapped = match self.world.tys.kind(m.f_ty) {
                        K::Closure => self.call_closure_place(Place::Mem(f_addr, None), m.f_ty, &[(item_v, inner_item_ty)], expr)?,
                        K::FnPtr => {
                            let fv = self.read(Place::Mem(f_addr, None), m.f_ty)?;
                            self.call_fn_ptr_values(fv, m.f_ty, &[(item_v, inner_item_ty)], out_ty, expr)?
                        }
                        K::FnDef => {
                            let fdef = self.world.tys.a(m.f_ty);
                            let fargs = self.world.tys.args_small(m.f_ty);
                            match self.world.def_kind[fdef as usize] {
                                DefKind::Fn => {
                                    if let Some(v) = self.try_lower_std_call(fdef, &[(item_v, inner_item_ty)], out_ty, expr)? {
                                        v
                                    } else {
                                        let fargs_ty = self.world.tys.tuple(&fargs);
                                        let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                        self.call_args(&abi, &[(item_v, inner_item_ty)], out_ty)?
                                    }
                                }
                                DefKind::Variant => self.construct(out_ty, fdef, &[item_v])?,
                                DefKind::Struct => self.construct(out_ty, NONE, &[item_v])?,
                                _ => V::Zst,
                            }
                        }
                        _ => V::Zst,
                    };
                    if !self.dead() {
                        let sval = self.construct(ret_ty, some_v, &[mapped])?;
                        if let Some(dst) = dest {
                            self.store(dst, sval, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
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
        Ok(None)
    }

    pub(super) fn try_drop_iter_adt(&mut self, addr: Value, ty: Ty, _def: u32, state: &mut DropState) -> R<bool> {
        if let Some(d) = self.drain_iter_offsets(ty)? {
            let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(d.vec_ty)? else {
                return Ok(false);
            };
            let Some((s_ptr_off, s_end_off, _, _)) = self.slice_iter_offsets(d.iter_ty)? else {
                return Ok(false);
            };
            let elem_lay = self.lay(elem_ty)?;
            if self.needs_drop(elem_ty)? {
                let iter_addr = self.ptr_add(addr, d.iter_off);
                let cur_init = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, s_ptr_off as i32);
                let end_val = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, s_end_off as i32);
                let head = self.b.create_block();
                let body = self.b.create_block();
                let after = self.b.create_block();
                if elem_lay.size == 0 {
                    let rem_var = self.b.declare_var(Type::I64);
                    let rem_init = self.b.cast(CastOp::Bitcast, Type::I64, end_val);
                    self.b.def_var(rem_var, rem_init);
                    self.b.jump(head, &[]);
                    self.b.switch_to_block(head);
                    let rem = self.b.use_var(rem_var);
                    let zero = self.b.iconst(Type::I64, 0);
                    let more = self.b.icmp(IntCC::Ne, rem, zero);
                    self.b.brif(more, body, &[], after, &[]);
                    self.b.switch_to_block(body);
                    let one = self.b.iconst(Type::I64, 1);
                    let next = self.b.binary(BinaryOp::Isub, rem, one);
                    self.b.def_var(rem_var, next);
                    state.depth += 1;
                    self.drop_glue_depth(cur_init, elem_ty, state)?;
                    state.depth -= 1;
                    if !self.dead() {
                        self.b.jump(head, &[]);
                    }
                } else {
                    let cur_var = self.b.declare_var(Type::Ptr);
                    self.b.def_var(cur_var, cur_init);
                    self.b.jump(head, &[]);
                    self.b.switch_to_block(head);
                    let cur = self.b.use_var(cur_var);
                    let more = self.b.icmp(IntCC::Ne, cur, end_val);
                    self.b.brif(more, body, &[], after, &[]);
                    self.b.switch_to_block(body);
                    let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                    let next = self.b.binary(BinaryOp::Iadd, cur, step);
                    self.b.def_var(cur_var, next);
                    state.depth += 1;
                    self.drop_glue_depth(cur, elem_ty, state)?;
                    state.depth -= 1;
                    if !self.dead() {
                        self.b.jump(head, &[]);
                    }
                }
                self.b.switch_to_block(after);
            }
            let vec_addr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, d.vec_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
            let tail_start = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.tail_start_off as i32);
            let tail_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.tail_len_off as i32);
            if elem_lay.size > 0 {
                let zero = self.b.iconst(Type::I64, 0);
                let has_tail = self.b.icmp(IntCC::Ne, tail_len, zero);
                let diff_pos = self.b.icmp(IntCC::Ne, start, tail_start);
                let need_mv = self.b.binary(BinaryOp::Band, has_tail, diff_pos);
                let mv_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(need_mv, mv_bb, &[], done_bb, &[]);
                self.b.switch_to_block(mv_bb);
                let vec_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let dst_off = self.b.binary(BinaryOp::Imul, start, es);
                let dst_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                let dst_ptr = self.b.binary(BinaryOp::Iadd, vec_ptr, dst_p);
                let src_off = self.b.binary(BinaryOp::Imul, tail_start, es);
                let src_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_off);
                let src_ptr = self.b.binary(BinaryOp::Iadd, vec_ptr, src_p);
                let bytes = self.b.binary(BinaryOp::Imul, tail_len, es);
                let memmove = self.ctx.get_or_declare_func(
                    self.module,
                    "memmove",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                    Linkage::Import,
                    Visibility::Default,
                );
                self.b.call(memmove, &[dst_ptr, src_ptr, bytes], &[Type::Ptr]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            let new_len = self.b.binary(BinaryOp::Iadd, start, tail_len);
            self.b.store(MemFlags::aligned(8), new_len, vec_addr, len_off as i32);
            return Ok(true);
        }
        Ok(false)
    }

    fn unpack_usize_range(&mut self, idx_val: V, idx_ty: Ty, len: Value, expr: u32) -> R<Option<(Value, Value, Value)>> {
        if self.world.tys.kind(idx_ty) != K::Adt {
            return Ok(None);
        }
        let idef = self.world.tys.a(idx_ty);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        if self.world.lang_def("RangeFull") == Some(idef) {
            return Ok(Some((zero64, len, self.b.iconst(Type::I8, 1))));
        }
        if self.world.lang_def("Range") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            return Ok(Some((s, e, self.b.iconst(Type::I8, 1))));
        }
        if self.world.lang_def("RangeFrom") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            return Ok(Some((s, len, self.b.iconst(Type::I8, 1))));
        }
        if self.world.lang_def("RangeTo") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let e = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            return Ok(Some((zero64, e, self.b.iconst(Type::I8, 1))));
        }
        if self.world.lang_def("RangeToInclusive") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let e_inc = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            let max_u64 = self.b.iconst(Type::I64, u64::MAX as u128);
            let not_max = self.b.icmp(IntCC::Ne, e_inc, max_u64);
            let e = self.b.binary(BinaryOp::Iadd, e_inc, one64);
            return Ok(Some((zero64, e, not_max)));
        }
        if self.world.lang_def("RangeInclusive") == Some(idef) && self.world.tys.args_of(idx_ty) == [Tys::USIZE] {
            let Some((s_off, _)) = self.adt_field_by_name(idx_ty, "start")? else {
                return Ok(None);
            };
            let Some((e_off, _)) = self.adt_field_by_name(idx_ty, "end")? else {
                return Ok(None);
            };
            let Some((ex_off, _)) = self.adt_field_by_name(idx_ty, "exhausted")? else {
                return Ok(None);
            };
            let p = self.spill(idx_val, idx_ty)?;
            let a = self.place_addr(p, idx_ty, expr)?;
            let s = self.b.load(Type::I64, MemFlags::aligned(8), a, s_off as i32);
            let e_inc = self.b.load(Type::I64, MemFlags::aligned(8), a, e_off as i32);
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), a, ex_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            let max_u64 = self.b.iconst(Type::I64, u64::MAX as u128);
            let not_max = self.b.icmp(IntCC::Ne, e_inc, max_u64);
            let ok0 = self.b.binary(BinaryOp::Band, not_ex, not_max);
            let e = self.b.binary(BinaryOp::Iadd, e_inc, one64);
            return Ok(Some((s, e, ok0)));
        }
        Ok(None)
    }

    fn can_inline_cmp_ty(&mut self, ty: Ty) -> R<bool> {
        let k = self.world.tys.kind(ty);
        if (k.is_int() && !matches!(k, K::I128 | K::U128)) || matches!(k, K::Bool | K::Char) {
            return Ok(true);
        }
        if k == K::Tuple {
            let (_, ftys) = self.field_layout(ty, NONE)?;
            for fty in ftys {
                if !self.can_inline_cmp_ty(fty)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn try_lower_iter_fmt_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        if name == "once"
            && values.len() == 1
            && let Some(o) = self.once_iter_offsets(ret_ty)?
            && values[0].1 == o.elem_ty
            && let Some(oi) = self.option_into_iter_offsets(o.inner_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let inner_addr = self.ptr_add(slot, o.inner_off);
            let opt_addr = self.ptr_add(inner_addr, oi.opt_off);
            let some_val = self.construct(oi.opt_ty, some_v, &[values[0].0])?;
            self.store(Place::Mem(opt_addr, None), some_val, oi.opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if (name == "new" || name == "default")
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path(self.world.tys.a(ret_ty)).as_str(),
                "alloc::collections::binary_heap::BinaryHeap" | "alloc::collections::BinaryHeap"
            )
            && let Some((data_off, vec_ty)) = self.adt_field_by_name(ret_ty, "data")?
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
        {
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let data_addr = self.ptr_add(slot, data_off);
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), dangling, data_addr, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, data_addr, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, data_addr, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        let _ = expr;
        Ok(None)
    }

    pub(super) fn try_lower_iter_fmt_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);

        if name == "map"
            && values.len() == 2
            && let Some(m) = self.map_iter_offsets(ret_ty)?
            && values[0].1 == m.iter_ty
            && values[1].1 == m.f_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let iter_addr = self.ptr_add(slot, m.iter_off);
            let f_addr = self.ptr_add(slot, m.f_off);
            self.store(Place::Mem(iter_addr, None), values[0].0, m.iter_ty)?;
            self.store(Place::Mem(f_addr, None), values[1].0, m.f_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "collect"
            && values.len() == 1
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)?
            && self.iter_item_ty(recv_ty)? == Some(elem_ty)
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size > 0 && (self.alloc_import("__rust_alloc").is_none() || self.alloc_import("__rust_realloc").is_none()) {
                return Ok(None);
            }
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let vec_lay = self.lay(ret_ty)?;
            let vec_slot = self.slot(vec_lay.size.max(1), vec_lay.align)?;
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            self.b.store(MemFlags::aligned(8), dangling, vec_slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, vec_slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, vec_slot, len_off as i32);
            let opt_elem_ty = self.world.tys.adt(opt_def, &[elem_ty]);
            let loop_bb = self.b.create_block();
            let push_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            let next_opt = self
                .emit_iter_next(iter_addr, recv_ty, opt_elem_ty, expr)?
                .ok_or(Error::Unsupported("collect iter next", expr))?;
            if !self.dead() {
                let opt_place = self.spill(next_opt, opt_elem_ty)?;
                let is_some = self
                    .variant_test(opt_place, opt_elem_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                self.b.brif(is_some, push_bb, &[], done_bb, &[]);
                self.b.switch_to_block(push_bb);
                let item_p = self.project_field_any(opt_place, opt_elem_ty, some_v, 0, expr)?;
                let item_v = self.read(item_p, elem_ty)?;
                self.emit_vec_grow(vec_slot, ptr_off, cap_off, len_off, elem_ty, one)?;
                let len = self.b.load(Type::I64, MemFlags::aligned(8), vec_slot, len_off as i32);
                if elem_lay.size > 0 {
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_slot, ptr_off as i32);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, len, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    let dst = self.b.binary(BinaryOp::Iadd, ptr, off_p);
                    self.store(Place::Mem(dst, None), item_v, elem_ty)?;
                }
                let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                self.b.store(MemFlags::aligned(8), new_len, vec_slot, len_off as i32);
                self.b.jump(loop_bb, &[]);
            }
            self.b.switch_to_block(done_bb);
            if self.needs_drop(recv_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(iter_addr, recv_ty, pad)?;
            }
            return self.canonical_owned(vec_slot, ret_ty).map(Some);
        }

        if name == "write_fmt" && values.len() == 2 && rk == K::RefMut {
            let w_inner = self.world.tys.inner(recv_ty);
            if let Some(v) = self.try_lower_fmt_write_fmt(values[0].0, recv_ty, w_inner, values[1].0, values[1].1, ret_ty, expr)? {
                return Ok(Some(v));
            }
        }

        if rk == K::RefMut {
            let inner_ty = self.world.tys.inner(recv_ty);
            if let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(inner_ty)? {
                let is_string =
                    self.world.tys.kind(inner_ty) == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner_ty));
                if !is_string
                    && name == "insert"
                    && values.len() == 3
                    && values[1].1 == Tys::USIZE
                    && values[2].1 == elem_ty
                    && ret_ty == Tys::UNIT
                {
                    let elem_lay = self.lay(elem_ty)?;
                    if elem_lay.size > 0 && (self.alloc_import("__rust_alloc").is_none() || self.alloc_import("__rust_realloc").is_none()) {
                        return Ok(None);
                    }
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    let idx = self.scalar(values[1].0, Tys::USIZE)?;
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                    let ok = self.b.icmp(IntCC::Ule, idx, len);
                    let ok_bb = self.b.create_block();
                    let fail_bb = self.b.create_block();
                    self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                    self.b.switch_to_block(fail_bb);
                    self.b.set_cold(fail_bb);
                    self.emit_panic_msg(None, "insertion index (is > len)", expr)?;
                    self.b.switch_to_block(ok_bb);
                    let one = self.b.iconst(Type::I64, 1);
                    self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)?;
                    if elem_lay.size > 0 {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let idx_off = self.b.binary(BinaryOp::Imul, idx, es);
                        let idx_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx_off);
                        let dst_ptr = self.b.binary(BinaryOp::Iadd, ptr, idx_off_p);
                        let tail = self.b.binary(BinaryOp::Isub, len, idx);
                        let zero = self.b.iconst(Type::I64, 0);
                        let has_tail = self.b.icmp(IntCC::Ne, tail, zero);
                        let mv_bb = self.b.create_block();
                        let st_bb = self.b.create_block();
                        self.b.brif(has_tail, mv_bb, &[], st_bb, &[]);
                        self.b.switch_to_block(mv_bb);
                        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                        let next_off = self.b.binary(BinaryOp::Imul, next_idx, es);
                        let next_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, next_off);
                        let shift_ptr = self.b.binary(BinaryOp::Iadd, ptr, next_off_p);
                        let bytes = self.b.binary(BinaryOp::Imul, tail, es);
                        let memmove = self.ctx.get_or_declare_func(
                            self.module,
                            "memmove",
                            Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                            Linkage::Import,
                            Visibility::Default,
                        );
                        self.b.call(memmove, &[shift_ptr, dst_ptr, bytes], &[Type::Ptr]);
                        self.b.jump(st_bb, &[]);
                        self.b.switch_to_block(st_bb);
                        self.store(Place::Mem(dst_ptr, None), values[2].0, elem_ty)?;
                    }
                    let new_len = self.b.binary(BinaryOp::Iadd, len, one);
                    self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                    return Ok(Some(V::Zst));
                }
                if !is_string
                    && name == "drain"
                    && values.len() == 2
                    && let Some(d) = self.drain_iter_offsets(ret_ty)?
                    && d.elem_ty == elem_ty
                {
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                    let Some((lo, hi, extra_ok)) = self.unpack_usize_range(values[1].0, values[1].1, len, expr)? else {
                        return Ok(None);
                    };
                    let le1 = self.b.icmp(IntCC::Ule, lo, hi);
                    let le2 = self.b.icmp(IntCC::Ule, hi, len);
                    let ok0 = self.b.binary(BinaryOp::Band, le1, le2);
                    let ok = self.b.binary(BinaryOp::Band, ok0, extra_ok);
                    let ok_bb = self.b.create_block();
                    let fail_bb = self.b.create_block();
                    self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                    self.b.switch_to_block(fail_bb);
                    self.b.set_cold(fail_bb);
                    self.emit_panic_msg(None, "drain range out of bounds", expr)?;
                    self.b.switch_to_block(ok_bb);
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), lo, addr, len_off as i32);
                    let elem_lay = self.lay(elem_ty)?;
                    let iter_ptr = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, lo, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    let iter_len = self.b.binary(BinaryOp::Isub, hi, lo);
                    let Some(iter_val) = self.construct_slice_iter(iter_ptr, iter_len, d.iter_ty)? else {
                        return Ok(None);
                    };
                    let tail_len = self.b.binary(BinaryOp::Isub, len, hi);
                    let lay = self.lay(ret_ty)?;
                    let slot = self.slot(lay.size.max(1), lay.align)?;
                    self.b.store(MemFlags::aligned(8), hi, slot, d.tail_start_off as i32);
                    self.b.store(MemFlags::aligned(8), tail_len, slot, d.tail_len_off as i32);
                    let iter_dst = self.ptr_add(slot, d.iter_off);
                    self.store(Place::Mem(iter_dst, None), iter_val, d.iter_ty)?;
                    self.b.store(MemFlags::aligned(8), addr, slot, d.vec_off as i32);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
            }
        }

        if rk.is_ref() {
            let inner_ty = self.world.tys.inner(recv_ty);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, recv_ty, inner_ty)? {
                if name == "swap"
                    && rk == K::RefMut
                    && values.len() == 3
                    && values[1].1 == Tys::USIZE
                    && values[2].1 == Tys::USIZE
                    && ret_ty == Tys::UNIT
                {
                    let a = self.scalar(values[1].0, Tys::USIZE)?;
                    let b = self.scalar(values[2].0, Tys::USIZE)?;
                    let ok_a = self.b.icmp(IntCC::Ult, a, len);
                    let ok_b = self.b.icmp(IntCC::Ult, b, len);
                    let ok = self.b.binary(BinaryOp::Band, ok_a, ok_b);
                    let ok_bb = self.b.create_block();
                    let fail_bb = self.b.create_block();
                    self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                    self.b.switch_to_block(fail_bb);
                    self.b.set_cold(fail_bb);
                    self.emit_panic_msg(None, "slice swap index out of bounds", expr)?;
                    self.b.switch_to_block(ok_bb);
                    let elem_lay = self.lay(elem_ty)?;
                    if elem_lay.size > 0 {
                        let diff = self.b.icmp(IntCC::Ne, a, b);
                        let swap_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(diff, swap_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(swap_bb);
                        let tmp = self.slot(elem_lay.size, elem_lay.align)?;
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let a_off = self.b.binary(BinaryOp::Imul, a, es);
                        let a_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, a_off);
                        let pa = self.b.binary(BinaryOp::Iadd, ptr, a_off_p);
                        let b_off = self.b.binary(BinaryOp::Imul, b, es);
                        let b_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, b_off);
                        let pb = self.b.binary(BinaryOp::Iadd, ptr, b_off_p);
                        self.b.memcpy(tmp, pa, es);
                        self.b.memcpy(pa, pb, es);
                        self.b.memcpy(pb, tmp, es);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                    }
                    return Ok(Some(V::Zst));
                }

                if matches!(name.as_str(), "split_first" | "split_first_mut" | "split_last" | "split_last_mut")
                    && values.len() == 1
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                    && self.world.tys.args_of(ret_ty).len() == 1
                {
                    let tup_ty = self.world.tys.arg(ret_ty, 0);
                    if self.world.tys.kind(tup_ty) == K::Tuple && self.world.tys.args_of(tup_ty).len() == 2 {
                        let opt_def = self.world.tys.a(ret_ty);
                        let some_v = self
                            .adt_variant_by_name(opt_def, "Some")
                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                        let none_v = self
                            .adt_variant_by_name(opt_def, "None")
                            .ok_or(Error::Unsupported("Option::None", expr))?;
                        let elem_lay = self.lay(elem_ty)?;
                        let zero = self.b.iconst(Type::I64, 0);
                        let one = self.b.iconst(Type::I64, 1);
                        let non_empty = self.b.icmp(IntCC::Ne, len, zero);
                        let dest = self.dest(ret_ty)?;
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(non_empty, some_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(some_bb);
                        let new_len = self.b.binary(BinaryOp::Isub, len, one);
                        let is_first = name == "split_first" || name == "split_first_mut";
                        let (elem_ptr, rest_ptr) = if is_first {
                            let rest = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                                self.b.binary(BinaryOp::Iadd, ptr, step)
                            };
                            (ptr, rest)
                        } else {
                            let ep = if elem_lay.size == 0 {
                                ptr
                            } else {
                                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                                let off = self.b.binary(BinaryOp::Imul, new_len, es);
                                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                                self.b.binary(BinaryOp::Iadd, ptr, off_p)
                            };
                            (ep, ptr)
                        };
                        let tup = self.construct(tup_ty, NONE, &[V::Scalar(elem_ptr), V::Pair(rest_ptr, new_len)])?;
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

                if name == "binary_search"
                    && values.len() == 2
                    && self.world.tys.kind(values[1].1).is_ref()
                    && self.world.tys.inner(values[1].1) == elem_ty
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                    && self.world.tys.args_of(ret_ty) == [Tys::USIZE, Tys::USIZE]
                    && self.can_inline_cmp_ty(elem_ty)?
                    && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                {
                    let ord_ty = self.world.tys.adt(ord_def, &[]);
                    let Some(less_v) = self.adt_variant_by_name(ord_def, "Less") else {
                        return Ok(None);
                    };
                    let Some(equal_v) = self.adt_variant_by_name(ord_def, "Equal") else {
                        return Ok(None);
                    };
                    let Some(greater_v) = self.adt_variant_by_name(ord_def, "Greater") else {
                        return Ok(None);
                    };
                    let res_def = self.world.tys.a(ret_ty);
                    let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                        return Ok(None);
                    };
                    let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
                        return Ok(None);
                    };
                    let elem_lay = self.lay(elem_ty)?;
                    let target_ptr = self.scalar(values[1].0, values[1].1)?;
                    let zero = self.b.iconst(Type::I64, 0);
                    let one = self.b.iconst(Type::I64, 1);
                    let dest = self.dest(ret_ty)?;
                    let empty_bb = self.b.create_block();
                    let non_empty_bb = self.b.create_block();
                    let loop_bb = self.b.create_block();
                    let step_bb = self.b.create_block();
                    let finish_bb = self.b.create_block();
                    let found_bb = self.b.create_block();
                    let miss_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let is_empty = self.b.icmp(IntCC::Eq, len, zero);
                    self.b.brif(is_empty, empty_bb, &[], non_empty_bb, &[]);
                    self.b.switch_to_block(empty_bb);
                    let e0 = self.construct(ret_ty, err_v, &[V::Scalar(zero)])?;
                    if let Some(d) = dest {
                        self.store(d, e0, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(non_empty_bb);
                    let size_var = self.b.declare_var(Type::I64);
                    let base_var = self.b.declare_var(Type::I64);
                    self.b.def_var(size_var, len);
                    self.b.def_var(base_var, zero);
                    self.b.jump(loop_bb, &[]);
                    self.b.switch_to_block(loop_bb);
                    let size = self.b.use_var(size_var);
                    let gt1 = self.b.icmp(IntCC::Ugt, size, one);
                    self.b.brif(gt1, step_bb, &[], finish_bb, &[]);
                    self.b.switch_to_block(step_bb);
                    let base = self.b.use_var(base_var);
                    let half = self.b.binary(BinaryOp::Ushr, size, one);
                    let mid = self.b.binary(BinaryOp::Iadd, base, half);
                    let mid_ptr = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, mid, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    let cmp_v = self.emit_value_cmp(Place::Mem(mid_ptr, None), Place::Mem(target_ptr, None), elem_ty, ord_ty, expr)?;
                    let cmp_p = self.spill(cmp_v, ord_ty)?;
                    let is_gt = self
                        .variant_test(cmp_p, ord_ty, greater_v)?
                        .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
                    let next_base = self.b.select(is_gt, base, mid);
                    let next_size = self.b.binary(BinaryOp::Isub, size, half);
                    self.b.def_var(base_var, next_base);
                    self.b.def_var(size_var, next_size);
                    self.b.jump(loop_bb, &[]);
                    self.b.switch_to_block(finish_bb);
                    let fbase = self.b.use_var(base_var);
                    let fptr = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, fbase, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    let fcmp = self.emit_value_cmp(Place::Mem(fptr, None), Place::Mem(target_ptr, None), elem_ty, ord_ty, expr)?;
                    let fcmp_p = self.spill(fcmp, ord_ty)?;
                    let is_eq = self
                        .variant_test(fcmp_p, ord_ty, equal_v)?
                        .ok_or(Error::Unsupported("Ordering::Equal", expr))?;
                    self.b.brif(is_eq, found_bb, &[], miss_bb, &[]);
                    self.b.switch_to_block(found_bb);
                    let ok_val = self.construct(ret_ty, ok_v, &[V::Scalar(fbase)])?;
                    if let Some(d) = dest {
                        self.store(d, ok_val, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(miss_bb);
                    let is_lt = self
                        .variant_test(fcmp_p, ord_ty, less_v)?
                        .ok_or(Error::Unsupported("Ordering::Less", expr))?;
                    let add = self.b.select(is_lt, one, zero);
                    let ins = self.b.binary(BinaryOp::Iadd, fbase, add);
                    let err_val = self.construct(ret_ty, err_v, &[V::Scalar(ins)])?;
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
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_lower_fmt_write_fmt(
        &mut self,
        w_val: V,
        w_ty: Ty,
        w_inner: Ty,
        arguments: V,
        args_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(w_inner) != K::Adt {
            return Ok(None);
        }
        let Some(write_fn) = self.world.path_def("core::fmt::write") else {
            return Ok(None);
        };
        let w_def = self.world.tys.a(w_inner);
        let w_path = self.world.path(w_def);
        if w_path == "core::fmt::Formatter" {
            let Some((buf_off, buf_ty)) = self.adt_field_by_name(w_inner, "buf")? else {
                return Ok(None);
            };
            let fmt_ptr = self.scalar(w_val, w_ty)?;
            let buf_data = self.b.load(Type::Ptr, MemFlags::aligned(8), fmt_ptr, buf_off as i32);
            let buf_vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), fmt_ptr, (buf_off + 8) as i32);
            let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
            let out = self.call_args(&write_abi, &[(V::Pair(buf_data, buf_vtable), buf_ty), (arguments, args_ty)], ret_ty)?;
            return Ok(Some(out));
        }
        if self.world.prelude_def("String", true) == Some(w_def) {
            let Some(vtable_id) = self.string_fmt_write_vtable(w_inner, write_fn, expr)? else {
                return Ok(None);
            };
            let str_ptr = self.scalar(w_val, w_ty)?;
            let vtable_ptr = self.b.data_addr(vtable_id, 0);
            let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
            let dyn_ty = self.world.tys.tuple(&[Tys::USIZE, Tys::USIZE]);
            let out = self.call_args(&write_abi, &[(V::Pair(str_ptr, vtable_ptr), dyn_ty), (arguments, args_ty)], ret_ty)?;
            return Ok(Some(out));
        }
        Ok(None)
    }

    fn string_fmt_write_vtable(&mut self, string_ty: Ty, write_fn: u32, expr: u32) -> R<Option<nanorust_ir::DataId>> {
        let Some(write_trait) = self.world.path_def("core::fmt::Write") else {
            return Ok(None);
        };
        let key = (string_ty, write_trait);
        if let Some(&id) = self.ctx.vtables.get(&key) {
            return Ok(Some(id));
        }
        let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(string_ty)? else {
            return Ok(None);
        };
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let Some(realloc_fn) = self.alloc_import("__rust_realloc") else {
            return Ok(None);
        };
        let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
        let ret_ir = write_abi.sig.return_types();
        if ret_ir.len() != 1 || write_abi.sig.params.len() != 4 {
            return Ok(None);
        }
        let ret_ty_ir = ret_ir[0];
        let args_p0 = write_abi.sig.params[2].ty;
        let args_p1 = write_abi.sig.params[3].ty;
        let write_str_sig = Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[ret_ty_ir]);
        let write_str_id = self.ctx.get_or_declare_func(
            self.module,
            "__front_string_fmt_write_str",
            write_str_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(write_str_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&write_str_sig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let (str_addr, src_ptr, src_len) = (ps[0], ps[1], ps[2]);
            let zero = tb.iconst(Type::I64, 0);
            let non_empty = tb.icmp(IntCC::Ne, src_len, zero);
            let cp_bb = tb.create_block();
            let ret_bb = tb.create_block();
            tb.brif(non_empty, cp_bb, &[], ret_bb, &[]);
            tb.switch_to_block(cp_bb);
            emit_byte_vec_grow_tb(&mut tb, str_addr, ptr_off, cap_off, len_off, src_len, alloc_fn, realloc_fn);
            let ptr = tb.load(Type::Ptr, MemFlags::aligned(8), str_addr, ptr_off as i32);
            let len = tb.load(Type::I64, MemFlags::aligned(8), str_addr, len_off as i32);
            let len_p = tb.cast(CastOp::Bitcast, Type::Ptr, len);
            let dst = tb.binary(BinaryOp::Iadd, ptr, len_p);
            tb.memcpy(dst, src_ptr, src_len);
            let new_len = tb.binary(BinaryOp::Iadd, len, src_len);
            tb.store(MemFlags::aligned(8), new_len, str_addr, len_off as i32);
            tb.jump(ret_bb, &[]);
            tb.switch_to_block(ret_bb);
            let ok = tb.iconst(ret_ty_ir, 0);
            tb.ret(&[ok]);
            self.module.funcs[write_str_id.index()].body = Some(tb.finish());
        }
        let write_char_sig = Signature::new(&[Type::Ptr, Type::I32], &[ret_ty_ir]);
        let write_char_id = self.ctx.get_or_declare_func(
            self.module,
            "__front_string_fmt_write_char",
            write_char_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(write_char_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&write_char_sig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let (str_addr, ch) = (ps[0], ps[1]);
            let four = tb.iconst(Type::I64, 4);
            emit_byte_vec_grow_tb(&mut tb, str_addr, ptr_off, cap_off, len_off, four, alloc_fn, realloc_fn);
            let ptr = tb.load(Type::Ptr, MemFlags::aligned(8), str_addr, ptr_off as i32);
            let len = tb.load(Type::I64, MemFlags::aligned(8), str_addr, len_off as i32);
            let len_p = tb.cast(CastOp::Bitcast, Type::Ptr, len);
            let dst = tb.binary(BinaryOp::Iadd, ptr, len_p);
            let lim1 = tb.iconst(Type::I32, 0x80);
            let lim2 = tb.iconst(Type::I32, 0x800);
            let lim3 = tb.iconst(Type::I32, 0x10000);
            let b1 = tb.create_block();
            let c2 = tb.create_block();
            let b2 = tb.create_block();
            let c3 = tb.create_block();
            let b3 = tb.create_block();
            let b4 = tb.create_block();
            let done = tb.create_block();
            let add_var = tb.declare_var(Type::I64);
            let lt1 = tb.icmp(IntCC::Ult, ch, lim1);
            tb.brif(lt1, b1, &[], c2, &[]);
            tb.switch_to_block(b1);
            let byte0 = tb.cast(CastOp::Trunc, Type::I8, ch);
            tb.store(MemFlags::aligned(1), byte0, dst, 0);
            let one64 = tb.iconst(Type::I64, 1);
            tb.def_var(add_var, one64);
            tb.jump(done, &[]);
            tb.switch_to_block(c2);
            let lt2 = tb.icmp(IntCC::Ult, ch, lim2);
            tb.brif(lt2, b2, &[], c3, &[]);
            tb.switch_to_block(b2);
            let s6 = tb.iconst(Type::I32, 6);
            let m3f = tb.iconst(Type::I32, 0x3f);
            let c0 = tb.iconst(Type::I32, 0xc0);
            let h80 = tb.iconst(Type::I32, 0x80);
            let sh6 = tb.binary(BinaryOp::Ushr, ch, s6);
            let hi = tb.binary(BinaryOp::Bor, sh6, c0);
            let lo_m = tb.binary(BinaryOp::Band, ch, m3f);
            let lo = tb.binary(BinaryOp::Bor, lo_m, h80);
            let hi_b = tb.cast(CastOp::Trunc, Type::I8, hi);
            let lo_b = tb.cast(CastOp::Trunc, Type::I8, lo);
            tb.store(MemFlags::aligned(1), hi_b, dst, 0);
            tb.store(MemFlags::aligned(1), lo_b, dst, 1);
            let two64 = tb.iconst(Type::I64, 2);
            tb.def_var(add_var, two64);
            tb.jump(done, &[]);
            tb.switch_to_block(c3);
            let lt3 = tb.icmp(IntCC::Ult, ch, lim3);
            tb.brif(lt3, b3, &[], b4, &[]);
            tb.switch_to_block(b3);
            let s12 = tb.iconst(Type::I32, 12);
            let s6b = tb.iconst(Type::I32, 6);
            let m3fb = tb.iconst(Type::I32, 0x3f);
            let e0 = tb.iconst(Type::I32, 0xe0);
            let h80b = tb.iconst(Type::I32, 0x80);
            let t0 = tb.binary(BinaryOp::Ushr, ch, s12);
            let t0b = tb.binary(BinaryOp::Bor, t0, e0);
            let w0 = tb.cast(CastOp::Trunc, Type::I8, t0b);
            let t1 = tb.binary(BinaryOp::Ushr, ch, s6b);
            let t1m = tb.binary(BinaryOp::Band, t1, m3fb);
            let t1b = tb.binary(BinaryOp::Bor, t1m, h80b);
            let w1 = tb.cast(CastOp::Trunc, Type::I8, t1b);
            let t2m = tb.binary(BinaryOp::Band, ch, m3fb);
            let t2b = tb.binary(BinaryOp::Bor, t2m, h80b);
            let w2 = tb.cast(CastOp::Trunc, Type::I8, t2b);
            tb.store(MemFlags::aligned(1), w0, dst, 0);
            tb.store(MemFlags::aligned(1), w1, dst, 1);
            tb.store(MemFlags::aligned(1), w2, dst, 2);
            let three64 = tb.iconst(Type::I64, 3);
            tb.def_var(add_var, three64);
            tb.jump(done, &[]);
            tb.switch_to_block(b4);
            let s18 = tb.iconst(Type::I32, 18);
            let s12c = tb.iconst(Type::I32, 12);
            let s6c = tb.iconst(Type::I32, 6);
            let m3fc = tb.iconst(Type::I32, 0x3f);
            let f0 = tb.iconst(Type::I32, 0xf0);
            let h80c = tb.iconst(Type::I32, 0x80);
            let u0 = tb.binary(BinaryOp::Ushr, ch, s18);
            let u0b = tb.binary(BinaryOp::Bor, u0, f0);
            let q0 = tb.cast(CastOp::Trunc, Type::I8, u0b);
            let u1 = tb.binary(BinaryOp::Ushr, ch, s12c);
            let u1m = tb.binary(BinaryOp::Band, u1, m3fc);
            let u1b = tb.binary(BinaryOp::Bor, u1m, h80c);
            let q1 = tb.cast(CastOp::Trunc, Type::I8, u1b);
            let u2 = tb.binary(BinaryOp::Ushr, ch, s6c);
            let u2m = tb.binary(BinaryOp::Band, u2, m3fc);
            let u2b = tb.binary(BinaryOp::Bor, u2m, h80c);
            let q2 = tb.cast(CastOp::Trunc, Type::I8, u2b);
            let u3m = tb.binary(BinaryOp::Band, ch, m3fc);
            let u3b = tb.binary(BinaryOp::Bor, u3m, h80c);
            let q3 = tb.cast(CastOp::Trunc, Type::I8, u3b);
            tb.store(MemFlags::aligned(1), q0, dst, 0);
            tb.store(MemFlags::aligned(1), q1, dst, 1);
            tb.store(MemFlags::aligned(1), q2, dst, 2);
            tb.store(MemFlags::aligned(1), q3, dst, 3);
            let four64 = tb.iconst(Type::I64, 4);
            tb.def_var(add_var, four64);
            tb.jump(done, &[]);
            tb.switch_to_block(done);
            let added = tb.use_var(add_var);
            let new_len = tb.binary(BinaryOp::Iadd, len, added);
            tb.store(MemFlags::aligned(8), new_len, str_addr, len_off as i32);
            let ok = tb.iconst(ret_ty_ir, 0);
            tb.ret(&[ok]);
            self.module.funcs[write_char_id.index()].body = Some(tb.finish());
        }
        let write_fmt_sig = Signature::new(&[Type::Ptr, args_p0, args_p1], &[ret_ty_ir]);
        let write_fmt_id = self.ctx.get_or_declare_func(
            self.module,
            "__front_string_fmt_write_fmt",
            write_fmt_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        let methods = self.world.trait_vtable_methods(write_trait);
        let mut relocs = Vec::new();
        for (slot, &m) in methods.iter().enumerate() {
            let target = match self.world.name(m) {
                "write_str" => write_str_id,
                "write_char" => write_char_id,
                "write_fmt" => write_fmt_id,
                _ => return Ok(None),
            };
            relocs.push(Reloc {
                offset: ((3 + slot) * 8) as u32,
                target: SymbolRef::Func(target),
                addend: 0,
            });
        }
        let lay = self.lay(string_ty)?;
        let mut bytes = vec![0u8; (3 + methods.len()) * 8];
        bytes[8..16].copy_from_slice(&lay.size.to_le_bytes());
        bytes[16..24].copy_from_slice(&(lay.align as u64).to_le_bytes());
        let data_id = self.module.declare_data(Data {
            name: "__front_vtable_string_fmt_write".to_string(),
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            mutable: false,
            tls: false,
            align: 8,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs }),
        });
        if self.module.func(write_fmt_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&write_fmt_sig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let vt = tb.data_addr(data_id, 0);
            let res = tb.call(write_abi.func, &[ps[0], vt, ps[1], ps[2]], &[ret_ty_ir]).to_vec();
            tb.ret(&res);
            self.module.funcs[write_fmt_id.index()].body = Some(tb.finish());
        }
        self.ctx.vtables.insert(key, data_id);
        Ok(Some(data_id))
    }

    pub(super) fn fmt_str_ref_thunk(&mut self, fmt_method: u32, trait_def: u32, node: u32) -> R<Option<Value>> {
        let str_args = self.world.tys.tuple(&[Tys::STR]);
        let str_abi = self.abi_for(fmt_method, str_args, node)?;
        let ret_ir = str_abi.sig.return_types();
        if str_abi.sig.params.len() != 3 || ret_ir.len() != 1 {
            return Ok(None);
        }
        let tsig = Signature::new(&[Type::Ptr, Type::Ptr], &ret_ir);
        let name = format!("__front_fmt_str_ref_{trait_def}");
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&tsig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let data = tb.load(Type::Ptr, MemFlags::aligned(8), ps[0], 0);
            let len = tb.load(Type::I64, MemFlags::aligned(8), ps[0], 8);
            let res = tb.call(str_abi.func, &[data, len, ps[1]], &ret_ir).to_vec();
            tb.ret(&res);
            self.module.funcs[thunk_id.index()].body = Some(tb.finish());
        }
        Ok(Some(self.b.func_addr(thunk_id)))
    }

    pub(super) fn fmt_string_thunk(&mut self, string_ty: Ty, fmt_method: u32, trait_def: u32, node: u32) -> R<Option<Value>> {
        let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(string_ty)? else {
            return Ok(None);
        };
        let str_args = self.world.tys.tuple(&[Tys::STR]);
        let str_abi = self.abi_for(fmt_method, str_args, node)?;
        let ret_ir = str_abi.sig.return_types();
        if str_abi.sig.params.len() != 3 || ret_ir.len() != 1 {
            return Ok(None);
        }
        let tsig = Signature::new(&[Type::Ptr, Type::Ptr], &ret_ir);
        let name = format!("__front_fmt_string_{trait_def}");
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&tsig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let data = tb.load(Type::Ptr, MemFlags::aligned(8), ps[0], ptr_off as i32);
            let len = tb.load(Type::I64, MemFlags::aligned(8), ps[0], len_off as i32);
            let res = tb.call(str_abi.func, &[data, len, ps[1]], &ret_ir).to_vec();
            tb.ret(&res);
            self.module.funcs[thunk_id.index()].body = Some(tb.finish());
        }
        Ok(Some(self.b.func_addr(thunk_id)))
    }
}
